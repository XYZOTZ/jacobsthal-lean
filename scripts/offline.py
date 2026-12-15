import argparse
import json
import os
from pathlib import Path
import shutil
from subprocess import check_output, run
import sys
import tarfile
from tempfile import TemporaryDirectory

from prepare import root, repo, sparse_paths, entries


toolchain = "lean-4.34.1-linux"
archive = toolchain + ".tar.zst"
local = root / ".local"


def repositories():
    yield "openai", local / "upstream", repo["url"], repo["commit"]
    packages = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    for pkg in packages:
        name = pkg["name"].strip("«»")
        pinned = entries[pkg["name"]]
        yield name, root / ".lake/packages" / name, pinned["url"], pinned["rev"]


def pack_repo(name, path, rev, dest):
    def git(*args):
        return check_output(["git", *args], cwd=path)

    if git("rev-parse", "HEAD").decode().strip() != rev:
        raise ValueError(path)
    # 每个包只保存固定提交。OpenAI 仅保存目录树和选中的 Jacobsthal 源文件。
    args = ["rev-list", "--objects", "--no-object-names", "-1"]
    if name == "openai":
        ids = git(*args, "--filter=blob:none", rev)
        ids += git("ls-files", "--format=%(objectname)", "--",
                   *(s.lstrip("/") for s in sparse_paths))
    else:
        ids = git(*args, rev)
    with dest.open("wb") as f:
        run(["git", "pack-objects", "--stdout", "--threads=2"], cwd=path, input=ids, stdout=f, check=True)
    print(name, rev, dest.stat().st_size, "字节", flush=True)


def public_metadata(info):
    info.uid = info.gid = 0
    info.uname = info.gname = ""
    info.mode = 0o644
    return info


def pack(args):
    files = sorted(args.cache.glob("*.ltar"))
    if not files:
        raise ValueError(args.cache)
    run([sys.executable, "scripts/check_sources.py"], check=True)
    with TemporaryDirectory(dir=local) as folder, tarfile.open(args.output, "x") as backup:
        for name, path, _, rev in repositories():
            dest = Path(folder) / (name + ".pack")
            pack_repo(name, path, rev, dest)
            backup.add(dest, arcname="git/" + dest.name, filter=public_metadata)
        backup.add(args.lean, arcname=archive, filter=public_metadata)
        for f in files:
            backup.add(f, arcname="cache/" + f.name, filter=public_metadata)
    print("数学库缓存", len(files), "个文件。离线依赖包", args.output.stat().st_size, "字节。")


def restore_repo(name, path, url, rev, src):
    def git(*args, **kwargs):
        run(["git", *args], cwd=path, check=True, **kwargs)

    path.mkdir(parents=True)
    git("init", "-q")
    git("remote", "add", "origin", url)
    opts = []
    if name == "openai":
        git("config", "remote.origin.promisor", "true")
        git("config", "remote.origin.partialclonefilter", "blob:none")
        git("sparse-checkout", "set", "--no-cone", *sparse_paths)
        opts.append("--promisor")
    with src.open("rb") as f:
        git("index-pack", "--stdin", *opts, stdin=f)
    # 只有一个提交，Git 的浅仓库边界即为该提交。
    (path / ".git/shallow").write_text(rev + "\n", encoding="ascii")
    git("checkout", "-q", "--detach", rev)
    print("已恢复", name, rev, flush=True)


def restore(args):
    for path in (root / ".lake/packages", local / "upstream", local / toolchain, local / "cache"):
        if path.exists():
            raise FileExistsError(f"请在新解压的源码包中恢复，已有目录 {path}")
    local.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=local) as folder:
        src = Path(folder)
        with tarfile.open(args.input, "r:") as backup:
            backup.extractall(src, filter="data")
        for name, path, url, rev in repositories():
            restore_repo(name, path, url, rev, src / "git" / (name + ".pack"))
        if sys.version_info >= (3, 14):
            with tarfile.open(src / archive, "r|zst") as lean:
                lean.extractall(local, filter="data")
        else:
            run(["tar", "--zstd", "-xf", src / archive, "-C", local], check=True)
        (src / "cache").rename(local / "cache")
    os.environ["PATH"] = str(local / toolchain / "bin") + os.pathsep + os.environ["PATH"]
    os.environ["MATHLIB_CACHE_DIR"] = str(local / "cache")
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    if not shutil.which("lean") or Path(shutil.which("lean")) != local / toolchain / "bin/lean":
        raise ValueError("未找到离线工具链")
    run(["lean", "--version"], check=True)
    run([sys.executable, "scripts/prepare.py"], check=True)
    run([sys.executable, "scripts/check_sources.py"], check=True)
    run(["lake", "exe", "cache", "unpack"], check=True)
    run(["lake", "build", "+CheckBaseline"], check=True)
    run(["lake", "env", "lean", "-DautoImplicit=false", "CheckBaseline.lean"], check=True)
    print("离线恢复和最小构建通过。")


if __name__ == "__main__":
    os.chdir(root)
    os.environ["GIT_ALLOW_PROTOCOL"] = "file"
    os.environ["GIT_NO_LAZY_FETCH"] = "1"
    parser = argparse.ArgumentParser(description="保存或恢复独立工程所需的固定 Git 对象、Lean 和数学库缓存")
    commands = parser.add_subparsers(required=True)
    save = commands.add_parser("pack")
    save.add_argument("output", type=Path)
    save.add_argument("--lean", required=True, type=Path)
    save.add_argument("--cache", required=True, type=Path)
    save.set_defaults(action=pack)
    load = commands.add_parser("restore")
    load.add_argument("input", type=Path)
    load.set_defaults(action=restore)
    args = parser.parse_args()
    args.action(args)
