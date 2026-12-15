import argparse
import json
import os
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory


def revision(path, expected):
    actual = check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
    if actual != expected:
        raise ValueError((path, expected, actual))


def verify_package(path, patch):
    # 在临时索引中重建预期内容，包含上游补丁新建的 Lean 文件。
    with TemporaryDirectory() as temp:
        idx = Path(temp) / "index"
        objects = Path(temp) / "objects"
        objects.mkdir()
        original = check_output(["git", "rev-parse", "--absolute-git-dir"], cwd=path, text=True).strip()
        env = dict(os.environ, GIT_INDEX_FILE=str(idx), GIT_OBJECT_DIRECTORY=str(objects),
                   GIT_ALTERNATE_OBJECT_DIRECTORIES=str(Path(original) / "objects"))
        run(["git", "read-tree", "HEAD"], check=True, cwd=path, env=env)
        if patch:
            run(["git", "apply", "--cached", patch], check=True, cwd=path, env=env)
        run(["git", "diff", "--exit-code", "--stat", "--"], check=True, cwd=path, env=env)
        extras = check_output(["git", "ls-files", "--others", "--exclude-standard",
                                "--", "*.lean", "*.toml", "lean-toolchain"], cwd=path, env=env, text=True)
        if extras:
            raise ValueError((path, extras))


def main():
    parser = argparse.ArgumentParser(description="核对独立工程内的上游源码和 21 个依赖")
    parser.add_argument("--upstream", type=Path, default=Path(".local/upstream"))
    args = parser.parse_args()
    root = Path.cwd()
    upstream = args.upstream.resolve()
    pin = json.loads((root / "pins/revisions.json").read_text(encoding="utf-8"))["openai"]
    revision(upstream, pin["commit"])
    run(["git", "diff", "--exit-code", "--stat", "HEAD", "--", pin["path"], "lean/patches",
         "lean/lake-manifest.json", "lean/lean-toolchain"], cwd=upstream, check=True)
    print("OpenAI", pin["commit"], flush=True)
    local = (root / ".local/upstream").resolve()
    if local != upstream:
        originals = {p.relative_to(upstream) for p in (upstream / pin["path"]).rglob("*.lean")}
        copies = {p.relative_to(local) for p in (local / pin["path"]).rglob("*.lean")}
        if not originals or originals != copies:
            raise ValueError((pin["path"], originals ^ copies))
        for rel in [*sorted(originals), "lean/lake-manifest.json", "lean/lean-toolchain"]:
            if (upstream / rel).read_bytes() != (local / rel).read_bytes():
                raise ValueError(rel)
        print(f"独立编译目录内的 {len(originals)} 份 Jacobsthal 源码全部一致。", flush=True)
    if (upstream / "lean/lean-toolchain").read_text() != (root / "lean-toolchain").read_text():
        raise ValueError("lean-toolchain")
    original = json.loads((upstream / "lean/lake-manifest.json").read_text(encoding="utf-8"))
    versions = {p["name"]: p["rev"] for p in original["packages"]}
    deps = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
    patched = {"PrimeNumberTheoremAnd", "StrongPNT", "AbsorptionCutoff"}
    for item in deps:
        name = item["name"]
        path = root / ".lake/packages" / name.strip("«»")
        rev = versions[name]
        if rev != item["rev"]:
            raise ValueError((name, item["rev"], rev))
        revision(path, rev)
        patch = upstream / f"lean/patches/{name}-lean4341.patch" if name in patched else None
        verify_package(path, patch)
        print(name, rev, patch.name if patch else "原始版本", flush=True)
    print(f"核对通过，共 {len(deps)} 个依赖，其中 {len(patched.intersection(p['name'] for p in deps))} 个使用固定提交的兼容补丁。")


if __name__ == "__main__":
    main()
