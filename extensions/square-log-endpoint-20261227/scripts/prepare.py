#!/usr/bin/env python3
"""Prepare exact locked dependencies for the independent endpoint subproject.
Run on Linux with Python 3, Git and the pinned Lean toolchain (via elan).
No lake update, no branch-head dependency resolution, no source rewriting.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PINS = json.loads((ROOT / "provenance/pins.json").read_text(encoding="utf-8"))
MANIFEST = ROOT / "lake-manifest.json"

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def checked(path, expected):
    if not path.is_file() or digest(path) != expected:
        raise RuntimeError(f"Missing or SHA-256 mismatch: {path.relative_to(ROOT)}")

def rows():
    for line in (ROOT / "provenance/source-closure.tsv").read_text(encoding="utf-8").splitlines():
        module, source_class, sha, rel = line.split("\t")
        yield module, source_class, sha, rel

def git(path, *args, input_text=None, check=True):
    return subprocess.run(["git", "-C", str(path), *args], text=True,
                          input=input_text, check=check, stdout=subprocess.PIPE, stderr=subprocess.PIPE)

def get_repo(path, url, rev, sparse=None):
    if (path / ".git").exists():
        observed = git(path, "rev-parse", "HEAD").stdout.strip()
        if observed != rev:
            raise RuntimeError(f"{path.relative_to(ROOT)} has wrong HEAD {observed}; use a clean extraction")
        return
    if path.exists() and any(path.iterdir()):
        raise RuntimeError(f"Refuse nonempty non-Git directory {path.relative_to(ROOT)}")
    path.mkdir(parents=True, exist_ok=True)
    git(path, "init")
    git(path, "config", "core.autocrlf", "false")
    git(path, "remote", "add", "origin", url)
    if sparse is not None:
        git(path, "config", "remote.origin.promisor", "true")
        git(path, "config", "remote.origin.partialclonefilter", "blob:none")
        git(path, "sparse-checkout", "init", "--no-cone")
        git(path, "sparse-checkout", "set", "--no-cone", "--stdin",
            input_text="".join("/" + name + "\n" for name in sorted(set(sparse))))
    git(path, "fetch", "--depth=1", *(["--filter=blob:none"] if sparse is not None else []), "origin", rev)
    git(path, "checkout", "--detach", rev)
    if git(path, "rev-parse", "HEAD").stdout.strip() != rev:
        raise RuntimeError("Checkout did not produce the required commit")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", action="store_true", help="Offline print-only dependency plan")
    args = parser.parse_args()
    for path, sha in PINS["config_sha256"].items():
        checked(ROOT / path, sha)
    checked(ROOT / "provenance/source-closure.tsv", PINS["closure_sha256"])
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    upstream = PINS["upstream"]
    oai = ROOT / ".local/upstream"
    sparse = [r.removeprefix(".local/upstream/") for _, cl, _, r in rows() if cl == "OAI"]
    sparse += ["LICENSE", "lean/lean-toolchain", "lean/lakefile.lean", "lean/lake-manifest.json"]
    sparse += [p["path"] for p in PINS["official_patches"].values()]
    sparse = sorted(set(sparse))
    print(f"OpenAI pinned {upstream['commit']}, {len(sparse)} sparse paths (3,548 Lean source modules)")
    by_name = {p["name"]: p for p in PINS["packages"]}
    packages = [(x["name"].strip("«»"), x["url"], x["rev"]) for x in manifest["packages"]]
    assert len(packages) == len(by_name) == 22
    for name, url, rev in packages:
        assert by_name[name]["manifest_rev"] == rev == by_name[name]["actual_git_head"]
        print(f"{name}: {rev}" + (" + official patch" if name in PINS["official_patches"] else ""))
    if args.plan:
        return
    if sys.platform != "linux":
        raise RuntimeError("Reconstruction is documented/tested against the verified x86_64 Linux toolchain")
    get_repo(oai, upstream["repo"], upstream["commit"], sparse)
    for name, url, rev in packages:
        path = ROOT / ".lake/packages" / name
        get_repo(path, url, rev)
        if name in PINS["official_patches"]:
            patch = PINS["official_patches"][name]
            patch_path = oai / patch["path"]
            checked(patch_path, patch["sha256"])
            reverse = git(path, "apply", "--reverse", "--check", str(patch_path), check=False)
            if reverse.returncode != 0:
                git(path, "apply", "--check", str(patch_path))
                git(path, "apply", str(patch_path))
            print(f"Official patch verified/applied: {name}")
        record = by_name[name]
        for f in record["changed_files"]:
            checked(path / f["path"], f["current_sha256"])
        for f, sha in record["untracked_lean_sha256"].items():
            checked(path / f, sha)
    # Every source in the actual transitive import closure, including the toolchain
    # source files, must match before starting a build.
    subprocess.run([sys.executable, str(ROOT/"scripts/check_sources.py")], cwd=ROOT, check=True)
    print("Locked source preparation passed. Proceed with scripts/verify.sh.")

if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as exc:
        print(exc.stderr or exc.stdout or str(exc), file=sys.stderr)
        sys.exit(exc.returncode or 1)
    except (RuntimeError, AssertionError) as exc:
        print(f"prepare failed: {exc}", file=sys.stderr)
        sys.exit(1)
