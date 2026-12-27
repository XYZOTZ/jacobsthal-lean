#!/usr/bin/env python3
"""Byte-for-byte source closure and lock check. No Lean compilation."""
import argparse
import collections
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PINS = json.loads((ROOT / "provenance/pins.json").read_text(encoding="utf-8"))
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--internal-only",action="store_true",help="Offline check shipped sources and configs only")
    args=parser.parse_args()
    for name, expected in PINS["config_sha256"].items():
        assert sha(ROOT/name)==expected, name
    closure=ROOT/"provenance/source-closure.tsv"
    assert sha(closure)==PINS["closure_sha256"]
    counts=collections.Counter()
    seen=set()
    failures=[]
    if not args.internal_only:
        version=subprocess.check_output(["lean","--version"],cwd=ROOT,text=True).strip()
        assert version == PINS["lean_version"], (version, PINS["lean_version"])
        prefix=Path(subprocess.check_output(["lean","--print-prefix"],cwd=ROOT,text=True).strip())
        binary=prefix/"bin"/"lean"
        assert sha(binary)==PINS["lean_binary_sha256"], "toolchain binary differs"
    for line in closure.read_text(encoding="utf-8").splitlines():
        module, source_class, expected, relative = line.split("\t")
        assert module not in seen
        seen.add(module)
        if args.internal_only and source_class!="project":continue
        if source_class=="toolchain":
            _,rel=relative.split("/src/lean/",1)
            path=prefix/"src"/"lean"/rel
        else:
            path=ROOT/relative
        if not path.is_file() or sha(path)!=expected:
            failures.append((module,relative))
        counts[source_class]+=1
    assert len(seen)==14811, len(seen)
    if args.internal_only:
        assert counts == {"project":469}
    else:
        assert dict(counts)==PINS["closure_counts"], counts
        # Verify dependency commits and all actual compatibility patch additions.
        for package in PINS["packages"]:
            path=ROOT/".lake/packages"/package["name"]
            rev=subprocess.check_output(["git","-C",str(path),"rev-parse","HEAD"],text=True).strip()
            assert rev==package["manifest_rev"]
            for f in package["changed_files"]:
                if sha(path/f["path"])!=f["current_sha256"]:failures.append((package["name"],f["path"]))
            for f,expected in package["untracked_lean_sha256"].items():
                if sha(path/f)!=expected:failures.append((package["name"],f))
        rev=subprocess.check_output(["git","-C",str(ROOT/".local/upstream"),"rev-parse","HEAD"],text=True).strip()
        assert rev==PINS["upstream"]["commit"]
    if failures:
        for module,relative in failures[:40]: print("MISMATCH",module,relative)
        raise SystemExit(f"{len(failures)} source hash mismatches")
    print(f"Source closure byte check passed ({sum(counts.values())} files; {'internal only' if args.internal_only else 'all sources'})")
    print("No Lean build was performed by this script.")
if __name__=="__main__":main()
