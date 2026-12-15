import argparse
import gzip
from pathlib import Path


root = Path(__file__).resolve().parents[1]
logs = root / "logs"


def printed(path):
    with gzip.open(path, "rt", encoding="utf-8") as f:
        lines = list(f)
    # Lake 在正文前报告三个补丁包的机器路径。
    while lines and lines[0].startswith("warning: ") and "has local changes" in lines[0]:
        lines.pop(0)
    if not lines or "公理检查通过" not in lines[-1]:
        raise ValueError(path)
    return lines


def compare(tag, folder, current=False):
    filename = tag if current else tag.lower()
    a = printed(logs / (filename + "-audit.log.gz"))
    b = printed(logs / folder / (tag + "-audit.log.gz"))
    if a != b:
        for i, (x, y) in enumerate(zip(a, b, strict=True), start=1):
            if x != y:
                raise ValueError((tag, i, x[:150], y[:150]))
    if (logs / (filename + "-axioms.log")).read_bytes() != (logs / folder / (tag + "-axioms.log")).read_bytes():
        raise ValueError(tag)
    print(tag, "打印正文与公理结果逐行一致", len(a), "行", a[-1].strip())


parser = argparse.ArgumentParser(description="对照 Colab 干净目录的公理结果和完整打印")
group = parser.add_mutually_exclusive_group()
group.add_argument("--current-fixed", action="store_true", help="只核对本次固定参数证明的输出")
group.add_argument("--current-general", action="store_true", help="只核对本次一般证明和补充结论的输出")
args = parser.parse_args()
if not args.current_general:
    for label in ("Shift", "Statement"):
        compare(label, "clean-main", current=args.current_fixed)
if not args.current_fixed:
    for label in ("Window", "General", "GeneralTransfer", "Intervals", "Distance",
                  "Paper", "Precision", "Peak", "Remainder", "Moving"):
        compare(label, "clean-general", current=args.current_general)
