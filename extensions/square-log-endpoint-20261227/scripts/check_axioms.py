#!/usr/bin/env python3
import re,sys
from pathlib import Path
text=Path(sys.argv[1]).read_text(encoding="utf-8")
rows=dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",text,re.S))
target="DotJac20261227.DayActualCandidateCoverage177."
expected={target+x for x in ("actual_candidate_coverage","actual_remaining_coverage_five","actual_global_decimal")}
assert set(rows)==expected, rows.keys()
for name,raw in rows.items():
    axs={x.strip() for x in raw.split(",")}
    assert axs=={"propext","Classical.choice","Quot.sound"},(name,axs)
print("Exact three declarations, standard axioms only; no sorryAx.")
