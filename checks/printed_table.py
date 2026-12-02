"""Check the 22 words in the manuscript table, including its one-based class numbering."""
import json
from pathlib import Path
import re

source = Path("manuscript/witness-table.tex").read_text(encoding="utf-8")
rows = json.loads(Path("witnesses.json").read_text(encoding="utf-8"))
words = re.findall(r"\\texttt\{([0-9AB]+)\}", source)
pairs = [tuple(map(int, pair)) for pair in re.findall(r"^(\d+)&(\d+)&", source, re.M)]
if pairs != [(r["k"], r["n"]) for r in rows] or len(words) != 2 * len(rows):
    raise ValueError("Printed table has missing or extra rows")
for i, row in enumerate(rows):
    radius, classes = ([int(d, 12) for d in word] for word in words[2*i:2*i+2])
    if radius != row["radius"] or classes != [b+1 for b in row["part"]]:
        raise ValueError(f"Printed witness differs from JSON at k={row['k']}")
    n, k = row["n"], row["k"]
    for x in range(n):
        if {classes[j] for j in range(n) if abs(j-x) <= radius[j]} != set(range(1, k+1)):
            raise ValueError(f"Printed partition fails at k={k}, site {x}")
        if any(radius[j] == radius[x] and j-x <= radius[x] for j in range(x+1,n)):
            raise ValueError(f"Printed radius conflict at k={k}, site {x}")
for paper in ("manuscript/paper-en.tex", "manuscript/paper-zh.tex"):
    if r"\input{witness-table}" not in Path(paper).read_text(encoding="utf-8"):
        raise ValueError(f"{paper} does not include the checked table")
print("All 11 pairs of printed words match the certificate and define valid common partitions.")
