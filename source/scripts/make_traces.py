"""Rebuild the exclusion traces with CaDiCaL 2.1.2 (standard library only).

Usage: python scripts/make_traces.py --solver /path/to/cadical --output /new/directory
The certificate reader in Lean checks every initial and derived clause.
"""
import argparse
import itertools
import json
import subprocess
import tempfile
from pathlib import Path


def instance(k, n, cut):
    atoms, clauses, reasons = {}, [], []

    def variable(*key):
        return atoms.setdefault(key, len(atoms) + 1)

    def add(reason, clause):
        reasons.append(reason)
        clauses.append(clause)

    def col(i, c):
        return variable("c", i, c)

    for i in range(n):
        if not cut or i < k:
            add(("row", i), [col(i, c) for c in range(1, k + 1)])
        for a, b in itertools.combinations(range(1, k + 1), 2):
            add(("diff", i, a, b), [-col(i, a), -col(i, b)])
        for c in range(1, k + 1):
            for j in range(i + 1, min(n, i + c + 1)):
                add(("pack", i, j, c), [-col(i, c), -col(j, c)])
    for e in ([0] if cut else [0, n - 1]):
        for c in range(1, k + 1):
            add(("edge", e, c), [col(i, c) for i in range(n) if abs(e - i) <= c])
    for x in ([3, 5] if cut else range(1, n - 1)):
        sites = [i for i in range(n) if 2 <= abs(i - x) <= k]
        need = k - sum(abs(i - x) <= 1 for i in range(n))
        if need <= 0:
            continue
        for i in sites:
            add(("link", x, i), [-variable("g", x, i)]
                + [col(i, c) for c in range(abs(i - x), k + 1)])
        def count(p, t):
            return variable("s", x, p, t)
        add(("enough", x), [count(len(sites), need)])
        for p in range(len(sites) + 1):
            for t in range(max(1, need - (len(sites) - p)), min(need, p + 1) + 1):
                if t > p:
                    add(("short", x, p, t), [-count(p, t)])
                    continue
                add(("stepG", x, p, t), [-count(p, t), count(p - 1, t), variable("g", x, sites[p - 1])])
                if t > 1:
                    add(("stepS", x, p, t), [-count(p, t), count(p - 1, t), count(p - 1, t - 1)])
    return atoms, clauses, reasons


def read_lrat(path):
    learned = {}
    for line in path.read_text(encoding="ascii").splitlines():
        words = line.split()
        if words[1] == "d":
            continue
        row = list(map(int, words))
        split = row.index(0)
        clause, hints = row[1:split], row[split + 1:-1]
        if any(h <= 0 for h in hints):
            raise ValueError("This generator expects reverse unit propagation hints")
        learned[row[0]] = (clause, hints)
        if not clause:
            return learned, row[0]
    raise ValueError("Missing empty clause")


def trim(base, learned, root):
    needed = {root}
    for idx in reversed(learned):
        if idx in needed:
            needed.update(learned[idx][1])
    rows = {i: set(c) for i, c in enumerate(base, 1) if i in needed}
    chains = {}
    for idx, (clause, hints) in learned.items():
        if idx not in needed:
            continue
        falsified, units = set(clause), []
        for parent in hints:
            remaining = rows[parent] - falsified
            if not remaining:
                conflict = parent
                break
            if len(remaining) != 1:
                raise ValueError("Non-unit antecedent")
            unit = next(iter(remaining))
            units.append((parent, unit))
            falsified.add(-unit)
        else:
            raise ValueError("Missing conflict")
        active, dependencies = rows[conflict].copy(), []
        for parent, unit in reversed(units):
            if -unit in active:
                active = (active - {-unit}) | (rows[parent] - {unit})
                dependencies.append((parent, unit))
        if not active.issubset(clause):
            raise ValueError("Clause has an undischarged premise")
        chains[idx] = (conflict, dependencies)
        rows[idx] = set(clause)
    core = {root}
    for idx in reversed(chains):
        if idx in core:
            parent, chain = chains[idx]
            core.add(parent)
            core.update(h for h, _ in chain)
    return chains, core


def words(values):
    return " ".join(map(str, values))


def generate(k, n, cut, solver, temp, output):
    atoms, base, reasons = instance(k, n, cut)
    cnf, lrat = temp / "input.cnf", temp / "proof.lrat"
    cnf.write_bytes((f"p cnf {len(atoms)} {len(base)}\n"
                     + "".join(words(c) + " 0\n" for c in base)).encode("ascii"))
    result = subprocess.run([solver, "--plain", "--lrat", "--no-binary", "-q", str(cnf), str(lrat)],
                            stdout=subprocess.DEVNULL)
    if result.returncode != 20:
        raise ValueError(f"Expected UNSAT at {(k, n)}, exit {result.returncode}")
    learned, root = read_lrat(lrat)
    chains, used = trim(base, learned, root)
    original = {v: key for key, v in atoms.items()}
    def clause(h):
        return base[h - 1] if h <= len(base) else learned[h][0]
    variables = sorted({abs(x) for h in used for x in clause(h)})
    index = {v: i for i, v in enumerate(variables, 1)}
    ids = {v: i for i, v in enumerate(sorted(used))}
    def signed(x):
        return index[x] if x > 0 else -index[-x]
    data = [words([k, n, int(cut)])] + ["v " + words(original[x]) for x in variables]
    for h in sorted(used):
        literals = words(map(signed, clause(h)))
        if h <= len(base):
            data.append("b " + words(reasons[h - 1]) + " | " + literals)
        else:
            conflict, chain = chains[h]
            proof = [ids[conflict]]
            for parent, unit in reversed(chain):
                proof.extend([ids[parent], signed(unit)])
            data.append("u " + literals + " | " + words(proof))
    (output / f"k{k}n{n}.trace").write_bytes(("\n".join(data) + "\n").encode("ascii"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", default="cadical")
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    args.output.mkdir(exist_ok=True, parents=True)
    examples = json.loads((Path(__file__).resolve().parents[1] / "witnesses.json").read_text())
    with tempfile.TemporaryDirectory() as temp:
        for row in examples:
            for n in range(row["k"], row["n"]):
                generate(row["k"], n, False, args.solver, Path(temp), args.output)
        generate(12, 18, True, args.solver, Path(temp), args.output)
    print("Generated 83 full-path traces and one left-end trace.")
