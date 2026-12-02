"""Recompute all finite exclusions by domain splitting. Python 3.10+, standard library.

This program reads the positive examples. Its negative searches use neither
the SAT instances nor the proof traces used by the Lean development.
"""
import json
from pathlib import Path


def check_witness(record):
    k, n = record["k"], record["n"]
    radii, parts = record["radius"], record["part"]
    if len(radii) != n or len(parts) != n:
        raise ValueError("Inconsistent path order")
    if not all(1 <= r <= k for r in radii) or set(parts) != set(range(k)):
        raise ValueError("Palette or partition out of range")
    for i in range(n):
        for j in range(i + 1, n):
            if radii[i] == radii[j] and j - i <= radii[i]:
                raise ValueError(f"Packing conflict at {i}, {j}")
    for x in range(n):
        heard = {parts[i] for i in range(n) if abs(i - x) <= radii[i]}
        if len(heard) != k:
            raise ValueError(f"Incomplete broadcast partition at {x}")


def possible(k, n, prefix=False):
    """Search necessary conditions. A negative answer excludes any partition."""
    palette = (2 << k) - 2
    targets = (0, 3, 5) if prefix else range(n)
    endpoints = (0,) if prefix else (0, n - 1)
    slots = [
        (1 << c, [i for i in range(n) if abs(i - e) <= c])
        for e in endpoints for c in range(1, k + 1)
    ]
    coverage = [
        [(i, palette & -(1 << max(1, abs(i - x))))
         for i in range(n) if abs(i - x) <= k]
        for x in targets
    ]
    visited = 0

    def search(domains):
        nonlocal visited
        visited += 1
        while True:
            old = domains.copy()
            for i, bits in enumerate(domains):
                if not bits:
                    return False
                if bits == 1 or bits & (bits - 1):
                    continue
                radius = bits.bit_length() - 1
                for j in range(max(0, i - radius), min(n, i + radius + 1)):
                    if i != j:
                        domains[j] &= ~bits
            choices = []
            for bit, eligible in slots:
                positions = [i for i in eligible if domains[i] & bit]
                if not positions:
                    return False
                if len(positions) == 1:
                    domains[positions[0]] = bit
                elif not any(domains[i] == bit for i in positions):
                    choices.append((len(positions), [(i, bit) for i in positions]))
            for target in coverage:
                candidates = [(i, mask) for i, mask in target if domains[i] & mask]
                if len(candidates) < k:
                    return False
                if len(candidates) == k:
                    for i, mask in candidates:
                        domains[i] &= mask
            if domains == old:
                break
        for i, bits in enumerate(domains):
            if bits.bit_count() > 1:
                choices.append((bits.bit_count(),
                                [(i, 1 << c) for c in range(k + 1) if bits & (1 << c)]))
        if not choices:
            return True
        _, branches = min(choices, key=lambda item: item[0])
        for i, bit in branches:
            child = domains.copy()
            child[i] = bit
            if search(child):
                return True
        return False

    # A zero in the padded suffix is a missing site, and transmits nothing.
    ok = search([palette | int(prefix and i >= k) for i in range(n)])
    return ok, visited


def main():
    root = Path(__file__).resolve().parents[1]
    data = json.loads((root / "witnesses.json").read_text(encoding="utf8"))
    if [row["k"] for row in data] != list(range(1, 12)):
        raise ValueError("Expected eleven consecutive class counts")
    total = 0
    print("k  attained order  excluded orders  search nodes", flush=True)
    for rec in data:
        check_witness(rec)
        k, first = rec["k"], rec["n"]
        nodes = 0
        for n in range(k, first):
            sat, size = possible(k, n)
            if sat:
                raise ValueError(f"Relaxation feasible below claimed first order at {(k, n)}")
            nodes += size
            total += 1
        print(f"{k:2} {first:14} {first-k:16} {nodes:13}", flush=True)
    sat, nodes = possible(12, 18, prefix=True)
    if sat:
        raise ValueError("Unexpected feasible left-end window")
    print(f"PASS: {len(data)} explicit partitions, {total} shorter paths, "
          f"one universal 18-site obstruction ({nodes} search nodes).")


if __name__ == "__main__":
    main()
