#!/usr/bin/env python3
"""Independent finite checks, upstream comparison and axiom-log audit. Standard library only."""
import argparse
import hashlib
import itertools
from math import comb
from pathlib import Path
import re
import subprocess as sp

root = Path(__file__).resolve().parents[1]
formal = root / "formal"
rev = "7f9b65c76dcfa68df420cf2418345bcdad40c19d"
upstream = {
    "FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean":
    "0823fba654c8fd849c821338e6624aefac6935a92836523dde9eb6524874949a",
    "FormalConjectures/ErdosProblems/719.lean":
    "7aa1bb617ff3de9f3a68e6f2e91e5055acd2eecced677628f341a342130f18d5",
}
reports = {"Sauer." + x for x in (
    "Joint.combine", "joint_cover", "erdos_719_joint", "Fourteen.correct",
    "code_bound", "Fourteen.pure", "erdos_719_five"
)}


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def extract(text, pat):
    m = re.search(pat, text, re.S)
    require(m, "Pattern missing: " + pat)
    return m[1]


def verify_code(words):
    require(len(words) == 251, "Code must have 251 rows")
    faces = set()
    for word in words:
        require(0 <= word < 2**14 and word.bit_count() == 6, "Invalid weight or label")
        for i in range(14):
            if word & (1 << i):
                face = word ^ (1 << i)
                require(face not in faces, "Repeated five-face")
                faces.add(face)
    require(len(faces) == 1506 and comb(14, 6) <= 12 * len(words), "Insufficient code")
    return len(faces)


def concrete():
    raw = extract((formal / "Code14.lean").read_text(), r"def words : List ℕ := \[([\d,\s]+)\]")
    words = [int(x) for x in raw.split(",")]
    count = verify_code(words)
    for i, j in itertools.combinations(words, 2):
        require((i ^ j).bit_count() >= 4, "Distance too small")
    print(f"14 points. {len(words)} words, {count} faces, {comb(len(words),2)} pairs, "
          f"{comb(14,6)} <= 12*251 = {12*251}.")
    for test in (words[:-1], [1]+words[1:], [words[1]]+words[1:],
                 [words[0] ^ 1 ^ 64]+words[:-1]):
        try:
            verify_code(test)
        except ValueError:
            continue
        raise RuntimeError("Bad code accepted")
    print("Four damaged tables rejected.")
    for r in range(3, 70):
        for d in range(2*r+1):
            for b in range(r+2):
                require((d+1)*(2*r-1-d-2*b) <= (r-3)**2 + (2*r-3)*max(0,3-b), "price")
        for d in range(3,r+2):
            for j in range(d+1):
                require(3*(min(d-1,d-j)//2)+j >= d-1, "repair")
    print("Local inequalities cross-checked through r=69. Lean proves them for every r >= 3.")


def compare(directory):
    data = {}
    for path, digest in upstream.items():
        name = path.split("/")[-1]
        if directory is not None:
            raw = (directory/name).read_bytes()
        else:
            url = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{rev}/{path}"
            raw = sp.check_output(["curl", "-fsSL", "--retry", "4", "--max-time", "75", url])
        require(hashlib.sha256(raw).hexdigest() == digest, f"Unexpected upstream {name}")
        data[name] = raw.decode()
    local = (formal/"Statement.lean").read_text()
    for name in ("IsUniform", "ContainsCompleteHypergraph", "IsCompleteHypergraphDecomposition",
                 "extremalNumber", "cliqueExtremalNumber"):
        pattern = r"(?m)^((?:noncomputable )?def " + name + r" .*?)\n\n"
        require(extract(local, pattern) == extract(data["Finite.lean"], pattern), name)
    def statement(text, name):
        return " ".join(extract(text, r"theorem "+name+r" :(.*?) := by").split())
    stmt = statement(data["719.lean"], "erdos_719")
    prefix = "∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),"
    require(stmt.startswith(prefix), "Unexpected upstream quantifiers")
    body = stmt[len(prefix):]
    joint = statement((formal/"Frontier.lean").read_text(), "erdos_719_joint")
    five = statement((formal/"Extra.lean").read_text(), "erdos_719_five")
    require(joint == "∀ r : ℕ, 3 ≤ r → ∀ n : ℕ, 2*n ≤ 4 + r*(r-1) → ∀ H : Finset (Finset (Fin n))," + body,
            "Unexpected joint theorem")
    special = body.replace("(r + 1)", "6")
    special = re.sub(r"\br\b", "5", special)
    require(five == "∀ n : ℕ, n ≤ 14 → ∀ H : Finset (Finset (Fin n))," + special,
            "Unexpected rank-five theorem")
    print(f"Five definitions and both restricted theorem statements match Formal Conjectures at {rev}.")


def audit(log):
    actual = set()
    for line in log.read_text().splitlines():
        m = re.fullmatch(r"'([^']+)' (depends on axioms: \[(.*?)\]|does not depend on any axioms)", line)
        if not m:
            continue
        actual.add(m[1])
        used = set(m[3].split(", ")) if m[3] else set()
        require(used <= {"propext", "Classical.choice", "Quot.sound"}, line)
    require(actual == reports, f"Unexpected or missing reports {actual ^ reports}")
    print(f"{len(actual)} reports checked. Only standard axioms.")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", action="store_true")
    parser.add_argument("--source-dir", type=Path)
    parser.add_argument("--axioms", type=Path)
    args = parser.parse_args()
    concrete()
    if args.upstream or args.source_dir:
        compare(args.source_dir)
    if args.axioms:
        audit(args.axioms)


if __name__ == "__main__":
    main()
