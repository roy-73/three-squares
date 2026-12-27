# A proof of the conjecture in OEIS entry A302694

For n ≥ 1 let a(n) be the least k such that kn is a sum of three squares of integers but not of two. This is OEIS entry [A302694](https://oeis.org/A302694), which conjectured that a(n) ≤ 6 for every n.

Archived on Zenodo with DOI [10.5281/zenodo.25687523](https://doi.org/10.5281/zenodo.25687523).

This repository contains a proof of the conjecture and an exact classification: a(n) = 1 exactly when n is a sum of three squares but not of two; a(n) = 2 exactly when n = 4^α(8β+7); a(n) = 3 exactly when n is a sum of two squares and 3n is a sum of three; a(n) = 6 exactly when n is a sum of two squares and 3n is not a sum of three, equivalently n = 4^α·m with m odd, m ≡ 5 (mod 8), and m a sum of two squares.

## Contents

- `paper/` — the paper (PDF and LaTeX source), licensed CC BY 4.0.
- `lean/A302694.lean` — the Lean 4 formalization, licensed Apache 2.0.
- `lean/ThreeSquaresLib/` — a complete formal proof of the Gauss–Legendre three-square theorem by Juan Pablo Traverso Gianini, Apache 2.0, included unaltered.
- `lean/lakefile.toml`, `lean/lean-toolchain`, `lean/lake-manifest.json` — project configuration (Lean v4.38.0-rc2).

## Verification

Build with `lake build` in the `lean/` directory. The development contains no `sorry`, and the six main results depend only on Lean's standard axioms:

```
'A302694.main' depends on axioms: [propext, choice, Quot.sound]
'A302694.a_mem' depends on axioms: [propext, choice, Quot.sound]
'A302694.a_range' depends on axioms: [propext, choice, Quot.sound]
'A302694.six_form' depends on axioms: [propext, choice, Quot.sound]
'A302694.a_eq_six_iff' depends on axioms: [propext, choice, Quot.sound]
'A302694.legendre' depends on axioms: [propext, choice, Quot.sound]
```

## Disclosure

Roy is a pseudonym. This work was produced with substantial assistance from AI systems, which generated the proof, the exposition, and the Lean formalization. The person behind the pseudonym directed the work and chose the problem, but has not independently verified every step of the proof. The claim of correctness rests on the accompanying Lean formalization, not on independent human checking.

The conjecture originates in OEIS entry A302694; no endorsement, editorial approval, or publication by OEIS is implied.

## Comments

Questions, corrections, and independent checks are welcome in the Issues tab.
