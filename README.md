# Integer superharmonic matrices on the F-lattice: Lean formalization

[![CI](https://github.com/nitromannitol/f-lattice-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/nitromannitol/f-lattice-lean/actions/workflows/ci.yml) [![Comparator audit](https://github.com/nitromannitol/f-lattice-lean/actions/workflows/comparator.yml/badge.svg)](https://github.com/nitromannitol/f-lattice-lean/actions/workflows/comparator.yml)

A Lean 4 formalization of

> Ahmed Bou-Rabee, *Integer superharmonic matrices on the F-lattice*, [arXiv:2110.07556](https://arxiv.org/abs/2110.07556).

The Lean statements follow the final edition of the paper in [paper/](paper/README.md).

The F-lattice is a periodic subgraph of the square lattice with oriented edges. The paper shows that the set of quadratic growths of integer superharmonic functions on the F-lattice is described by an overlapping circle packing. For every rational point on a hyperbola it constructs two recurrent functions, the standard and the alternate odometer, by a recursion on Farey words. The Lean code formalizes this construction and proves the theorem on odometers with no hypotheses.

## Main theorems

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1.1 (circle packing) | `FLatticePaper.circlePackingTheorem` | [Theorems.lean](FLatticePaper/Theorems.lean) |
| Theorem 1.2 (hyperbola) | `FLatticePaper.hyperbolaTheorem` | [Theorems.lean](FLatticePaper/Theorems.lean) |
| Theorem 1.3 (odometers) | `FLatticePaper.Section9.odometersTheorem : OdometersTheorem` | [Section9/OdometersFinal.lean](FLatticePaper/Section9/OdometersFinal.lean) |
| Theorem 9.10 (extension to the plane) | `FLatticePaper.Section9.wordTarget_all` | [Section9/OdometersFinal.lean](FLatticePaper/Section9/OdometersFinal.lean) |

All four have no hypotheses.

`OdometersTheorem` is defined in [Plane/OdometersStatement.lean](FLatticePaper/Plane/OdometersStatement.lean) and [Plane/OdometerTheorem.lean](FLatticePaper/Plane/OdometerTheorem.lean). For every reduced fraction `0 < n/d < 1` it gives two functions on `ℤ²`, both integer superharmonic and recurrent with quadratic growth `M(n,d)`, both satisfying the periodicity condition (9) of the paper, and whose difference is not an integer affine function.

`circlePackingTheorem` and `hyperbolaTheorem` apply `circlePacking_of_odometersTheorem` and `hyperbola_of_odometersTheorem` ([MainTheorems.lean](FLatticePaper/MainTheorems.lean)), which take `OdometersTheorem` as a hypothesis, to `Section9.odometersTheorem`.

[SOURCE-MAP.md](SOURCE-MAP.md) lists the Lean declarations for each numbered statement of the paper, and [STATUS.md](STATUS.md) describes how the proof is organized.

## Checking the proofs

- **No `sorry`.** The library `FLatticePaper` has none.
- **Axioms.** CI prints the axioms of the declarations listed in [checks/HeadlineAxiomReport.lean](checks/HeadlineAxiomReport.lean) and checks with [tools/check_axioms.py](tools/check_axioms.py) that they are only `propext`, `Classical.choice` and `Quot.sound`. The list includes the four theorems above. To print the axioms of the main theorem by hand, run

  ```sh
  printf 'import FLatticePaper\n#print axioms FLatticePaper.Section9.odometersTheorem\n' | lake env lean --stdin
  ```

- **Comparator.** [FLatticeAudit/](FLatticeAudit/README.md) restates Theorems 1.1 and 1.2, with `OdometersTheorem` as a hypothesis, and proves them from the library. The workflow **Comparator audit** checks each proof against its statement with [leanprover/comparator](https://github.com/leanprover/comparator), using the Lean kernel and the independent nanoda kernel.

## Building

Install [elan](https://github.com/leanprover/elan). The toolchain is `leanprover/lean4:v4.32.0` ([lean-toolchain](lean-toolchain)), and Mathlib is pinned in [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json). From the repository root, run

```sh
lake exe cache get          # fetch the Mathlib build cache
lake build                  # build the library FLatticePaper
lake build FLatticeAudit    # build the comparator statements and proofs
lake env lean checks/HeadlineAxiomReport.lean
```

Check the copy of the paper with `sha256sum -c paper.sha256`.

## The paper and the Julia code

[paper/](paper/README.md) contains the TeX source and PDF of the final edition, with a list of its changes from the arXiv version. Julia code that computes the standard and alternate tile odometers is in [paper/Code](paper/Code/README.md) and in [f-lattice-recursion](https://github.com/nitromannitol/f-lattice-recursion).

## Repository layout

```text
FLatticePaper.lean     the root module
FLatticePaper/         the library: Farey (Section 3), Tiles (Sections 4, 5, 7 and 8),
                       Construction (the base cases of Section 6), Plane (functions on ℤ²,
                       growth and recurrence), Section9 (Section 9 and the proof of Theorem 1.3),
                       GeneralK (the lattices F^(k) of Section 1.3)
FLatticeAudit/         the comparator statements and proofs
checks/                Lean files that print axioms and evaluate the constructions on examples
scripts/               Python scripts that check the constructions numerically
tools/                 the axiom checker used by CI
paper/                 the paper and the Julia code
```

## Citing

```bibtex
@misc{bourabee2021integer,
  author        = {Bou-Rabee, Ahmed},
  title         = {Integer superharmonic matrices on the {$F$}-lattice},
  year          = {2021},
  eprint        = {2110.07556},
  archivePrefix = {arXiv}
}
```

## AI disclosure

The Lean code was written with AI assistance, using models from Anthropic (Claude) and OpenAI (GPT), under the direction of the author. Every proof is checked by the Lean kernel.
