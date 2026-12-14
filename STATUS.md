# Status

The main theorems of the paper are proved in Lean with no hypotheses:

| Paper | Lean |
| --- | --- |
| Theorem 1.1 (circle packing) | [`FLatticePaper.circlePackingTheorem`](FLatticePaper/Theorems.lean) |
| Theorem 1.2 (hyperbola) | [`FLatticePaper.hyperbolaTheorem`](FLatticePaper/Theorems.lean) |
| Theorem 1.3 (odometers) | [`FLatticePaper.Section9.odometersTheorem`](FLatticePaper/Section9/OdometersFinal.lean) |
| Theorem 9.10 (extension to the plane) | [`FLatticePaper.Section9.wordTarget_all`](FLatticePaper/Section9/OdometersFinal.lean) |

Theorems 1.1 and 1.2 are [`circlePacking_of_odometersTheorem`](FLatticePaper/MainTheorems.lean) and [`hyperbola_of_odometersTheorem`](FLatticePaper/MainTheorems.lean), which take `OdometersTheorem` as a hypothesis, applied to `Section9.odometersTheorem`.

The statements follow the final edition of the paper in [paper/](paper/README.md). [SOURCE-MAP.md](SOURCE-MAP.md) lists the Lean declarations for each numbered statement.

## How the proof is organized

The proof follows the paper.

1. **Sections 3 to 6.** The Farey recursion and its rotation are in [Farey/](FLatticePaper/Farey). The tilings and zero-one boundary strings of Sections 4 and 5 are in [Tiles/](FLatticePaper/Tiles). The base cases of Section 6 are in [Construction/](FLatticePaper/Construction). The recurrence criterion, Proposition 6.2, is [`recurrent_iff_allowed`](FLatticePaper/Plane/Recurrence.lean). The paper cites it and Lean proves it.
2. **Sections 7 and 8.** The weak odometers, the L-corrections and the tile odometers are built in one induction on the recursion word. The result is [`joint_family_paper`](FLatticePaper/Tiles/JointFamilyPaper.lean), applied to [`corrected_compat_input_paper`](FLatticePaper/Tiles/LOppAltZeroPaper.lean). The second gives the compatibility of the subodometers with the L-corrections in the proof of Lemma 8.4. Together they give the tile odometers of Lemma 8.4 at every word.
3. **Section 9.**
   - The integer functions with prescribed slopes and the functions constructed from them are in [Section9/SlopeGrid/](FLatticePaper/Section9/SlopeGrid): Lemmas 9.1 to 9.4, Lemma 9.6 and Proposition 9.1.
   - The identification with the tile odometers, Lemmas 9.5 and 9.7 to 9.9 and Proposition 9.2, is in the files `Section9/Ident*.lean`.
   - The extension to the plane, Theorem 9.10, is [`wordTarget_all`](FLatticePaper/Section9/OdometersFinal.lean).
   - The distinctness of the two odometers, Lemma 9.11, is [Section9/Distinct.lean](FLatticePaper/Section9/Distinct.lean).
   - [`odometersTheorem`](FLatticePaper/Section9/OdometersFinal.lean) combines them.

Lean uses a few names that the paper does not. The coordinate systems r = 1 and r = 2 of Section 9 are charts one and two. The subtiles of a decomposition are its leaves. The values of the function U of a tile are its readings. The pieces of an L-correction are its stems, bridge and heads.

## Modules

The root module [FLatticePaper.lean](FLatticePaper.lean) imports, directly or not, 1,671 other modules of the project, and CI builds all of them. The four theorems above need 1,504 of them: [Theorems.lean](FLatticePaper/Theorems.lean), [MainTheorems.lean](FLatticePaper/MainTheorems.lean) and the 1,502 modules imported, directly or not, by [Section9/OdometersFinal.lean](FLatticePaper/Section9/OdometersFinal.lean) and [Plane/HyperbolaBoundary.lean](FLatticePaper/Plane/HyperbolaBoundary.lean). Of the other 167, two prove the width bound (9.3) for the alternate tiles (`Section9.AltWidth`, `Section9.AltWidthBase`), and the rest are needed by statements listed in [SOURCE-MAP.md](SOURCE-MAP.md) that the proof of the four theorems does not use, such as Definition 1, Lemma 3.2, Lemma 7.2 (d) and Lemma 7.4 (5).

The folder [GeneralK/](FLatticePaper/GeneralK) concerns the lattices F^(k) of Section 1.3, which are not part of the theorems of the paper. The root module does not import it, and CI does not build it. Its main result is [`growthSet_eq_closure_columnCones`](FLatticePaper/GeneralK/MatrixClassification.lean).

## Statements formalized in part

Three statements of Sections 5 and 7 are formalized in a form that differs from the printed one or covers only part of it. The proof of Theorem 1.3 needs only these forms. The notes in [SOURCE-MAP.md](SOURCE-MAP.md) describe each one.

- Lemma 5.6: the boundary identities of Table 1 are proved for the standard tiles of every word (`Tiles.StandardPseudoSquare.isPseudoSquare_odd`, `isPseudoSquare_even`). The step from Definition 1 to these identities for an arbitrary tile is not formalized.
- Lemma 5.7: the hypothesis is the boundary-word form `Tiles.PseudoSquare.IsPseudoSquare` of Lemma 5.6, not Definition 1.
- Lemma 7.2 (d): proved for subtiles of different parents and for the two copies of each doubled tile (`Tiles.SharedBoundaryDoubled.standardTile_sharedBoundary`). Two other copies of one parent can share a whole cell, so their shared part is not only boundary (`Tiles.SharedBoundaryDoubled.sameParent_subtiles_share_cell`).
