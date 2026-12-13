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

## Other declarations

Some files state the odometer theorem or parts of it from named hypotheses: `FLatticePaper/*Headline.lean`, [OdometersInputs.lean](FLatticePaper/OdometersInputs.lean), [Plane/GlobalOdometersAll.lean](FLatticePaper/Plane/GlobalOdometersAll.lean) and the theorems `odometersTheorem_of_*` in [MainTheorems.lean](FLatticePaper/MainTheorems.lean). The proof of `Section9.odometersTheorem` does not import them.

The root module [FLatticePaper.lean](FLatticePaper.lean) imports 3,015 other modules of the project. The four theorems above need 1,504 of them: [Theorems.lean](FLatticePaper/Theorems.lean), [MainTheorems.lean](FLatticePaper/MainTheorems.lean) and the 1,502 modules imported, directly or not, by [Section9/OdometersFinal.lean](FLatticePaper/Section9/OdometersFinal.lean) and [Plane/HyperbolaBoundary.lean](FLatticePaper/Plane/HyperbolaBoundary.lean). Their proofs use no declaration of the other 1,511 modules. These are the files with named hypotheses above, the modules imported by [MainTheorems.lean](FLatticePaper/MainTheorems.lean) for its theorems `odometersTheorem_of_*` and the modules imported by those (867 in [Plane/Induction/](FLatticePaper/Plane/Induction), 587 in [Tiles/](FLatticePaper/Tiles), 37 in [Construction/](FLatticePaper/Construction), 9 elsewhere in [Plane/](FLatticePaper/Plane)), and `Farey.RationalBirth`, `Farey.SlopeDensity` (Lemma 3.2), `Section9.AltWidth` and `Section9.AltWidthBase`. They are kept, and CI builds them.

The folder [GeneralK/](FLatticePaper/GeneralK) concerns the lattices F^(k) of Section 1.3, which are not part of the theorems of the paper. Its main result is [`growthSet_eq_closure_columnCones`](FLatticePaper/GeneralK/MatrixClassification.lean).

## Statements formalized in part

Three statements of Sections 5 and 7 are formalized in a form that differs from the printed one or covers only part of it. The proof of Theorem 1.3 needs only these forms. The notes in [SOURCE-MAP.md](SOURCE-MAP.md) describe each one.

- Definition 1: the strings of a pseudo-square are anchored at the corner of the tile (`IsPseudoSquareAnchoredPt`).
- Lemma 7.2 (d): the strands of a stacked string at a point of a mixed overlap are proved when the prefix of the word is not a base word, and at the words 1, 3^(k+1)1 and 3^(k+1)2.
- Lemma 7.4 (5): proved with the stacked strings of Lemma 7.2 (d) when the prefix of the word is not a base word.
