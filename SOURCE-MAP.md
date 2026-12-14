# Source map

This file lists, for each numbered statement of the paper, the Lean declarations that formalize it. Statement numbers are those of [paper/farey_recursion.pdf](paper/farey_recursion.pdf), and lines refer to [paper/farey_recursion.tex](paper/farey_recursion.tex). An entry `A.B.c` names the declaration `c` in the file `FLatticePaper/A/B.lean`, and a bare name is in the file of the entry before it. A note describes the Lean form where it differs from the printed statement or covers only part of it.

The odometer theorem, Theorem 1.3, is the Lean theorem `FLatticePaper.Section9.odometersTheorem` in [Section9/OdometersFinal.lean](FLatticePaper/Section9/OdometersFinal.lean). Its proof uses the results of Sections 3 to 9 listed below; [STATUS.md](STATUS.md) describes how they fit together.

## Section 1

| Statement | Line | Lean | Note |
| --- | --- | --- | --- |
| Theorem 1.1 `theorem:circle_packing` | [90](paper/farey_recursion.tex#L90) | `Theorems.circlePackingTheorem`, which is `MainTheorems.circlePacking_of_odometersTheorem` applied to `Section9.OdometersFinal.odometersTheorem` | |
| Theorem 1.2 `theorem:hyperbola` | [122](paper/farey_recursion.tex#L122) | `Theorems.hyperbolaTheorem`, which is `MainTheorems.hyperbola_of_odometersTheorem` applied to `Section9.OdometersFinal.odometersTheorem` | |
| Theorem 1.3 `theorem:odometers` | [176](paper/farey_recursion.tex#L176) | `Section9.OdometersFinal.odometersTheorem`; the statement is `Plane.OdometersStatement.OdometersTheorem` and `Plane.OdometerTheorem.OdometersTheoremAt` | The two odometers are also distinct and their difference is not an integer affine function. |

The basic objects of Section 1 are in [Graph.lean](FLatticePaper/Graph.lean): `Site`, `Field`, `laplacian`, `Superharmonic` and the in-neighbors of a site. `Plane.OdometerTheorem.IsOdometer` and `Plane.OdometerTheorem.SatisfiesPeriodicity` state the definition of an odometer and the periodicity condition (9).

## Sections 3 and 4

| Statement | Line | Lean | Note |
| --- | --- | --- | --- |
| Lemma 3.1 | [425](paper/farey_recursion.tex#L425) | `Farey.MatrixLattice.integralLattice_eq_span` |  |
| Lemma 3.2 | [458](paper/farey_recursion.tex#L458) | `Farey.SlopeDensity.slopeValue_dense` |  |
| Lemma 3.3 `lemma:recursion-unique` | [510](paper/farey_recursion.tex#L510) | `Farey.RecursionLemmas.recursion_unique`, `parentsAt_injective` |  |
| Lemma 3.4 `lemma:rot_parity-laplace` | [541](paper/farey_recursion.tex#L541) | `Farey.RotationLattice.rot_parity_laplace` |  |
| Lemma 3.5 `lemma:rot_child_commute` | [586](paper/farey_recursion.tex#L586) | `Farey.RecursionLemmas.rot_child_commute` |  |
| Lemma 3.6 `lemma:rot_invariance` | [606](paper/farey_recursion.tex#L606) | `Farey.RecursionLemmas.rot_invariance` |  |
| Lemma 3.7 `lemma:lattice_rotation` | [685](paper/farey_recursion.tex#L685) | `Farey.RotationLattice.lattice_rotation_odd`, `lattice_rotation_even` |  |
| Proposition 4.1 `prop:tiling_criteria` | [746](paper/farey_recursion.tex#L746) | `Tiles.TilingCriteria.tiling_criteria` |  |
| Lemma 4.1 `lemma:almost_square_tiling` | [781](paper/farey_recursion.tex#L781) | `Tiles.AlmostTilingAssembly.almost_square_tiling`; packing in `Tiles.StandardAll` | The packing clause at lines 812–813 is proved for every standard tile. |

## Section 5

| Statement | Line | Lean | Note |
| --- | --- | --- | --- |
| Lemma 5.1 `lemma:almost_palindrome` | [988](paper/farey_recursion.tex#L988) | `Tiles.BinaryWords.almost_palindrome_one`, `almost_palindrome_two`, `almost_palindrome_three` |  |
| Lemma 5.2 `lemma:pairwise_compatibility` | [1120](paper/farey_recursion.tex#L1120) | `Tiles.Gluing.exists_compatible_iff_walkSum_eq_zero`, `compatible_unique` | The condition on the offset constants around closed paths is `walkSum = 0`. |
| Lemma 5.3 `lemma:almost_palindrome_offset` | [1164](paper/farey_recursion.tex#L1164) | `Tiles.BoundaryStrings.almost_palindrome_offset` |  |
| Lemma 5.4 `lemma:zero-one-fixed-offsets` | [1358](paper/farey_recursion.tex#L1358) | `Tiles.BoundaryStrings.zeroOne_fixed_offsets_horizontal`, `zeroOne_fixed_offsets_vertical`; `Tiles.StackFinalAssembly` |  |
| Lemma 5.5 `lemma:stacked_zero_one_string` | [1594](paper/farey_recursion.tex#L1594) | `Tiles.FirstSentenceSurgical`; `Tiles.SurgicalSlopes`; `Tiles.StackedMoreover` | The second sentence is `Tiles.HorizontalEnlargedCross.horizontalMoreover_proof` and `Tiles.VerticalMoreoverProof.verticalMoreover_proof`. |
| Definition 1 `def:tile_boundary_strings` | [1648](paper/farey_recursion.tex#L1648) | `Tiles.PseudoSquareAnchored.IsPseudoSquareAnchoredPt`; `Tiles.PseudoSquareRespects.RespectsPseudoSquare` | The first paragraph is `IsPseudoSquareAnchoredPt` and the second is `RespectsPseudoSquare`. On a tile with lower-left point 0, `RespectsPseudoSquare` is `Tiles.SurgicalWeak.RespectsAnchored` together with the covering clause (`respectsPseudoSquare_iff_respectsAnchored`). `Tiles.PseudoSquare.IsPseudoSquare` is the boundary-word form of Lemmas 5.6 and 5.7. |
| Lemma 5.6 `lemma:pseudo-square-boundary-word` | [1708](paper/farey_recursion.tex#L1708) | `Tiles.PseudoSquare.pseudoSquare_boundaryWord`, `pseudoSquare_halfTurn`, `pseudoSquare_quarterTurn` | The boundary identities of Table 1 hold for both standard tiles of every word: `Tiles.StandardPseudoSquare.isPseudoSquare_odd`, `isPseudoSquare_even`. Lemma 5.6 is proved for these tiles. For an arbitrary tile that is a pseudo-square in the sense of Definition 1 it is not formalized. |
| Lemma 5.7 `lemma:common-extension-pseudo-square` | [1732](paper/farey_recursion.tex#L1732) | `Tiles.CommonExtension.common_extension_almost`, `common_extension_unique`; `Tiles.CommonExtensionFamily`, `Tiles.CommonExtensionStandard`, `Tiles.CommonExtensionWitness` | The condition on the offset constants for both standard tiles is `Tiles.ClosedWalkOdd` and `Tiles.ClosedWalkEven`. The strings cover the boundary of the overlaps by `Tiles.OverlapSides`, `Tiles.HorizontalSides`, `Tiles.HorizontalTop`, `Tiles.VerticalCover` and `Tiles.VerticalH2`. The hypothesis is the boundary-word form `Tiles.PseudoSquare.IsPseudoSquare` of Lemma 5.6, not Definition 1. |
| Definition 2 `def:partial_tile_boundary_strings` | [1755](paper/farey_recursion.tex#L1755) | `Tiles.PartialBoundary` |  |

## Section 6

| Statement | Line | Lean | Note |
| --- | --- | --- | --- |
| Proposition 6.1 `prop:base_cases` | [1921](paper/farey_recursion.tex#L1921) | `Construction.PropBaseCases.prop_base_cases_*`; `Construction.PropBaseCasesE`; `Construction.PropBaseCasesFG`; `Construction.PropBaseCasesOdo` | Part (d) is `Tiles.PseudoSquarePaperResults.base_tiles_pseudoSquare`, with the words of the table `prop_base_cases_d_words`, and `prop_base_cases_d` for the odometers. Part (e) is `Construction.PropBaseCasesE.prop_base_cases_e`. |
| Proposition 6.2 `prop:recurrence` | [2033](paper/farey_recursion.tex#L2033) | `Plane.Recurrence.recurrent_iff_allowed` | The paper cites this result. Lean proves it. |
| Lemma 6.1 `lemma:checkerboard_recurrence` | [2043](paper/farey_recursion.tex#L2043) | `Endpoint.zeroEndpoint`, `zeroEndpoint_recurrent` |  |
| Lemma 6.2 `lemma:basecase_3k_even_std` | [2102](paper/farey_recursion.tex#L2102) | `Construction.BaseCaseRecurrence.paperStairTile`, `paperStairValue`, `staircase_recurrent` | The pseudo-square clause is `Tiles.PseudoSquareBaseLemmas.lemma_6_2`. |
| Lemma 6.3 `lemma:basecase_2k_odd_std` | [2201](paper/farey_recursion.tex#L2201) | `Construction.NearOneBaseCases.paperNearStairTile`, `paperNearStairValue`, `near_staircase_base` | The pseudo-square clause is `Tiles.PseudoSquareBaseLemmas.lemma_6_3`. |
| Lemma 6.4 `lemma:basecase_3k_even_alt` | [2242](paper/farey_recursion.tex#L2242) | `Construction.BaseCaseRecurrence.paperStairAltTile`, `alt_staircase_recurrent`; `Tiles.AltStairPseudo` | The pseudo-square clause is `Tiles.AltStairRespects.altStair_respectsPartialHAt`. |
| Lemma 6.5 `lemma:basecase_2k_odd_alt` | [2282](paper/farey_recursion.tex#L2282) | `Construction.NearOneBaseCases.paperNearStairAltTile`, `paperNearStairAltValue` | The pseudo-square clause is `Tiles.NearStairVerticalRespects.pq_respectsPartialV`. |
| Lemma 6.6 `lemma:staircase_laplacian` | [2335](paper/farey_recursion.tex#L2335) | `Construction.BaseCaseLaplacian.staircase_laplacian`, `alt_staircase_laplacian`; `Construction.StaircaseRotationTile.staircase_laplacian_rotation`, `staircase_alt_laplacian_rotation` | The rotation identities hold on all of ℤ² for the translation by e₂. |
| Lemma 6.7 `lemma:basecase_3k_odd_std` | [2397](paper/farey_recursion.tex#L2397) | `Construction.BaseCaseRecurrence.paperLadderTile`, `paperLadderValue`, `doubled_staircase_recurrent` | The pseudo-square clause is `Tiles.PseudoSquareBaseLemmas.lemma_6_7`. |
| Lemma 6.8 `lemma:basecase_2k_even_std` | [2424](paper/farey_recursion.tex#L2424) | `Construction.NearOneBaseCases.paperNearLadderTile`, `paperNearLadderValue` | The pseudo-square clause is `Tiles.PseudoSquareBaseLemmas.lemma_6_8`. |
| Lemma 6.9 `lemma:basecase_3k_odd_alt` | [2451](paper/farey_recursion.tex#L2451) | `Construction.BaseCaseRecurrence.paperLadderAltValue` | The pseudo-square clause is `Tiles.LadderVerticalRespects.lv_respectsPartialV`. |
| Lemma 6.10 `lemma:basecase_2k_even_alt` | [2500](paper/farey_recursion.tex#L2500) | `Construction.NearOneBaseCases.paperNearLadderAltTile`, `paperNearLadderAltValue` | The pseudo-square clause is `Tiles.NearLadderAltRespects.nla_respectsPartialH`. |
| Lemma 6.11 `lemma:doubled_staircase_laplacian` | [2550](paper/farey_recursion.tex#L2550) | `Construction.BaseCaseLaplacian.doubled_staircase_laplacian`, `doubled_alt_staircase_laplacian`; `Construction.LadderRotationTile.doubled_staircase_laplacian_rotation`; `Construction.LadderRotationAlt.doubled_alt_laplacian_rotation` | The rotation identities hold on all of ℤ², the alternate one with the affine term z₁ + 1. |
| Lemma 6.12 `lemma:rot_recurrence_invariance` | [2597](paper/farey_recursion.tex#L2597) | `Plane.RecurrenceRotation.Recurrent.quarterTurn` |  |
| Lemma 6.13 `lemma:staircase_recurrent` | [2612](paper/farey_recursion.tex#L2612) | `Construction.BaseCaseRecurrence.staircase_recurrent` |  |
| Lemma 6.14 `lemma:alt-staircase-recurrent` | [2678](paper/farey_recursion.tex#L2678) | `Construction.BaseCaseRecurrence.alt_staircase_recurrent` |  |
| Lemma 6.15 `lemma:doubled-staircase-recurrent` | [2756](paper/farey_recursion.tex#L2756) | `Construction.BaseCaseRecurrence.doubled_staircase_recurrent` |  |
| Lemma 6.16 `lemma:doubled-alt-staircase-recurrent` | [2821](paper/farey_recursion.tex#L2821) | `Construction.BaseCaseRecurrence.doubled_alt_staircase_recurrent` |  |

## Section 7

| Statement | Line | Lean | Note |
| --- | --- | --- | --- |
| Definition 3 `def:standard_tiles` | [2891](paper/farey_recursion.tex#L2891) | `Tiles.StandardTiles.oddTile`, `evenTile`, `oddChildB`, `evenChildB`; `Tiles.StandardBaseBridge` |  |
| Lemma 7.1 `lemma:standard_boundary_word_recursion` | [2973](paper/farey_recursion.tex#L2973) | `Tiles.StandardTiles.rot_standard_tiles`; `Tiles.StandardBoundary`; `Tiles.StandardAll.boundaryTilingOdd_all`, `boundaryTilingEven_all` |  |
| Lemma 7.2 `lemma:standard_tile_properties` | [3255](paper/farey_recursion.tex#L3255) | `Tiles.StandardPacking`; `Tiles.StringCorners`; `Tiles.InterfaceStacked`; `Tiles.StandardPseudoSquareAnchored`; `Tiles.SharedBoundaryDoubled.standardTile_sharedBoundary` | Parts (a) to (c) are proved, the vertical part of (c) as `Tiles.VerticalH2.standard_vertical_surrounding_odd`, `standard_vertical_surrounding_even`. Part (b) is `Tiles.StandardPseudoSquareAnchored.standard_tile_pseudoSquare_odd`, `standard_tile_pseudoSquare_even`, and for every reduced 0 < n/d < 1 `Tiles.PseudoSquarePaperResults.standard_tile_pseudoSquare_fraction`. Part (d) is `standardTile_sharedBoundary` at every word that is not a base word. Two subtiles of different parents, and the two copies of each doubled tile, share no cell, and every common site lies on the two strands of a stacked string. Two other copies of one parent can share a whole cell, so their shared part is not only boundary (`Tiles.SharedBoundaryDoubled.sameParent_subtiles_share_cell`; the paper removes such overlaps in the proof of Lemma 7.3). |
| Definition 4 `def:partial_tile` | [3408](paper/farey_recursion.tex#L3408) | `Tiles.SurgicalPartial.IsPartialTile` |  |
| Definition 5 `def:standard_odometer_doubling` | [3468](paper/farey_recursion.tex#L3468) | `Tiles.SurgicalPartial.doubledTile`; `Tiles.SurgicalDict` |  |
| Definition 6 `def:weak_standard_odometers` | [3490](paper/farey_recursion.tex#L3490) | `Tiles.SurgicalOdometerStep`; `Tiles.SurgicalWeakOdometers`; `Tiles.JointFamily.WeakPart` |  |
| Lemma 7.3 `lemma:weak_standard_odometer_properties` | [3512](paper/farey_recursion.tex#L3512) | `Tiles.WeakStandardWitness.joint_family_paper_with_weak_standard`; `Tiles.SurgicalCorners`; `Tiles.SurgicalCornerThird.corner_3_family`, `corner_3_family_even`; `Tiles.WeakCorrectedCornersOdd.corner_affine_paper`, `Tiles.WeakCorrectedCornersEven.corner_affine_paper` | For the tile odometers of `Tiles.JointFamilyPaper.joint_family_paper`. Part (a) in the sense of Definition 1 is `Tiles.PseudoSquarePaperResults.respects_of_jointFamily`. |
| Definition 7 `def:alternate_tiles` | [3623](paper/farey_recursion.tex#L3623) | `Tiles.SurgicalAltTiles` (`altOddPieces`, `altEvenPieces`) with `Tiles.PaperAltBase.paperAltBaseTiles` |  |
| Lemma 7.4 `lemma:alternate_tile_properties` | [3758](paper/farey_recursion.tex#L3758) | `Tiles.AltRotStep`; `Tiles.AltItem2All`; `Tiles.AltItem3`; `Tiles.AltItem4Text`; `Tiles.SharedBoundaryStacked.alternateTile_sharedBoundary_stacked` | Part (1) is `altItem1Rotation` and `altItem1Symmetric`, (2) is `Tiles.AltItem2All.altItem2`, (3) is `alt_item3_even` and `alt_item3_odd`, and (4) is `alt_item4_odd` and `alt_item4_even` at every word that is not a base case. Part (5) is `alternateTile_sharedBoundary_stacked` at every word that is not a base word: standard subtiles of different parents share no cell, and every common site lies on the two strands of a stacked string. |
| Definition 8 `def:alternate_doubled_tile` | [3949](paper/farey_recursion.tex#L3949) | `Tiles.AltDoubledTile.altDoubledTile` |  |
| Definition 9 `def:weak_alternate_odometers` | [3965](paper/farey_recursion.tex#L3965) | `Tiles.SurgicalAltOdometers.IsWeakAltFamily`; `Tiles.WeakAltFamilyComposition.WeakAlternatePart`; `Tiles.SurgicalAltTiles` |  |
| Lemma 7.5 `lemma:weak_alternate_odometer_properties` | [3984](paper/farey_recursion.tex#L3984) | `Tiles.WeakAltFamilyComposition.joint_family_paper_with_weak_properties`; `Tiles.WeakRationalCoverage.rational_coverage_of_paper_family` | For the tile odometers of `Tiles.JointFamilyPaper.joint_family_paper`. |

## Section 8

| Statement | Line | Lean | Note |
| --- | --- | --- | --- |
| Definition 10 `def:odd_l_correction` | [4049](paper/farey_recursion.tex#L4049) | `Tiles.LCorrections.oddTexK`, `oddBridgeShift`, `oddLCorrection` |  |
| Definition 11 `def:even_l_correction` | [4105](paper/farey_recursion.tex#L4105) | `Tiles.LCorrections.evenTexK`, `evenLCorrection` |  |
| Lemma 8.1 `lemma:l_correc_properties` | [4161](paper/farey_recursion.tex#L4161) | `Tiles.LCorrecProps`; `Tiles.LCorrecRecursion`; `Tiles.LCorrecCellSides.lCorrecSides_of_family`; `Tiles.LCorrecCellProperties` | The cells of the L-corrections are `Tiles.EvenLCorrectionCells.even_l_cells_eq_even_cell` and `Tiles.OddLCorrectionCells.odd_l_cells_eq_vector_form`. Part (1) is `lCorrecRotation_of_jointFamily` and part (2) is `lCorrecSides_of_family`. |
| Definition 12 `def:tile_odometer` | [4284](paper/farey_recursion.tex#L4284) | `Tiles.JointFamily` (`TilePart`, `LPart`, `IsJointFamily`) |  |
| Lemma 8.2 `lemma:corrected_standard_domain` | [4308](paper/farey_recursion.tex#L4308) | `Tiles.CorrectedDomains.correctedCells` | The statement `Tiles.LCorrecProps.CorrectedCells` covers the standard tiles and, as in Lemma 9.9, the alternate tiles. |
| Lemma 8.3 `lemma:l_correct_existence` | [4438](paper/farey_recursion.tex#L4438) | `Tiles.JointFamily.LPart`; `Tiles.LStepAssembly.lStep_of_inputs`; `Tiles.LPiecesAgreeAssembly.lPiecesAgree_of`; `Tiles.LStepBasePrefix.evenBasePrefix_paper` |  |
| Lemma 8.4 `lemma:tile-odometer-existence` | [4516](paper/farey_recursion.tex#L4516) | `Tiles.JointFamilyPaper.joint_family_paper`, `tile_odometers_paper`, with `Tiles.LOppAltZeroPaper.corrected_compat_input_paper` | Sections 7 and 8 are one induction on the recursion word. `corrected_compat_input_paper` proves the compatibility of the subodometers with the L-corrections, the hypothesis of `joint_family_paper`. The standard tile odometers respect `(w_h(n/d), w_v(n/d))` in the sense of Definition 1 by `Tiles.PseudoSquarePaperResults.tile_odometers_respect`. |

## Section 9

| Statement | Line | Lean | Note |
| --- | --- | --- | --- |
| Lemma 9.1 `lemma:slope_function` | [4945](paper/farey_recursion.tex#L4945) | `Section9.SlopeGrid.Grid.exists_isGridFun`, `isGridFun_unique`, `isGridFun_le` ([SlopeGrid/Grid.lean](FLatticePaper/Section9/SlopeGrid/Grid.lean)) |  |
| Lemma 9.2 `lemma:inverse_binary` | [4987](paper/farey_recursion.tex#L4987) | `Section9.SlopeGrid.Inverse.extremaExist_of_mixed`, `binaryHeight_invField` ([SlopeGrid/Inverse.lean](FLatticePaper/Section9/SlopeGrid/Inverse.lean), [SlopeGrid/Thresholds.lean](FLatticePaper/Section9/SlopeGrid/Thresholds.lean)) |  |
| Proposition 9.1 `prop:no_forbidden` | [5033](paper/farey_recursion.tex#L5033) | `Section9.SlopeGrid.Compare.noForbidden_invField` ([SlopeGrid/Compare.lean](FLatticePaper/Section9/SlopeGrid/Compare.lean), [SlopeGrid/Lowered.lean](FLatticePaper/Section9/SlopeGrid/Lowered.lean)); `Section9.Criterion.recurrent_of_noForbidden` ([Criterion.lean](FLatticePaper/Section9/Criterion.lean)) |  |
| Lemma 9.3 `lemma:coordinates` | [5133](paper/farey_recursion.tex#L5133) | [SlopeGrid/Moves.lean](FLatticePaper/Section9/SlopeGrid/Moves.lean), [SlopeGrid/Equivariance.lean](FLatticePaper/Section9/SlopeGrid/Equivariance.lean), [SlopeGrid/Periods.lean](FLatticePaper/Section9/SlopeGrid/Periods.lean), [SlopeGrid/ChartChange.lean](FLatticePaper/Section9/SlopeGrid/ChartChange.lean), [SlopeGrid/ChartNormalize.lean](FLatticePaper/Section9/SlopeGrid/ChartNormalize.lean) | Lean calls the coordinate systems r = 1 and r = 2 charts one and two, and the coordinates of a tile its chart. |
| Lemma 9.4 `lemma:rectangles` | [5243](paper/farey_recursion.tex#L5243) | `Section9.SlopeGrid.ChartRectangle.rectangleInduction`, `physicalC` ([SlopeGrid/ChartRectangle.lean](FLatticePaper/Section9/SlopeGrid/ChartRectangle.lean)), with the files `SlopeGrid/Chart*.lean` and [SlopeGrid/PhysicalMixed.lean](FLatticePaper/Section9/SlopeGrid/PhysicalMixed.lean) |  |
| Lemma 9.5 `lemma:determination_offsets` | [5314](paper/farey_recursion.tex#L5314) | `Section9.IdentTransport.transportStatement` ([IdentTransport.lean](FLatticePaper/Section9/IdentTransport.lean)); the definition before it is in [IdentDefs.lean](FLatticePaper/Section9/IdentDefs.lean) |  |
| Lemma 9.6 `lemma:unit_square` | [5321](paper/farey_recursion.tex#L5321) | `Section9.SlopeGrid.Square.square_W`, `square_F`, `square_origin` ([SlopeGrid/Square.lean](FLatticePaper/Section9/SlopeGrid/Square.lean)) |  |
| Lemma 9.7 `lemma:base_values` | [5354](paper/farey_recursion.tex#L5354) | `Section9.IdentBaseAlt.baseReadingsStatement` ([IdentBaseStd.lean](FLatticePaper/Section9/IdentBaseStd.lean), [IdentBaseAlt.lean](FLatticePaper/Section9/IdentBaseAlt.lean), [IdentBaseAltCore.lean](FLatticePaper/Section9/IdentBaseAltCore.lean)) |  |
| Lemma 9.8 `lemma:subtile_offsets` | [5400](paper/farey_recursion.tex#L5400) | `Section9.IdentPlaceIn.placementStatement_of_parts` ([IdentPlaceIn.lean](FLatticePaper/Section9/IdentPlaceIn.lean), `IdentPlace*.lean`); `Section9.IdentMeetAll.meetStatement` ([IdentMeetAll.lean](FLatticePaper/Section9/IdentMeetAll.lean), `IdentMeet*.lean`); [IdentLeaves.lean](FLatticePaper/Section9/IdentLeaves.lean) | Lean calls the subtiles of a decomposition its leaves. |
| Lemma 9.9 `lemma:elongated_domain` | [5440](paper/farey_recursion.tex#L5440) | `Tiles.CorrectedDomains.correctedCells`; `Section9.IdentCover.coverStatement_of_leafOmitCover` ([IdentCover.lean](FLatticePaper/Section9/IdentCover.lean), `IdentCoverOmit*.lean`) |  |
| Proposition 9.2 `prop:identification` | [5525](paper/farey_recursion.tex#L5525) | `Section9.OdometersFinal.identificationStatement` ([OdometersFinal.lean](FLatticePaper/Section9/OdometersFinal.lean)), from `Section9.IdentInduction.identificationStatement_of` ([IdentInduction.lean](FLatticePaper/Section9/IdentInduction.lean)), [IdentLeafRead.lean](FLatticePaper/Section9/IdentLeafRead.lean) and [IdentLettersHead.lean](FLatticePaper/Section9/IdentLettersHead.lean) | Lean calls the values of the function U of a tile its readings. |
| Theorem 9.10 `theorem:global_extension` | [5547](paper/farey_recursion.tex#L5547) | `Section9.OdometersFinal.wordTarget_all` ([OdometersFinal.lean](FLatticePaper/Section9/OdometersFinal.lean)); [WordTargetAll.lean](FLatticePaper/Section9/WordTargetAll.lean), [Swap.lean](FLatticePaper/Section9/Swap.lean), [TargetBase.lean](FLatticePaper/Section9/TargetBase.lean), [Rotation.lean](FLatticePaper/Section9/Rotation.lean), [PlaneFields.lean](FLatticePaper/Section9/PlaneFields.lean) |  |
| Lemma 9.11 `lemma:distinct` | [5559](paper/farey_recursion.tex#L5559) | `Section9.Distinct.evenPairDistinct`, `oddPairDistinct` ([Distinct.lean](FLatticePaper/Section9/Distinct.lean)); [HalfTurnIncrements.lean](FLatticePaper/Section9/HalfTurnIncrements.lean) |  |
| Proof of Theorem 1.3 | [5594](paper/farey_recursion.tex#L5594) | `Section9.OdometersFinal.odometersTheorem` ([OdometersFinal.lean](FLatticePaper/Section9/OdometersFinal.lean)), from `Section9.Distinct.odometersTheorem_of_wordTargets_family` ([Distinct.lean](FLatticePaper/Section9/Distinct.lean)) | |
