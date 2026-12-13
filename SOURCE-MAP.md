# Source map

This file lists, for each numbered statement of the paper, the Lean declarations that formalize it. Statement numbers are those of [paper/farey_recursion.pdf](paper/farey_recursion.pdf), and lines refer to [paper/farey_recursion.tex](paper/farey_recursion.tex). An entry `A.B.c` names the declaration `c` in the file `FLatticePaper/A/B.lean`, and a bare name is in the file of the entry before it. A note describes the Lean form where it differs from the printed statement or covers only part of it.

The odometer theorem, Theorem 1.3, is the Lean theorem `FLatticePaper.Section9.odometersTheorem` in [Section9/OdometersFinal.lean](FLatticePaper/Section9/OdometersFinal.lean). Its proof uses the results of Sections 3 to 9 listed below; [STATUS.md](STATUS.md) describes how they fit together.

## Section 1

| Statement | Line | Lean | Note |
| --- | --- | --- | --- |
| Theorem 1.1 `theorem:circle_packing` | [90](paper/farey_recursion.tex#L90) | `MainTheorems.circlePacking_of_odometersTheorem` | Stated with `OdometersTheorem` as a hypothesis, which `Section9.OdometersFinal.odometersTheorem` proves. |
| Theorem 1.2 `theorem:hyperbola` | [122](paper/farey_recursion.tex#L122) | `MainTheorems.hyperbola_of_odometersTheorem` | Stated with `OdometersTheorem` as a hypothesis, which `Section9.OdometersFinal.odometersTheorem` proves. |
| Theorem 1.3 `theorem:odometers` | [176](paper/farey_recursion.tex#L176) | `Section9.OdometersFinal.odometersTheorem`; the statement is `Plane.OdometersStatement.OdometersTheorem` and `Plane.OdometerTheorem.OdometersTheoremAt` | The two odometers are also distinct and their difference is not an integer affine function. |

The basic objects of Section 1 are in [Graph.lean](FLatticePaper/Graph.lean): `Site`, `Field`, `laplacian`, `Superharmonic` and the in-neighbors of a site. `Plane.OdometerTheorem.IsOdometer` and `Plane.OdometerTheorem.SatisfiesPeriodicity` state the definition of an odometer and the periodicity condition (9).

## Sections 3 and 4

| Statement | Line | Lean | Note |
| --- | --- | --- | --- |
| Lemma 3.1 | [425](paper/farey_recursion.tex#L425) | `Farey.MatrixLattice.integralLattice_eq_span` |  |
| Lemma 3.2 | [458](paper/farey_recursion.tex#L458) | `Farey.SlopeDensity.slopeValue_dense` |  |
| Lemma 3.3 `lemma:recursion-unique` | [510](paper/farey_recursion.tex#L510) | `Farey.RecursionLemmas.recursion_unique`, `parentsAt_injective` |  |
| Lemma 3.4 `lemma:rot_parity-laplace` | [540](paper/farey_recursion.tex#L540) | `Farey.RotationLattice.rot_parity_laplace` |  |
| Lemma 3.5 `lemma:rot_child_commute` | [585](paper/farey_recursion.tex#L585) | `Farey.RecursionLemmas.rot_child_commute` |  |
| Lemma 3.6 `lemma:rot_invariance` | [605](paper/farey_recursion.tex#L605) | `Farey.RecursionLemmas.rot_invariance` |  |
| Lemma 3.7 `lemma:lattice_rotation` | [684](paper/farey_recursion.tex#L684) | `Farey.RotationLattice.lattice_rotation_odd`, `lattice_rotation_even` |  |
| Proposition 4.1 `prop:tiling_criteria` | [745](paper/farey_recursion.tex#L745) | `Tiles.TilingCriteria.tiling_criteria` |  |
| Lemma 4.1 `lemma:almost_square_tiling` | [780](paper/farey_recursion.tex#L780) | `Tiles.AlmostTilingAssembly.almost_square_tiling`; packing in `Tiles.StandardAll` | The packing clause at lines 812–813 is proved for every standard tile. |

## Section 5

| Statement | Line | Lean | Note |
| --- | --- | --- | --- |
| Lemma 5.1 `lemma:almost_palindrome` | [987](paper/farey_recursion.tex#L987) | `Tiles.BinaryWords.almost_palindrome_one`, `almost_palindrome_two`, `almost_palindrome_three` |  |
| Lemma 5.2 `lemma:pairwise_compatibility` | [1119](paper/farey_recursion.tex#L1119) | `Tiles.Gluing.exists_compatible_iff_walkSum_eq_zero`, `compatible_unique` | The condition on the offset constants around closed paths is `walkSum = 0`. |
| Lemma 5.3 `lemma:almost_palindrome_offset` | [1163](paper/farey_recursion.tex#L1163) | `Tiles.BoundaryStrings.almost_palindrome_offset` |  |
| Lemma 5.4 `lemma:zero-one-fixed-offsets` | [1357](paper/farey_recursion.tex#L1357) | `Tiles.BoundaryStrings.zeroOne_fixed_offsets_horizontal`, `zeroOne_fixed_offsets_vertical`; `Tiles.StackFinalAssembly` |  |
| Lemma 5.5 `lemma:stacked_zero_one_string` | [1593](paper/farey_recursion.tex#L1593) | `Tiles.FirstSentenceSurgical`; `Tiles.SurgicalSlopes`; `Tiles.StackedMoreover` | The second sentence is `Tiles.HorizontalEnlargedCross.horizontalMoreover_proof` and `Tiles.VerticalMoreoverProof.verticalMoreover_proof`. |
| Definition 1 `def:tile_boundary_strings` | [1647](paper/farey_recursion.tex#L1647) | `Tiles.PseudoSquare.IsPseudoSquare`; `Tiles.PseudoSquareAnchored.IsPseudoSquareAnchoredPt` | The definition is `IsPseudoSquareAnchoredPt`. `IsPseudoSquare` is a variant with the strings at fixed offsets. |
| Lemma 5.6 `lemma:pseudo-square-boundary-word` | [1707](paper/farey_recursion.tex#L1707) | `Tiles.PseudoSquare.pseudoSquare_boundaryWord`, `pseudoSquare_halfTurn`, `pseudoSquare_quarterTurn` | The boundary identities of Table 1 hold for both standard tiles of every word: `Tiles.StandardPseudoSquare.isPseudoSquare_odd`, `isPseudoSquare_even`. |
| Lemma 5.7 `lemma:common-extension-pseudo-square` | [1731](paper/farey_recursion.tex#L1731) | `Tiles.CommonExtension.common_extension_almost`, `common_extension_unique`; `Tiles.CommonExtensionFamily`, `Tiles.CommonExtensionStandard`, `Tiles.CommonExtensionWitness` | The condition on the offset constants for both standard tiles is `Tiles.ClosedWalkOdd` and `Tiles.ClosedWalkEven`. The strings cover the boundary of the overlaps by `Tiles.OverlapSides`, `Tiles.HorizontalSides`, `Tiles.HorizontalTop`, `Tiles.VerticalCover` and `Tiles.VerticalH2`. |
| Definition 2 `def:partial_tile_boundary_strings` | [1754](paper/farey_recursion.tex#L1754) | `Tiles.PartialBoundary` |  |

## Section 6

| Statement | Line | Lean | Note |
| --- | --- | --- | --- |
| Proposition 6.1 `prop:base_cases` | [1920](paper/farey_recursion.tex#L1920) | `Construction.PropBaseCases.prop_base_cases_*`; `Construction.PropBaseCasesE`; `Construction.PropBaseCasesFG`; `Construction.PropBaseCasesOdo` | The base tile odometers respect their strings by `Tiles.BaseRespectsAnchoredFamilies.respectsAnchored_of_base`. Part (e) is `Construction.PropBaseCasesE.prop_base_cases_e`. |
| Proposition 6.2 `prop:recurrence` | [2032](paper/farey_recursion.tex#L2032) | `Plane.Recurrence.recurrent_iff_allowed` | The paper cites this result. Lean proves it. |
| Lemma 6.1 `lemma:checkerboard_recurrence` | [2042](paper/farey_recursion.tex#L2042) | `Endpoint.zeroEndpoint`, `zeroEndpoint_recurrent` |  |
| Lemma 6.2 `lemma:basecase_3k_even_std` | [2101](paper/farey_recursion.tex#L2101) | `Construction.BaseCaseRecurrence.paperStairTile`, `paperStairValue`, `staircase_recurrent` |  |
| Lemma 6.3 `lemma:basecase_2k_odd_std` | [2200](paper/farey_recursion.tex#L2200) | `Construction.NearOneBaseCases.paperNearStairTile`, `paperNearStairValue`, `near_staircase_base` |  |
| Lemma 6.4 `lemma:basecase_3k_even_alt` | [2241](paper/farey_recursion.tex#L2241) | `Construction.BaseCaseRecurrence.paperStairAltTile`, `alt_staircase_recurrent`; `Tiles.AltStairPseudo` | The pseudo-square clause is `Tiles.AltStairRespects.altStair_respectsPartialHAt`. |
| Lemma 6.5 `lemma:basecase_2k_odd_alt` | [2281](paper/farey_recursion.tex#L2281) | `Construction.NearOneBaseCases.paperNearStairAltTile`, `paperNearStairAltValue` | The pseudo-square clause is `Tiles.NearStairVerticalRespects.pq_respectsPartialV`. |
| Lemma 6.6 `lemma:staircase_laplacian` | [2334](paper/farey_recursion.tex#L2334) | `Construction.BaseCaseLaplacian.staircase_laplacian`, `alt_staircase_laplacian`; `Construction.StaircaseRotationTile.staircase_laplacian_rotation`, `staircase_alt_laplacian_rotation` | The rotation identities hold on all of ℤ² for the translation by e₂. |
| Lemma 6.7 `lemma:basecase_3k_odd_std` | [2396](paper/farey_recursion.tex#L2396) | `Construction.BaseCaseRecurrence.paperLadderTile`, `paperLadderValue`, `doubled_staircase_recurrent` |  |
| Lemma 6.8 `lemma:basecase_2k_even_std` | [2423](paper/farey_recursion.tex#L2423) | `Construction.NearOneBaseCases.paperNearLadderTile`, `paperNearLadderValue` |  |
| Lemma 6.9 `lemma:basecase_3k_odd_alt` | [2450](paper/farey_recursion.tex#L2450) | `Construction.BaseCaseRecurrence.paperLadderAltValue` | The pseudo-square clause is `Tiles.LadderVerticalRespects.lv_respectsPartialV`. |
| Lemma 6.10 `lemma:basecase_2k_even_alt` | [2499](paper/farey_recursion.tex#L2499) | `Construction.NearOneBaseCases.paperNearLadderAltTile`, `paperNearLadderAltValue` | The pseudo-square clause is `Tiles.NearLadderAltRespects.nla_respectsPartialH`. |
| Lemma 6.11 `lemma:doubled_staircase_laplacian` | [2549](paper/farey_recursion.tex#L2549) | `Construction.BaseCaseLaplacian.doubled_staircase_laplacian`, `doubled_alt_staircase_laplacian`; `Construction.LadderRotationTile.doubled_staircase_laplacian_rotation`; `Construction.LadderRotationAlt.doubled_alt_laplacian_rotation` | The rotation identities hold on all of ℤ², the alternate one with the affine term z₁ + 1. |
| Lemma 6.12 `lemma:rot_recurrence_invariance` | [2596](paper/farey_recursion.tex#L2596) | `Plane.RecurrenceRotation.Recurrent.quarterTurn` |  |
| Lemma 6.13 `lemma:staircase_recurrent` | [2611](paper/farey_recursion.tex#L2611) | `Construction.BaseCaseRecurrence.staircase_recurrent` |  |
| Lemma 6.14 `lemma:alt-staircase-recurrent` | [2677](paper/farey_recursion.tex#L2677) | `Construction.BaseCaseRecurrence.alt_staircase_recurrent` |  |
| Lemma 6.15 `lemma:doubled-staircase-recurrent` | [2755](paper/farey_recursion.tex#L2755) | `Construction.BaseCaseRecurrence.doubled_staircase_recurrent` |  |
| Lemma 6.16 `lemma:doubled-alt-staircase-recurrent` | [2820](paper/farey_recursion.tex#L2820) | `Construction.BaseCaseRecurrence.doubled_alt_staircase_recurrent` |  |

## Section 7

| Statement | Line | Lean | Note |
| --- | --- | --- | --- |
| Definition 3 `def:standard_tiles` | [2890](paper/farey_recursion.tex#L2890) | `Tiles.StandardTiles.oddTile`, `evenTile`, `oddChildB`, `evenChildB`; `Tiles.StandardBaseBridge` |  |
| Lemma 7.1 `lemma:standard_boundary_word_recursion` | [2972](paper/farey_recursion.tex#L2972) | `Tiles.StandardTiles.rot_standard_tiles`; `Tiles.StandardBoundary`; `Tiles.StandardAll.boundaryTilingOdd_all`, `boundaryTilingEven_all` |  |
| Lemma 7.2 `lemma:standard_tile_properties` | [3254](paper/farey_recursion.tex#L3254) | `Tiles.StandardPacking`; `Tiles.StringCorners`; `Tiles.InterfaceStacked`; `Tiles.StackedFormD` | Parts (a) to (c) are proved, the vertical part of (c) as `Tiles.VerticalH2.standard_vertical_surrounding_odd`, `standard_vertical_surrounding_even`. For (d), copies of different parents share no cell (`Tiles.H3Pairs.cellsDisjointOdd`, `cellsDisjointEven`), and a point of a mixed overlap lies on both strands of a stacked string when the prefix is not a base word (`Tiles.StackedFormD.stackedMixedOdd_nonbase`, `stackedMixedEven_nonbase`), at the word 1 (`Tiles.StackedFormDBase`) and at the words 3^(k+1)1 and 3^(k+1)2 (`Tiles.ThreeOneEvenDispatch`, `Tiles.ThreeOneOddDispatch`, `Tiles.ThreeTwoOddDispatch`, `Tiles.ThreeTwoEven`). |
| Definition 4 `def:partial_tile` | [3407](paper/farey_recursion.tex#L3407) | `Tiles.SurgicalPartial.IsPartialTile` |  |
| Definition 5 `def:standard_odometer_doubling` | [3467](paper/farey_recursion.tex#L3467) | `Tiles.SurgicalPartial.doubledTile`; `Tiles.SurgicalDict` |  |
| Definition 6 `def:weak_standard_odometers` | [3489](paper/farey_recursion.tex#L3489) | `Tiles.SurgicalOdometerStep`; `Tiles.SurgicalWeakOdometers`; `Tiles.JointFamily.WeakPart` |  |
| Lemma 7.3 `lemma:weak_standard_odometer_properties` | [3511](paper/farey_recursion.tex#L3511) | `Tiles.WeakStandardWitness.joint_family_paper_with_weak_standard`; `Tiles.SurgicalCorners`; `Tiles.SurgicalCornerThird.corner_3_family`, `corner_3_family_even`; `Tiles.WeakCorrectedCornersOdd.corner_affine_paper`, `Tiles.WeakCorrectedCornersEven.corner_affine_paper` | For the tile odometers of `Tiles.JointFamilyPaper.joint_family_paper`. |
| Definition 7 `def:alternate_tiles` | [3622](paper/farey_recursion.tex#L3622) | `Tiles.SurgicalAltTiles` (`altOddPieces`, `altEvenPieces`) with `Tiles.PaperAltBase.paperAltBaseTiles` |  |
| Lemma 7.4 `lemma:alternate_tile_properties` | [3757](paper/farey_recursion.tex#L3757) | `Tiles.AltRotStep`; `Tiles.AltItem2All`; `Tiles.AltItem3`; `Tiles.AltItem4Text`; `Tiles.AltItem5` | Part (1) is `altItem1Rotation` and `altItem1Symmetric`, (2) is `Tiles.AltItem2All.altItem2`, (3) is `alt_item3_even` and `alt_item3_odd`, and (4) is `alt_item4_odd` and `alt_item4_even` at every word that is not a base case. Part (5) is `Tiles.AltItem5.item5_odd`, `item5_even`, with the stacked strings of `Tiles.StackedFormD.item5_odd_nonbase`, `item5_even_nonbase` when the prefix is not a base word. |
| Definition 8 `def:alternate_doubled_tile` | [3948](paper/farey_recursion.tex#L3948) | `Tiles.AltDoubledTile.altDoubledTile` |  |
| Definition 9 `def:weak_alternate_odometers` | [3964](paper/farey_recursion.tex#L3964) | `Tiles.SurgicalAltOdometers.IsWeakAltFamily`; `Tiles.WeakAltFamilyComposition.WeakAlternatePart`; `Tiles.SurgicalAltTiles` |  |
| Lemma 7.5 `lemma:weak_alternate_odometer_properties` | [3983](paper/farey_recursion.tex#L3983) | `Tiles.WeakAltFamilyComposition.joint_family_paper_with_weak_properties`; `Tiles.WeakRationalCoverage.rational_coverage_of_paper_family` | For the tile odometers of `Tiles.JointFamilyPaper.joint_family_paper`. |

## Section 8

| Statement | Line | Lean | Note |
| --- | --- | --- | --- |
| Definition 10 `def:odd_l_correction` | [4048](paper/farey_recursion.tex#L4048) | `Tiles.LCorrections.oddTexK`, `oddBridgeShift`, `oddLCorrection` |  |
| Definition 11 `def:even_l_correction` | [4104](paper/farey_recursion.tex#L4104) | `Tiles.LCorrections.evenTexK`, `evenLCorrection` |  |
| Lemma 8.1 `lemma:l_correc_properties` | [4160](paper/farey_recursion.tex#L4160) | `Tiles.LCorrecProps`; `Tiles.LCorrecRecursion`; `Tiles.LCorrecCellSides.lCorrecSides_of_family`; `Tiles.LCorrecCellProperties` | The cells of the L-corrections are `Tiles.EvenLCorrectionCells.even_l_cells_eq_even_cell` and `Tiles.OddLCorrectionCells.odd_l_cells_eq_vector_form`. Part (1) is `lCorrecRotation_of_jointFamily` and part (2) is `lCorrecSides_of_family`. |
| Definition 12 `def:tile_odometer` | [4283](paper/farey_recursion.tex#L4283) | `Tiles.JointFamily` (`TilePart`, `LPart`, `IsJointFamily`) |  |
| Lemma 8.2 `lemma:corrected_standard_domain` | [4307](paper/farey_recursion.tex#L4307) | `Tiles.CorrectedDomains.correctedCells` | The statement `Tiles.LCorrecProps.CorrectedCells` covers the standard tiles and, as in Lemma 9.9, the alternate tiles. |
| Lemma 8.3 `lemma:l_correct_existence` | [4437](paper/farey_recursion.tex#L4437) | `Tiles.JointFamily.LPart`; `Tiles.LStepAssembly.lStep_of_inputs`; `Tiles.LPiecesAgreeAssembly.lPiecesAgree_of`; `Tiles.LStepBasePrefix.evenBasePrefix_paper` |  |
| Lemma 8.4 `lemma:tile-odometer-existence` | [4468](paper/farey_recursion.tex#L4468) | `Tiles.JointFamilyPaper.joint_family_paper`, `tile_odometers_paper`, with `Tiles.LOppAltZeroPaper.corrected_compat_input_paper` | Sections 7 and 8 are one induction on the recursion word. `corrected_compat_input_paper` proves the compatibility of the subodometers with the L-corrections, the hypothesis of `joint_family_paper`. |

## Section 9

| Statement | Line | Lean | Note |
| --- | --- | --- | --- |
| Lemma 9.1 `lemma:slope_function` | [4896](paper/farey_recursion.tex#L4896) | `Section9.SlopeGrid.Grid.exists_isGridFun`, `isGridFun_unique`, `isGridFun_le` ([SlopeGrid/Grid.lean](FLatticePaper/Section9/SlopeGrid/Grid.lean)) |  |
| Lemma 9.2 `lemma:inverse_binary` | [4938](paper/farey_recursion.tex#L4938) | `Section9.SlopeGrid.Inverse.extremaExist_of_mixed`, `binaryHeight_invField` ([SlopeGrid/Inverse.lean](FLatticePaper/Section9/SlopeGrid/Inverse.lean), [SlopeGrid/Thresholds.lean](FLatticePaper/Section9/SlopeGrid/Thresholds.lean)) |  |
| Proposition 9.1 `prop:no_forbidden` | [4984](paper/farey_recursion.tex#L4984) | `Section9.SlopeGrid.Compare.noForbidden_invField` ([SlopeGrid/Compare.lean](FLatticePaper/Section9/SlopeGrid/Compare.lean), [SlopeGrid/Lowered.lean](FLatticePaper/Section9/SlopeGrid/Lowered.lean)); `Section9.Criterion.recurrent_of_noForbidden` ([Criterion.lean](FLatticePaper/Section9/Criterion.lean)) |  |
| Lemma 9.3 `lemma:coordinates` | [5084](paper/farey_recursion.tex#L5084) | [SlopeGrid/Moves.lean](FLatticePaper/Section9/SlopeGrid/Moves.lean), [SlopeGrid/Equivariance.lean](FLatticePaper/Section9/SlopeGrid/Equivariance.lean), [SlopeGrid/Periods.lean](FLatticePaper/Section9/SlopeGrid/Periods.lean), [SlopeGrid/ChartChange.lean](FLatticePaper/Section9/SlopeGrid/ChartChange.lean), [SlopeGrid/ChartNormalize.lean](FLatticePaper/Section9/SlopeGrid/ChartNormalize.lean) | Lean calls the coordinate systems r = 1 and r = 2 charts one and two, and the coordinates of a tile its chart. |
| Lemma 9.4 `lemma:rectangles` | [5194](paper/farey_recursion.tex#L5194) | `Section9.SlopeGrid.ChartRectangle.rectangleInduction`, `physicalC` ([SlopeGrid/ChartRectangle.lean](FLatticePaper/Section9/SlopeGrid/ChartRectangle.lean)), with the files `SlopeGrid/Chart*.lean` and [SlopeGrid/PhysicalMixed.lean](FLatticePaper/Section9/SlopeGrid/PhysicalMixed.lean) |  |
| Lemma 9.5 `lemma:determination_offsets` | [5265](paper/farey_recursion.tex#L5265) | `Section9.IdentTransport.transportStatement` ([IdentTransport.lean](FLatticePaper/Section9/IdentTransport.lean)); the definition before it is in [IdentDefs.lean](FLatticePaper/Section9/IdentDefs.lean) |  |
| Lemma 9.6 `lemma:unit_square` | [5272](paper/farey_recursion.tex#L5272) | `Section9.SlopeGrid.Square.square_W`, `square_F`, `square_origin` ([SlopeGrid/Square.lean](FLatticePaper/Section9/SlopeGrid/Square.lean)) |  |
| Lemma 9.7 `lemma:base_values` | [5305](paper/farey_recursion.tex#L5305) | `Section9.IdentBaseAlt.baseReadingsStatement` ([IdentBaseStd.lean](FLatticePaper/Section9/IdentBaseStd.lean), [IdentBaseAlt.lean](FLatticePaper/Section9/IdentBaseAlt.lean), [IdentBaseAltCore.lean](FLatticePaper/Section9/IdentBaseAltCore.lean)) |  |
| Lemma 9.8 `lemma:subtile_offsets` | [5351](paper/farey_recursion.tex#L5351) | `Section9.IdentPlaceIn.placementStatement_of_parts` ([IdentPlaceIn.lean](FLatticePaper/Section9/IdentPlaceIn.lean), `IdentPlace*.lean`); `Section9.IdentMeetAll.meetStatement` ([IdentMeetAll.lean](FLatticePaper/Section9/IdentMeetAll.lean), `IdentMeet*.lean`); [IdentLeaves.lean](FLatticePaper/Section9/IdentLeaves.lean) | Lean calls the subtiles of a decomposition its leaves. |
| Lemma 9.9 `lemma:elongated_domain` | [5399](paper/farey_recursion.tex#L5399) | `Tiles.CorrectedDomains.correctedCells`; `Section9.IdentCover.coverStatement_of_leafOmitCover` ([IdentCover.lean](FLatticePaper/Section9/IdentCover.lean), `IdentCoverOmit*.lean`) |  |
| Proposition 9.2 `prop:identification` | [5484](paper/farey_recursion.tex#L5484) | `Section9.OdometersFinal.identificationStatement` ([OdometersFinal.lean](FLatticePaper/Section9/OdometersFinal.lean)), from `Section9.IdentInduction.identificationStatement_of` ([IdentInduction.lean](FLatticePaper/Section9/IdentInduction.lean)), [IdentLeafRead.lean](FLatticePaper/Section9/IdentLeafRead.lean) and [IdentLettersHead.lean](FLatticePaper/Section9/IdentLettersHead.lean) | Lean calls the values of the function U of a tile its readings. |
| Theorem 9.10 `theorem:global_extension` | [5506](paper/farey_recursion.tex#L5506) | `Section9.OdometersFinal.wordTarget_all` ([OdometersFinal.lean](FLatticePaper/Section9/OdometersFinal.lean)); [WordTargetAll.lean](FLatticePaper/Section9/WordTargetAll.lean), [Swap.lean](FLatticePaper/Section9/Swap.lean), [TargetBase.lean](FLatticePaper/Section9/TargetBase.lean), [Rotation.lean](FLatticePaper/Section9/Rotation.lean), [PlaneFields.lean](FLatticePaper/Section9/PlaneFields.lean) |  |
| Lemma 9.11 `lemma:distinct` | [5518](paper/farey_recursion.tex#L5518) | `Section9.Distinct.evenPairDistinct`, `oddPairDistinct` ([Distinct.lean](FLatticePaper/Section9/Distinct.lean)); [HalfTurnIncrements.lean](FLatticePaper/Section9/HalfTurnIncrements.lean) |  |
| Proof of Theorem 1.3 | [5553](paper/farey_recursion.tex#L5553) | `Section9.OdometersFinal.odometersTheorem` ([OdometersFinal.lean](FLatticePaper/Section9/OdometersFinal.lean)), from `Section9.Distinct.odometersTheorem_of_wordTargets_family` ([Distinct.lean](FLatticePaper/Section9/Distinct.lean)) | |
