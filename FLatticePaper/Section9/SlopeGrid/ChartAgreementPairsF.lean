import FLatticePaper.Section9.SlopeGrid.ChartAgreementRead

/-! # Agreement of the pieces of the rectangle rule: the pairs with F_*

Each pair of merged pieces agrees modulo the periods, separately in `P` and `H` and for
`q = 0` and `q > 0`: both pieces are read on their sides, or through the overlap rectangle and
the opposite relation of the strip, and the readings are compared. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

noncomputable section

namespace RectData

variable {D : RectData}

/-- `F_*` and `F_*` agree in `P` when `q = 0`. -/
theorem agr_cls_FF_0z (hV : D.Valid) (_hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (_hg : D.g ≠ 0) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.pieceF D.pieceF := by
  agr_pre

/-- `F_*` and `F_*` agree in `P` when `q > 0`. -/
theorem agr_cls_FF_0p (hV : D.Valid) (_hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (_hg : D.g ≠ 0) (he : D.eps = 0)
    (_hqq : 0 < D.q) : D.agrAgree D.pieceF D.pieceF := by
  agr_pre

/-- `F_*` and `F_*` agree in `H` when `q = 0`. -/
theorem agr_cls_FF_1z (hV : D.Valid) (_hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (_hg : D.g ≠ 0) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.pieceF D.pieceF := by
  agr_pre

/-- `F_*` and `F_*` agree in `H` when `q > 0`. -/
theorem agr_cls_FF_1p (hV : D.Valid) (_hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (_hg : D.g ≠ 0) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.pieceF D.pieceF := by
  agr_pre

/-- `F_*` and the bottom row agree in `P` when `q = 0`. -/
theorem agr_cls_FB_0z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.pieceF D.agrB := by
  agr_pre
  agr_run_zF

set_option linter.unusedVariables false in
/-- `F_*` and the bottom row agree in `P` when `q > 0`. -/
theorem agr_cls_FB_0p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.pieceF D.agrB := by
  agr_pre
  agr_run_pF

/-- `F_*` and the bottom row agree in `H` when `q = 0`. -/
theorem agr_cls_FB_1z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.pieceF D.agrB := by
  agr_pre
  agr_run_zF

set_option linter.unusedVariables false in
/-- `F_*` and the bottom row agree in `H` when `q > 0`. -/
theorem agr_cls_FB_1p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.pieceF D.agrB := by
  agr_pre
  agr_run_pF

/-- `F_*` and `S_*` agree in `P` when `q = 0`. -/
theorem agr_cls_FS_0z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.pieceF D.pieceS := by
  agr_pre
  agr_run_zF

/-- `F_*` and `S_*` agree in `P` when `q > 0`. -/
theorem agr_cls_FS_0p (hV : D.Valid) (_hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (_hg : D.g ≠ 0) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.pieceF D.pieceS := by
  agr_pre

/-- `F_*` and `S_*` agree in `H` when `q = 0`. -/
theorem agr_cls_FS_1z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.pieceF D.pieceS := by
  agr_pre
  agr_run_zF

set_option linter.unusedVariables false in
/-- `F_*` and `S_*` agree in `H` when `q > 0`. -/
theorem agr_cls_FS_1p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.pieceF D.pieceS := by
  agr_pre
  agr_run_pF

/-- `F_*` and the opposite of `F_*` agree in `P` when `q = 0`. -/
theorem agr_cls_FoF_0z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.pieceF (D.oppPiece D.pieceF) := by
  agr_pre
  agr_run_zF

/-- `F_*` and the opposite of `F_*` agree in `P` when `q > 0`. -/
theorem agr_cls_FoF_0p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.pieceF (D.oppPiece D.pieceF) := by
  agr_pre
  agr_run_pF

/-- `F_*` and the opposite of `F_*` agree in `H` when `q = 0`. -/
theorem agr_cls_FoF_1z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.pieceF (D.oppPiece D.pieceF) := by
  agr_pre
  agr_run_zF

set_option linter.unusedVariables false in
/-- `F_*` and the opposite of `F_*` agree in `H` when `q > 0`. -/
theorem agr_cls_FoF_1p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.pieceF (D.oppPiece D.pieceF) := by
  agr_pre
  agr_run_pF

/-- `F_*` and the opposite of the bottom row agree in `P` when `q = 0`. -/
theorem agr_cls_FoB_0z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.pieceF (D.oppPiece D.agrB) := by
  agr_pre
  agr_run_zF

set_option linter.unusedVariables false in
/-- `F_*` and the opposite of the bottom row agree in `P` when `q > 0`. -/
theorem agr_cls_FoB_0p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.pieceF (D.oppPiece D.agrB) := by
  agr_pre
  agr_run_pF

/-- `F_*` and the opposite of the bottom row agree in `H` when `q = 0`. -/
theorem agr_cls_FoB_1z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.pieceF (D.oppPiece D.agrB) := by
  agr_pre
  agr_run_zF

set_option linter.unusedVariables false in
/-- `F_*` and the opposite of the bottom row agree in `H` when `q > 0`. -/
theorem agr_cls_FoB_1p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.pieceF (D.oppPiece D.agrB) := by
  agr_pre
  agr_run_pF

/-- `F_*` and the opposite of `S_*` agree in `P` when `q = 0`. -/
theorem agr_cls_FoS_0z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.pieceF (D.oppPiece D.pieceS) := by
  agr_pre
  agr_run_zF

set_option linter.unusedVariables false in
/-- `F_*` and the opposite of `S_*` agree in `P` when `q > 0`. -/
theorem agr_cls_FoS_0p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.pieceF (D.oppPiece D.pieceS) := by
  agr_pre
  agr_run_pF

/-- `F_*` and the opposite of `S_*` agree in `H` when `q = 0`. -/
theorem agr_cls_FoS_1z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.pieceF (D.oppPiece D.pieceS) := by
  agr_pre
  agr_run_zF

set_option linter.unusedVariables false in
/-- `F_*` and the opposite of `S_*` agree in `H` when `q > 0`. -/
theorem agr_cls_FoS_1p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.pieceF (D.oppPiece D.pieceS) := by
  agr_pre
  agr_run_pF

/-- `F_*` and the first part of the strip agree in `P` when `q = 0`. -/
theorem agr_cls_FJ1_0z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.pieceF D.agrJ1 := by
  agr_pre
  agr_run_zF

set_option linter.unusedVariables false in
/-- `F_*` and the first part of the strip agree in `P` when `q > 0`. -/
theorem agr_cls_FJ1_0p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.pieceF D.agrJ1 := by
  agr_pre
  agr_run_pF

/-- `F_*` and the first part of the strip agree in `H` when `q = 0`. -/
theorem agr_cls_FJ1_1z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.pieceF D.agrJ1 := by
  agr_pre
  agr_run_zF

set_option linter.unusedVariables false in
/-- `F_*` and the first part of the strip agree in `H` when `q > 0`. -/
theorem agr_cls_FJ1_1p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.pieceF D.agrJ1 := by
  agr_pre
  agr_run_pF

/-- `F_*` and the second part of the strip agree in `P` when `q = 0`. -/
theorem agr_cls_FJ2_0z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.pieceF D.agrJ2 := by
  agr_pre
  agr_run_zF

set_option linter.unusedVariables false in
/-- `F_*` and the second part of the strip agree in `P` when `q > 0`. -/
theorem agr_cls_FJ2_0p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.pieceF D.agrJ2 := by
  agr_pre
  agr_run_pF

/-- `F_*` and the second part of the strip agree in `H` when `q = 0`. -/
theorem agr_cls_FJ2_1z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.pieceF D.agrJ2 := by
  agr_pre
  agr_run_zF

set_option linter.unusedVariables false in
/-- `F_*` and the second part of the strip agree in `H` when `q > 0`. -/
theorem agr_cls_FJ2_1p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.pieceF D.agrJ2 := by
  agr_pre
  agr_run_pF

/-- `F_*` and the overlap part of the strip agree in `P` when `q = 0`. -/
theorem agr_cls_FJO_0z (hV : D.Valid) (_hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (_hg : D.g ≠ 0) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.pieceF D.agrJO := by
  agr_pre

set_option linter.unusedVariables false in
/-- `F_*` and the overlap part of the strip agree in `P` when `q > 0`. -/
theorem agr_cls_FJO_0p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.pieceF D.agrJO := by
  agr_pre
  agr_run_pF

/-- `F_*` and the overlap part of the strip agree in `H` when `q = 0`. -/
theorem agr_cls_FJO_1z (hV : D.Valid) (_hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (_hg : D.g ≠ 0) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.pieceF D.agrJO := by
  agr_pre

set_option linter.unusedVariables false in
/-- `F_*` and the overlap part of the strip agree in `H` when `q > 0`. -/
theorem agr_cls_FJO_1p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (hg : D.g ≠ 0) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.pieceF D.agrJO := by
  agr_pre
  agr_run_pF

end RectData

end

end FLatticePaper.Section9.SlopeGrid
