import FLatticePaper.Section9.SlopeGrid.ChartAgreementRead

/-! # Agreement of the pieces of the rectangle rule: the pairs with the bottom row

Each pair of merged pieces agrees modulo the periods, separately in `P` and `H` and for
`q = 0` and `q > 0`: both pieces are read on their sides, or through the overlap rectangle and
the opposite relation of the strip, and the readings are compared. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

noncomputable section

namespace RectData

variable {D : RectData}

/-- The bottom row and the bottom row agree in `P` when `q = 0`. -/
theorem agr_cls_BB_0z (hV : D.Valid) (_hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.agrB D.agrB := by
  agr_pre

/-- The bottom row and the bottom row agree in `P` when `q > 0`. -/
theorem agr_cls_BB_0p (hV : D.Valid) (_hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.agrB D.agrB := by
  agr_pre

/-- The bottom row and the bottom row agree in `H` when `q = 0`. -/
theorem agr_cls_BB_1z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.agrB D.agrB := by
  agr_pre
  agr_run_z

/-- The bottom row and the bottom row agree in `H` when `q > 0`. -/
theorem agr_cls_BB_1p (hV : D.Valid) (_hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.agrB D.agrB := by
  agr_pre

/-- The bottom row and `S_*` agree in `P` when `q = 0`. -/
theorem agr_cls_BS_0z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.agrB D.pieceS := by
  agr_pre
  agr_run_z

set_option linter.unusedVariables false in
/-- The bottom row and `S_*` agree in `P` when `q > 0`. -/
theorem agr_cls_BS_0p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.agrB D.pieceS := by
  agr_pre
  agr_run_p

/-- The bottom row and `S_*` agree in `H` when `q = 0`. -/
theorem agr_cls_BS_1z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.agrB D.pieceS := by
  agr_pre
  agr_run_z

set_option linter.unusedVariables false in
/-- The bottom row and `S_*` agree in `H` when `q > 0`. -/
theorem agr_cls_BS_1p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.agrB D.pieceS := by
  agr_pre
  agr_run_p

/-- The bottom row and the opposite of the bottom row agree in `P` when `q = 0`. -/
theorem agr_cls_BoB_0z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.agrB (D.oppPiece D.agrB) := by
  agr_pre
  agr_run_z

set_option linter.unusedVariables false in
/-- The bottom row and the opposite of the bottom row agree in `P`
  when `q > 0`, for negative horizontal shifts. -/
theorem agr_cls_BoB_0pn (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : 0 < D.q) :
    D.agrAgreeIf D.agrB (D.oppPiece D.agrB) (fun k => k ≤ -1) := by
  agr_preC
  all_goals (clear frj frj' fr fz0)
  agr_run_p

/-- The bottom row and the opposite of the bottom row agree in `P`
  when `q > 0`, for zero horizontal shifts. -/
theorem agr_cls_BoB_0po (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : 0 < D.q) :
    D.agrAgreeIf D.agrB (D.oppPiece D.agrB) (fun k => k = 0) := by
  agr_preC
  all_goals (clear frj frj' fr fz0)
  agr_run_p

/-- The bottom row and the opposite of the bottom row agree in `P`
  when `q > 0`, for positive horizontal shifts. -/
theorem agr_cls_BoB_0pp (hV : D.Valid) (_hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (he : D.eps = 0)
    (hqq : 0 < D.q) :
    D.agrAgreeIf D.agrB (D.oppPiece D.agrB) (fun k => 1 ≤ k) := by
  agr_preC

/-- The bottom row and the opposite of the bottom row agree in `P`
  when `q > 0`. -/
theorem agr_cls_BoB_0p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.agrB (D.oppPiece D.agrB) :=
  agr_of_if (agr_cls_BoB_0pn hV hA hR hO hS he hqq) (agr_cls_BoB_0po hV hA hR hO hS he hqq)
    (agr_cls_BoB_0pp hV hA hR hO hS he hqq)

/-- The bottom row and the opposite of the bottom row agree in `H` when `q = 0`. -/
theorem agr_cls_BoB_1z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.agrB (D.oppPiece D.agrB) := by
  agr_pre
  agr_run_z

set_option linter.unusedVariables false in
/-- The bottom row and the opposite of the bottom row agree in `H` when `q > 0`. -/
theorem agr_cls_BoB_1p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.agrB (D.oppPiece D.agrB) := by
  agr_pre
  agr_run_p

/-- The bottom row and the opposite of `S_*` agree in `P`
  when `q = 0`, for negative horizontal shifts. -/
theorem agr_cls_BoS_0zn (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (he : D.eps = 0)
    (hqq : D.q = 0) :
    D.agrAgreeIf D.agrB (D.oppPiece D.pieceS) (fun k => k ≤ -1) := by
  agr_preC
  agr_run_z

/-- The bottom row and the opposite of `S_*` agree in `P`
  when `q = 0`, for zero horizontal shifts. -/
theorem agr_cls_BoS_0zo (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (he : D.eps = 0)
    (hqq : D.q = 0) :
    D.agrAgreeIf D.agrB (D.oppPiece D.pieceS) (fun k => k = 0) := by
  agr_preC
  agr_run_z

/-- The bottom row and the opposite of `S_*` agree in `P`
  when `q = 0`, for positive horizontal shifts. -/
theorem agr_cls_BoS_0zp (hV : D.Valid) (_hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (he : D.eps = 0)
    (hqq : D.q = 0) :
    D.agrAgreeIf D.agrB (D.oppPiece D.pieceS) (fun k => 1 ≤ k) := by
  agr_preC

/-- The bottom row and the opposite of `S_*` agree in `P`
  when `q = 0`. -/
theorem agr_cls_BoS_0z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.agrB (D.oppPiece D.pieceS) :=
  agr_of_if (agr_cls_BoS_0zn hV hA hR hO hS he hqq) (agr_cls_BoS_0zo hV hA hR hO hS he hqq)
    (agr_cls_BoS_0zp hV hA hR hO hS he hqq)

set_option linter.unusedVariables false in
/-- The bottom row and the opposite of `S_*` agree in `P` when `q > 0`. -/
theorem agr_cls_BoS_0p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.agrB (D.oppPiece D.pieceS) := by
  agr_pre
  agr_run_p

/-- The bottom row and the opposite of `S_*` agree in `H` when `q = 0`. -/
theorem agr_cls_BoS_1z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.agrB (D.oppPiece D.pieceS) := by
  agr_pre
  agr_run_z

set_option linter.unusedVariables false in
/-- The bottom row and the opposite of `S_*` agree in `H` when `q > 0`. -/
theorem agr_cls_BoS_1p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.agrB (D.oppPiece D.pieceS) := by
  agr_pre
  agr_run_p

/-- The bottom row and the first part of the strip agree in `P` when `q = 0`. -/
theorem agr_cls_BJ1_0z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.agrB D.agrJ1 := by
  agr_pre
  agr_run_z

set_option linter.unusedVariables false in
/-- The bottom row and the first part of the strip agree in `P` when `q > 0`. -/
theorem agr_cls_BJ1_0p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.agrB D.agrJ1 := by
  agr_pre
  agr_run_p

/-- The bottom row and the first part of the strip agree in `H` when `q = 0`. -/
theorem agr_cls_BJ1_1z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.agrB D.agrJ1 := by
  agr_pre
  agr_run_z

set_option linter.unusedVariables false in
/-- The bottom row and the first part of the strip agree in `H` when `q > 0`. -/
theorem agr_cls_BJ1_1p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.agrB D.agrJ1 := by
  agr_pre
  agr_run_p

/-- The bottom row and the second part of the strip agree in `P` when `q = 0`. -/
theorem agr_cls_BJ2_0z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.agrB D.agrJ2 := by
  agr_pre
  agr_run_z

set_option linter.unusedVariables false in
/-- The bottom row and the second part of the strip agree in `P` when `q > 0`. -/
theorem agr_cls_BJ2_0p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.agrB D.agrJ2 := by
  agr_pre
  agr_run_p

/-- The bottom row and the second part of the strip agree in `H`
  when `q = 0`, for negative horizontal shifts. -/
theorem agr_cls_BJ2_1zn (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (he : D.eps = 1)
    (hqq : D.q = 0) :
    D.agrAgreeIf D.agrB D.agrJ2 (fun k => k ≤ -1) := by
  agr_preC
  agr_run_z

/-- The bottom row and the second part of the strip agree in `H`
  when `q = 0`, for zero horizontal shifts. -/
theorem agr_cls_BJ2_1zo (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (he : D.eps = 1)
    (hqq : D.q = 0) :
    D.agrAgreeIf D.agrB D.agrJ2 (fun k => k = 0) := by
  agr_preC
  agr_run_z

/-- The bottom row and the second part of the strip agree in `H`
  when `q = 0`, for positive horizontal shifts. -/
theorem agr_cls_BJ2_1zp (hV : D.Valid) (_hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (he : D.eps = 1)
    (hqq : D.q = 0) :
    D.agrAgreeIf D.agrB D.agrJ2 (fun k => 1 ≤ k) := by
  agr_preC

/-- The bottom row and the second part of the strip agree in `H`
  when `q = 0`. -/
theorem agr_cls_BJ2_1z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.agrB D.agrJ2 :=
  agr_of_if (agr_cls_BJ2_1zn hV hA hR hO hS he hqq) (agr_cls_BJ2_1zo hV hA hR hO hS he hqq)
    (agr_cls_BJ2_1zp hV hA hR hO hS he hqq)

set_option linter.unusedVariables false in
/-- The bottom row and the second part of the strip agree in `H` when `q > 0`. -/
theorem agr_cls_BJ2_1p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.agrB D.agrJ2 := by
  agr_pre
  agr_run_p

/-- The bottom row and the overlap part of the strip agree in `P` when `q = 0`. -/
theorem agr_cls_BJO_0z (hV : D.Valid) (_hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.agrB D.agrJO := by
  agr_pre

set_option linter.unusedVariables false in
/-- The bottom row and the overlap part of the strip agree in `P` when `q > 0`. -/
theorem agr_cls_BJO_0p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.agrB D.agrJO := by
  agr_pre
  agr_run_p

/-- The bottom row and the overlap part of the strip agree in `H` when `q = 0`. -/
theorem agr_cls_BJO_1z (hV : D.Valid) (_hA : D.ProfilesAdmissible)
    (_hR : D.StripRows) (_hO : D.OverlapAffine) (_hS : D.StarOpp) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.agrB D.agrJO := by
  agr_pre

set_option linter.unusedVariables false in
/-- The bottom row and the overlap part of the strip agree in `H` when `q > 0`. -/
theorem agr_cls_BJO_1p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.agrB D.agrJO := by
  agr_pre
  agr_run_p

end RectData

end

end FLatticePaper.Section9.SlopeGrid
