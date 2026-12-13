import FLatticePaper.Section9.SlopeGrid.ChartAgreementRead

/-! # Agreement of the pieces of the rectangle rule: the pairs with S_* and the strip

Each pair of merged pieces agrees modulo the periods, separately in `P` and `H` and for
`q = 0` and `q > 0`: both pieces are read on their sides, or through the overlap rectangle and
the opposite relation of the strip, and the readings are compared. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

noncomputable section

namespace RectData

variable {D : RectData}

/-- `S_*` and `S_*` agree in `P` when `q = 0`. -/
theorem agr_cls_SS_0z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.pieceS D.pieceS := by
  agr_pre
  agr_run_z

/-- `S_*` and `S_*` agree in `P` when `q > 0`. -/
theorem agr_cls_SS_0p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.pieceS D.pieceS := by
  agr_pre
  agr_run_p

/-- `S_*` and `S_*` agree in `H` when `q = 0`. -/
theorem agr_cls_SS_1z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.pieceS D.pieceS := by
  agr_pre
  agr_run_z

/-- `S_*` and `S_*` agree in `H` when `q > 0`. -/
theorem agr_cls_SS_1p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.pieceS D.pieceS := by
  agr_pre
  agr_run_p

/-- `S_*` and the opposite of `S_*` agree in `P`
  when `q = 0`, for negative horizontal shifts. -/
theorem agr_cls_SoS_0zn (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : D.q = 0) :
    D.agrAgreeIf D.pieceS (D.oppPiece D.pieceS) (fun k => k ≤ -1) := by
  agr_preC
  all_goals (clear frj frj' fr fz0)
  agr_run_z

/-- `S_*` and the opposite of `S_*` agree in `P`
  when `q = 0`, for zero horizontal shifts. -/
theorem agr_cls_SoS_0zo (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : D.q = 0) :
    D.agrAgreeIf D.pieceS (D.oppPiece D.pieceS) (fun k => k = 0) := by
  agr_preC
  all_goals (clear frj frj' fr fz0)
  agr_run_z

/-- `S_*` and the opposite of `S_*` agree in `P`
  when `q = 0`, for positive horizontal shifts. -/
theorem agr_cls_SoS_0zp (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : D.q = 0) :
    D.agrAgreeIf D.pieceS (D.oppPiece D.pieceS) (fun k => 1 ≤ k) := by
  agr_preC
  all_goals (clear frj frj' fr fz0)
  agr_run_z

/-- `S_*` and the opposite of `S_*` agree in `P`
  when `q = 0`. -/
theorem agr_cls_SoS_0z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.pieceS (D.oppPiece D.pieceS) :=
  agr_of_if (agr_cls_SoS_0zn hV hA hR hO hS he hqq) (agr_cls_SoS_0zo hV hA hR hO hS he hqq)
    (agr_cls_SoS_0zp hV hA hR hO hS he hqq)

/-- `S_*` and the opposite of `S_*` agree in `P` when `q > 0`. -/
theorem agr_cls_SoS_0p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.pieceS (D.oppPiece D.pieceS) := by
  agr_pre
  agr_run_p

/-- `S_*` and the opposite of `S_*` agree in `H` when `q = 0`. -/
theorem agr_cls_SoS_1z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.pieceS (D.oppPiece D.pieceS) := by
  agr_pre
  agr_run_z

/-- `S_*` and the opposite of `S_*` agree in `H` when `q > 0`. -/
theorem agr_cls_SoS_1p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.pieceS (D.oppPiece D.pieceS) := by
  agr_pre
  agr_run_p

/-- `S_*` and the first part of the strip agree in `P` when `q = 0`. -/
theorem agr_cls_SJ1_0z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.pieceS D.agrJ1 := by
  agr_pre
  agr_run_z

/-- `S_*` and the first part of the strip agree in `P` when `q > 0`. -/
theorem agr_cls_SJ1_0p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.pieceS D.agrJ1 := by
  agr_pre
  agr_run_p

/-- `S_*` and the first part of the strip agree in `H` when `q = 0`. -/
theorem agr_cls_SJ1_1z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.pieceS D.agrJ1 := by
  agr_pre
  agr_run_z

/-- `S_*` and the first part of the strip agree in `H` when `q > 0`. -/
theorem agr_cls_SJ1_1p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.pieceS D.agrJ1 := by
  agr_pre
  agr_run_p

/-- `S_*` and the second part of the strip agree in `P` when `q = 0`. -/
theorem agr_cls_SJ2_0z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.pieceS D.agrJ2 := by
  agr_pre
  agr_run_z

/-- `S_*` and the second part of the strip agree in `P` when `q > 0`. -/
theorem agr_cls_SJ2_0p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.pieceS D.agrJ2 := by
  agr_pre
  agr_run_p

/-- `S_*` and the second part of the strip agree in `H` when `q = 0`. -/
theorem agr_cls_SJ2_1z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.pieceS D.agrJ2 := by
  agr_pre
  agr_run_z

/-- `S_*` and the second part of the strip agree in `H` when `q > 0`. -/
theorem agr_cls_SJ2_1p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.pieceS D.agrJ2 := by
  agr_pre
  agr_run_p

/-- `S_*` and the overlap part of the strip agree in `P` when `q = 0`. -/
theorem agr_cls_SJO_0z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.pieceS D.agrJO := by
  agr_pre
  agr_run_z

/-- `S_*` and the overlap part of the strip agree in `P` when `q > 0`. -/
theorem agr_cls_SJO_0p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.pieceS D.agrJO := by
  agr_pre
  agr_run_p

/-- `S_*` and the overlap part of the strip agree in `H` when `q = 0`. -/
theorem agr_cls_SJO_1z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.pieceS D.agrJO := by
  agr_pre
  agr_run_z

/-- `S_*` and the overlap part of the strip agree in `H` when `q > 0`. -/
theorem agr_cls_SJO_1p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.pieceS D.agrJO := by
  agr_pre
  agr_run_p

/-- The first part of the strip and the first part of the strip agree in `P` when `q = 0`. -/
theorem agr_cls_J1J1_0z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.agrJ1 D.agrJ1 := by
  agr_pre
  agr_run_z

/-- The first part of the strip and the first part of the strip agree in `P` when `q > 0`. -/
theorem agr_cls_J1J1_0p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.agrJ1 D.agrJ1 := by
  agr_pre
  agr_run_p

/-- The first part of the strip and the first part of the strip agree in `H` when `q = 0`. -/
theorem agr_cls_J1J1_1z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.agrJ1 D.agrJ1 := by
  agr_pre
  agr_run_z

/-- The first part of the strip and the first part of the strip agree in `H` when `q > 0`. -/
theorem agr_cls_J1J1_1p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.agrJ1 D.agrJ1 := by
  agr_pre
  agr_run_p

/-- The first part of the strip and the second part of the strip agree in `P` when `q = 0`. -/
theorem agr_cls_J1J2_0z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.agrJ1 D.agrJ2 := by
  agr_pre
  agr_run_z

/-- The first part of the strip and the second part of the strip agree in `P` when `q > 0`. -/
theorem agr_cls_J1J2_0p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.agrJ1 D.agrJ2 := by
  agr_pre
  agr_run_p

/-- The first part of the strip and the second part of the strip agree in `H` when `q = 0`. -/
theorem agr_cls_J1J2_1z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.agrJ1 D.agrJ2 := by
  agr_pre
  agr_run_z

/-- The first part of the strip and the second part of the strip agree in `H` when `q > 0`. -/
theorem agr_cls_J1J2_1p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.agrJ1 D.agrJ2 := by
  agr_pre
  agr_run_p

/-- The first part of the strip and the overlap part of the strip agree in `P` when `q = 0`. -/
theorem agr_cls_J1JO_0z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.agrJ1 D.agrJO := by
  agr_pre
  agr_run_z

/-- The first part of the strip and the overlap part of the strip agree in `P` when `q > 0`. -/
theorem agr_cls_J1JO_0p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.agrJ1 D.agrJO := by
  agr_pre
  agr_run_p

/-- The first part of the strip and the overlap part of the strip agree in `H` when `q = 0`. -/
theorem agr_cls_J1JO_1z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.agrJ1 D.agrJO := by
  agr_pre
  agr_run_z

/-- The first part of the strip and the overlap part of the strip agree in `H` when `q > 0`. -/
theorem agr_cls_J1JO_1p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.agrJ1 D.agrJO := by
  agr_pre
  agr_run_p

/-- The second part of the strip and the second part of the strip agree in `P` when `q = 0`. -/
theorem agr_cls_J2J2_0z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.agrJ2 D.agrJ2 := by
  agr_pre
  agr_run_z

/-- The second part of the strip and the second part of the strip agree in `P` when `q > 0`. -/
theorem agr_cls_J2J2_0p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.agrJ2 D.agrJ2 := by
  agr_pre
  agr_run_p

/-- The second part of the strip and the second part of the strip agree in `H` when `q = 0`. -/
theorem agr_cls_J2J2_1z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.agrJ2 D.agrJ2 := by
  agr_pre
  agr_run_z

/-- The second part of the strip and the second part of the strip agree in `H` when `q > 0`. -/
theorem agr_cls_J2J2_1p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.agrJ2 D.agrJ2 := by
  agr_pre
  agr_run_p

/-- The second part of the strip and the overlap part of the strip agree in `P` when `q = 0`. -/
theorem agr_cls_J2JO_0z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.agrJ2 D.agrJO := by
  agr_pre
  agr_run_z

/-- The second part of the strip and the overlap part of the strip agree in `P` when `q > 0`. -/
theorem agr_cls_J2JO_0p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.agrJ2 D.agrJO := by
  agr_pre
  agr_run_p

/-- The second part of the strip and the overlap part of the strip agree in `H` when `q = 0`. -/
theorem agr_cls_J2JO_1z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.agrJ2 D.agrJO := by
  agr_pre
  agr_run_z

/-- The second part of the strip and the overlap part of the strip agree in `H` when `q > 0`. -/
theorem agr_cls_J2JO_1p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.agrJ2 D.agrJO := by
  agr_pre
  agr_run_p

/-- The overlap part of the strip and the overlap part of the strip agree in `P` when `q = 0`. -/
theorem agr_cls_JOJO_0z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : D.q = 0) : D.agrAgree D.agrJO D.agrJO := by
  agr_pre
  agr_run_z

/-- The overlap part of the strip and the overlap part of the strip agree in `P` when `q > 0`. -/
theorem agr_cls_JOJO_0p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 0)
    (hqq : 0 < D.q) : D.agrAgree D.agrJO D.agrJO := by
  agr_pre
  agr_run_p

/-- The overlap part of the strip and the overlap part of the strip agree in `H` when `q = 0`. -/
theorem agr_cls_JOJO_1z (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : D.q = 0) : D.agrAgree D.agrJO D.agrJO := by
  agr_pre
  agr_run_z

/-- The overlap part of the strip and the overlap part of the strip agree in `H` when `q > 0`. -/
theorem agr_cls_JOJO_1p (hV : D.Valid) (hA : D.ProfilesAdmissible)
    (hR : D.StripRows) (hO : D.OverlapAffine) (hS : D.StarOpp) (he : D.eps = 1)
    (hqq : 0 < D.q) : D.agrAgree D.agrJO D.agrJO := by
  agr_pre
  agr_run_p

end RectData

end

end FLatticePaper.Section9.SlopeGrid
