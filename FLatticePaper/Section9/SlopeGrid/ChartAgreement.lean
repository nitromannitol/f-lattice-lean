import FLatticePaper.Section9.SlopeGrid.ChartAgreementPairsF
import FLatticePaper.Section9.SlopeGrid.ChartAgreementPairsB
import FLatticePaper.Section9.SlopeGrid.ChartAgreementPairsS

/-! # Agreement of the pieces of the rectangle rule (Section 9.5)

The pieces of the rectangle rule agree modulo the periods: the readings of any two pieces at
two points differing by periods differ by the increment of the child's profile. The pieces are
merged into `F_*`, the bottom row `P_0 … P_N`, `S_*`, their opposites and the strip; each pair
of merged pieces agrees, and every piece lies inside a merged piece. -/

namespace FLatticePaper.Section9.SlopeGrid

open FLatticePaper

noncomputable section

namespace RectData

variable {D : RectData}

theorem agr_four (hV : D.Valid) {P Q : Piece}
    (h0z : D.eps = 0 → D.q = 0 → D.agrAgree P Q) (h0p : D.eps = 0 → 0 < D.q → D.agrAgree P Q)
    (h1z : D.eps = 1 → D.q = 0 → D.agrAgree P Q) (h1p : D.eps = 1 → 0 < D.q → D.agrAgree P Q) :
    D.agrAgree P Q := by
  obtain ⟨-, -, fq, -⟩ := agr_facts hV
  rcases agr_mper hV with ⟨he, -, -⟩ | ⟨he, -, -⟩ <;>
    rcases (show D.q = 0 ∨ 0 < D.q by omega) with hq | hq
  exacts [h0z he hq, h0p he hq, h1z he hq, h1p he hq]

section Classes

variable (hV : D.Valid) (hA : D.ProfilesAdmissible) (hR : D.StripRows) (hO : D.OverlapAffine)
  (hS : D.StarOpp)
include hV hA hR hO hS

theorem agr_c_FF (hg : D.g ≠ 0) : D.agrAgree D.pieceF D.pieceF :=
  agr_four hV (agr_cls_FF_0z hV hA hR hO hS hg) (agr_cls_FF_0p hV hA hR hO hS hg)
    (agr_cls_FF_1z hV hA hR hO hS hg) (agr_cls_FF_1p hV hA hR hO hS hg)

theorem agr_c_FB (hg : D.g ≠ 0) : D.agrAgree D.pieceF D.agrB :=
  agr_four hV (agr_cls_FB_0z hV hA hR hO hS hg) (agr_cls_FB_0p hV hA hR hO hS hg)
    (agr_cls_FB_1z hV hA hR hO hS hg) (agr_cls_FB_1p hV hA hR hO hS hg)

theorem agr_c_FS (hg : D.g ≠ 0) : D.agrAgree D.pieceF D.pieceS :=
  agr_four hV (agr_cls_FS_0z hV hA hR hO hS hg) (agr_cls_FS_0p hV hA hR hO hS hg)
    (agr_cls_FS_1z hV hA hR hO hS hg) (agr_cls_FS_1p hV hA hR hO hS hg)

theorem agr_c_BB : D.agrAgree D.agrB D.agrB :=
  agr_four hV (agr_cls_BB_0z hV hA hR hO hS) (agr_cls_BB_0p hV hA hR hO hS)
    (agr_cls_BB_1z hV hA hR hO hS) (agr_cls_BB_1p hV hA hR hO hS)

theorem agr_c_BS : D.agrAgree D.agrB D.pieceS :=
  agr_four hV (agr_cls_BS_0z hV hA hR hO hS) (agr_cls_BS_0p hV hA hR hO hS)
    (agr_cls_BS_1z hV hA hR hO hS) (agr_cls_BS_1p hV hA hR hO hS)

theorem agr_c_SS : D.agrAgree D.pieceS D.pieceS :=
  agr_four hV (agr_cls_SS_0z hV hA hR hO hS) (agr_cls_SS_0p hV hA hR hO hS)
    (agr_cls_SS_1z hV hA hR hO hS) (agr_cls_SS_1p hV hA hR hO hS)

theorem agr_c_FoF (hg : D.g ≠ 0) : D.agrAgree D.pieceF (D.oppPiece D.pieceF) :=
  agr_four hV (agr_cls_FoF_0z hV hA hR hO hS hg) (agr_cls_FoF_0p hV hA hR hO hS hg)
    (agr_cls_FoF_1z hV hA hR hO hS hg) (agr_cls_FoF_1p hV hA hR hO hS hg)

theorem agr_c_FoB (hg : D.g ≠ 0) : D.agrAgree D.pieceF (D.oppPiece D.agrB) :=
  agr_four hV (agr_cls_FoB_0z hV hA hR hO hS hg) (agr_cls_FoB_0p hV hA hR hO hS hg)
    (agr_cls_FoB_1z hV hA hR hO hS hg) (agr_cls_FoB_1p hV hA hR hO hS hg)

theorem agr_c_FoS (hg : D.g ≠ 0) : D.agrAgree D.pieceF (D.oppPiece D.pieceS) :=
  agr_four hV (agr_cls_FoS_0z hV hA hR hO hS hg) (agr_cls_FoS_0p hV hA hR hO hS hg)
    (agr_cls_FoS_1z hV hA hR hO hS hg) (agr_cls_FoS_1p hV hA hR hO hS hg)

theorem agr_c_BoB : D.agrAgree D.agrB (D.oppPiece D.agrB) :=
  agr_four hV (agr_cls_BoB_0z hV hA hR hO hS) (agr_cls_BoB_0p hV hA hR hO hS)
    (agr_cls_BoB_1z hV hA hR hO hS) (agr_cls_BoB_1p hV hA hR hO hS)

theorem agr_c_BoS : D.agrAgree D.agrB (D.oppPiece D.pieceS) :=
  agr_four hV (agr_cls_BoS_0z hV hA hR hO hS) (agr_cls_BoS_0p hV hA hR hO hS)
    (agr_cls_BoS_1z hV hA hR hO hS) (agr_cls_BoS_1p hV hA hR hO hS)

theorem agr_c_SoS : D.agrAgree D.pieceS (D.oppPiece D.pieceS) :=
  agr_four hV (agr_cls_SoS_0z hV hA hR hO hS) (agr_cls_SoS_0p hV hA hR hO hS)
    (agr_cls_SoS_1z hV hA hR hO hS) (agr_cls_SoS_1p hV hA hR hO hS)

theorem agr_c_FJ1 (hg : D.g ≠ 0) : D.agrAgree D.pieceF D.agrJ1 :=
  agr_four hV (agr_cls_FJ1_0z hV hA hR hO hS hg) (agr_cls_FJ1_0p hV hA hR hO hS hg)
    (agr_cls_FJ1_1z hV hA hR hO hS hg) (agr_cls_FJ1_1p hV hA hR hO hS hg)

theorem agr_c_FJ2 (hg : D.g ≠ 0) : D.agrAgree D.pieceF D.agrJ2 :=
  agr_four hV (agr_cls_FJ2_0z hV hA hR hO hS hg) (agr_cls_FJ2_0p hV hA hR hO hS hg)
    (agr_cls_FJ2_1z hV hA hR hO hS hg) (agr_cls_FJ2_1p hV hA hR hO hS hg)

theorem agr_c_FJO (hg : D.g ≠ 0) : D.agrAgree D.pieceF D.agrJO :=
  agr_four hV (agr_cls_FJO_0z hV hA hR hO hS hg) (agr_cls_FJO_0p hV hA hR hO hS hg)
    (agr_cls_FJO_1z hV hA hR hO hS hg) (agr_cls_FJO_1p hV hA hR hO hS hg)

theorem agr_c_BJ1 : D.agrAgree D.agrB D.agrJ1 :=
  agr_four hV (agr_cls_BJ1_0z hV hA hR hO hS) (agr_cls_BJ1_0p hV hA hR hO hS)
    (agr_cls_BJ1_1z hV hA hR hO hS) (agr_cls_BJ1_1p hV hA hR hO hS)

theorem agr_c_BJ2 : D.agrAgree D.agrB D.agrJ2 :=
  agr_four hV (agr_cls_BJ2_0z hV hA hR hO hS) (agr_cls_BJ2_0p hV hA hR hO hS)
    (agr_cls_BJ2_1z hV hA hR hO hS) (agr_cls_BJ2_1p hV hA hR hO hS)

theorem agr_c_BJO : D.agrAgree D.agrB D.agrJO :=
  agr_four hV (agr_cls_BJO_0z hV hA hR hO hS) (agr_cls_BJO_0p hV hA hR hO hS)
    (agr_cls_BJO_1z hV hA hR hO hS) (agr_cls_BJO_1p hV hA hR hO hS)

theorem agr_c_SJ1 : D.agrAgree D.pieceS D.agrJ1 :=
  agr_four hV (agr_cls_SJ1_0z hV hA hR hO hS) (agr_cls_SJ1_0p hV hA hR hO hS)
    (agr_cls_SJ1_1z hV hA hR hO hS) (agr_cls_SJ1_1p hV hA hR hO hS)

theorem agr_c_SJ2 : D.agrAgree D.pieceS D.agrJ2 :=
  agr_four hV (agr_cls_SJ2_0z hV hA hR hO hS) (agr_cls_SJ2_0p hV hA hR hO hS)
    (agr_cls_SJ2_1z hV hA hR hO hS) (agr_cls_SJ2_1p hV hA hR hO hS)

theorem agr_c_SJO : D.agrAgree D.pieceS D.agrJO :=
  agr_four hV (agr_cls_SJO_0z hV hA hR hO hS) (agr_cls_SJO_0p hV hA hR hO hS)
    (agr_cls_SJO_1z hV hA hR hO hS) (agr_cls_SJO_1p hV hA hR hO hS)

theorem agr_c_J1J1 : D.agrAgree D.agrJ1 D.agrJ1 :=
  agr_four hV (agr_cls_J1J1_0z hV hA hR hO hS) (agr_cls_J1J1_0p hV hA hR hO hS)
    (agr_cls_J1J1_1z hV hA hR hO hS) (agr_cls_J1J1_1p hV hA hR hO hS)

theorem agr_c_J1J2 : D.agrAgree D.agrJ1 D.agrJ2 :=
  agr_four hV (agr_cls_J1J2_0z hV hA hR hO hS) (agr_cls_J1J2_0p hV hA hR hO hS)
    (agr_cls_J1J2_1z hV hA hR hO hS) (agr_cls_J1J2_1p hV hA hR hO hS)

theorem agr_c_J1JO : D.agrAgree D.agrJ1 D.agrJO :=
  agr_four hV (agr_cls_J1JO_0z hV hA hR hO hS) (agr_cls_J1JO_0p hV hA hR hO hS)
    (agr_cls_J1JO_1z hV hA hR hO hS) (agr_cls_J1JO_1p hV hA hR hO hS)

theorem agr_c_J2J2 : D.agrAgree D.agrJ2 D.agrJ2 :=
  agr_four hV (agr_cls_J2J2_0z hV hA hR hO hS) (agr_cls_J2J2_0p hV hA hR hO hS)
    (agr_cls_J2J2_1z hV hA hR hO hS) (agr_cls_J2J2_1p hV hA hR hO hS)

theorem agr_c_J2JO : D.agrAgree D.agrJ2 D.agrJO :=
  agr_four hV (agr_cls_J2JO_0z hV hA hR hO hS) (agr_cls_J2JO_0p hV hA hR hO hS)
    (agr_cls_J2JO_1z hV hA hR hO hS) (agr_cls_J2JO_1p hV hA hR hO hS)

theorem agr_c_JOJO : D.agrAgree D.agrJO D.agrJO :=
  agr_four hV (agr_cls_JOJO_0z hV hA hR hO hS) (agr_cls_JOJO_0p hV hA hR hO hS)
    (agr_cls_JOJO_1z hV hA hR hO hS) (agr_cls_JOJO_1p hV hA hR hO hS)

end Classes

/-- The strip is carried to itself by the opposite point. -/
theorem agr_J_self (hV : D.Valid) (hS : D.StarOpp) : agrSub D.agrJ (D.oppPiece D.agrJ) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨j, i⟩ := p
    rw [agr_mem_opp hV, agr_mem_J]
    rw [agr_mem_J] at hp
    have := agr_r_opp hV j
    obtain ⟨fa, fz, fq, fapos, fg, -, -, fNa, -, fc, -, -⟩ := agr_facts hV
    have fNa2 := agr_Na hV
    rw [this]
    rcases agr_mper hV with ⟨-, -, fh⟩ | ⟨-, -, fh⟩ <;> omega
  · obtain ⟨j, i⟩ := p
    show D.agrJ.val j i = (D.oppPiece D.agrJ).val j i
    rw [agr_opp_val, agr_J_opp hV hS]
    linear_combination -2 * agr_ell_a hV

/-- The merged lower pieces: `F_*` (when `g ≠ 0`), the bottom row and `S_*`. -/
def agrLow (X : Piece) : Prop := (D.g ≠ 0 ∧ X = D.pieceF) ∨ X = D.agrB ∨ X = D.pieceS

/-- The merged pieces: the merged lower pieces, their opposites and the strip. -/
def agrMerged (M : Piece) : Prop :=
  (∃ X, D.agrLow X ∧ M = X) ∨ (∃ X, D.agrLow X ∧ M = D.oppPiece X) ∨ M = D.agrJ

section All

variable (hV : D.Valid) (hA : D.ProfilesAdmissible) (hR : D.StripRows) (hO : D.OverlapAffine)
  (hS : D.StarOpp)
include hV hA hR hO hS

theorem agr_LL {X Y : Piece} (hX : D.agrLow X) (hY : D.agrLow Y) : D.agrAgree X Y := by
  rcases hX with ⟨hg, rfl⟩ | rfl | rfl <;> rcases hY with ⟨hg', rfl⟩ | rfl | rfl
  · exact agr_c_FF hV hA hR hO hS hg
  · exact agr_c_FB hV hA hR hO hS hg
  · exact agr_c_FS hV hA hR hO hS hg
  · exact agr_swap (agr_c_FB hV hA hR hO hS hg')
  · exact agr_c_BB hV hA hR hO hS
  · exact agr_c_BS hV hA hR hO hS
  · exact agr_swap (agr_c_FS hV hA hR hO hS hg')
  · exact agr_swap (agr_c_BS hV hA hR hO hS)
  · exact agr_c_SS hV hA hR hO hS

set_option linter.unusedSectionVars false in
/-- From the agreement of `X` with the opposite of `Y`, that of `Y` with the opposite of `X`. -/
theorem agr_flip {X Y : Piece} (h : D.agrAgree X (D.oppPiece Y)) : D.agrAgree Y (D.oppPiece X) :=
  agr_swap (agr_sub (agr_opp hV h) (agr_psub_refl _) (agr_opp_opp_sub hV Y))

theorem agr_LO {X Y : Piece} (hX : D.agrLow X) (hY : D.agrLow Y) :
    D.agrAgree X (D.oppPiece Y) := by
  rcases hX with ⟨hg, rfl⟩ | rfl | rfl <;> rcases hY with ⟨hg', rfl⟩ | rfl | rfl
  · exact agr_c_FoF hV hA hR hO hS hg
  · exact agr_c_FoB hV hA hR hO hS hg
  · exact agr_c_FoS hV hA hR hO hS hg
  · exact agr_flip hV hA hR hO hS (agr_c_FoB hV hA hR hO hS hg')
  · exact agr_c_BoB hV hA hR hO hS
  · exact agr_c_BoS hV hA hR hO hS
  · exact agr_flip hV hA hR hO hS (agr_c_FoS hV hA hR hO hS hg')
  · exact agr_flip hV hA hR hO hS (agr_c_BoS hV hA hR hO hS)
  · exact agr_c_SoS hV hA hR hO hS

theorem agr_LJ {X : Piece} (hX : D.agrLow X) : D.agrAgree X D.agrJ := by
  rcases hX with ⟨hg, rfl⟩ | rfl | rfl
  · exact agr_union2 (agr_c_FJ1 hV hA hR hO hS hg) (agr_c_FJ2 hV hA hR hO hS hg)
      (agr_c_FJO hV hA hR hO hS hg)
  · exact agr_union2 (agr_c_BJ1 hV hA hR hO hS) (agr_c_BJ2 hV hA hR hO hS)
      (agr_c_BJO hV hA hR hO hS)
  · exact agr_union2 (agr_c_SJ1 hV hA hR hO hS) (agr_c_SJ2 hV hA hR hO hS)
      (agr_c_SJO hV hA hR hO hS)

theorem agr_JJ : D.agrAgree D.agrJ D.agrJ := by
  have c11 := agr_c_J1J1 hV hA hR hO hS
  have c12 := agr_c_J1J2 hV hA hR hO hS
  have c1O := agr_c_J1JO hV hA hR hO hS
  have c22 := agr_c_J2J2 hV hA hR hO hS
  have c2O := agr_c_J2JO hV hA hR hO hS
  have cOO := agr_c_JOJO hV hA hR hO hS
  exact agr_union1 (agr_union2 c11 c12 c1O) (agr_union2 (agr_swap c12) c22 c2O)
    (agr_union2 (agr_swap c1O) (agr_swap c2O) cOO)

theorem agr_OJ {X : Piece} (hX : D.agrLow X) : D.agrAgree (D.oppPiece X) D.agrJ :=
  agr_sub (agr_opp hV (agr_LJ hV hA hR hO hS hX)) (agr_psub_refl _) (agr_J_self hV hS)

/-- Any two merged pieces agree modulo the periods. -/
theorem agr_all {M N : Piece} (hM : D.agrMerged M) (hN : D.agrMerged N) : D.agrAgree M N := by
  rcases hM with ⟨X, hX, rfl⟩ | ⟨X, hX, rfl⟩ | rfl <;>
    rcases hN with ⟨Y, hY, rfl⟩ | ⟨Y, hY, rfl⟩ | rfl
  · exact agr_LL hV hA hR hO hS hX hY
  · exact agr_LO hV hA hR hO hS hX hY
  · exact agr_LJ hV hA hR hO hS hX
  · exact agr_swap (agr_LO hV hA hR hO hS hY hX)
  · exact agr_opp hV (agr_LL hV hA hR hO hS hX hY)
  · exact agr_OJ hV hA hR hO hS hX
  · exact agr_swap (agr_LJ hV hA hR hO hS hY)
  · exact agr_swap (agr_OJ hV hA hR hO hS hY)
  · exact agr_JJ hV hA hR hO hS

end All

theorem agr_cover_low (hV : D.Valid) (hP : D.StdPeriodic) {P : Piece} (h : P ∈ D.lowerPieces) :
    ∃ X, D.agrLow X ∧ agrSub P X := by
  unfold lowerPieces at h
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at h
  rcases h with (h | ⟨k, hk, rfl⟩) | rfl
  · by_cases hg : D.g = 0
    · simp [hg] at h
    · simp only [hg, if_false, List.mem_singleton] at h
      subst h
      exact ⟨_, Or.inl ⟨hg, rfl⟩, agr_psub_refl _⟩
  · exact ⟨_, Or.inr (Or.inl rfl), agr_sub_P hV hP (by omega)⟩
  · exact ⟨_, Or.inr (Or.inr rfl), agr_psub_refl _⟩

/-- Every piece lies inside a merged piece, with the same reading. -/
theorem agr_cover (hV : D.Valid) (hP : D.StdPeriodic) {P : Piece} (h : P ∈ D.pieces) :
    ∃ M, D.agrMerged M ∧ agrSub P M := by
  unfold pieces at h
  simp only [List.mem_append, List.mem_map] at h
  rcases h with (h | ⟨Y, hY, rfl⟩) | h
  · obtain ⟨X, hX, hPX⟩ := agr_cover_low hV hP h
    exact ⟨X, Or.inl ⟨X, hX, rfl⟩, hPX⟩
  · obtain ⟨X, hX, hPX⟩ := agr_cover_low hV hP hY
    exact ⟨_, Or.inr (Or.inl ⟨X, hX, rfl⟩), agr_psub_opp hPX⟩
  · unfold stripPieces at h
    simp only [List.mem_map, List.mem_range] at h
    obtain ⟨k, hk, rfl⟩ := h
    exact ⟨_, Or.inr (Or.inr rfl), agr_sub_J hV hk⟩

end RectData

/-- **Agreement of the pieces** (Section 9.5): under the readings of the rectangle rule, the
readings of any two pieces at two points that differ by periods differ by the increment of the
child's profile. -/
theorem agreementStatement : AgreementStatement := by
  intro D hV hA _ hP hR hO _ hS P hPm Q hQm p hp k l hq
  obtain ⟨M, hM, hPM⟩ := RectData.agr_cover hV hP hPm
  obtain ⟨N, hN, hQN⟩ := RectData.agr_cover hV hP hQm
  have h := RectData.agr_sub (RectData.agr_all hV hA hR hO hS hM hN) hPM hQN p.1 p.2 hp k l hq
  unfold RectData.agrGv at h
  linarith

end

end FLatticePaper.Section9.SlopeGrid
