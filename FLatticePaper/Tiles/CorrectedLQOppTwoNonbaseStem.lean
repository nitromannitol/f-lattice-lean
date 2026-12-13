import FLatticePaper.Tiles.CorrectedLQOppTwoNonbaseBridge

/-! # The stem against the selected opposite odd register

The horizontal bands separate the positive stem from the selected odd
register in the opposite even copy, in both phases.
-/

namespace FLatticePaper.Tiles.CorrectedLQOppTwoNonbaseStem

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps CorrectedCellsBands

set_option maxHeartbeats 400000 in
/-- The two translated odd bands are disjoint. The determinant bound is the
unit Farey determinant of the old even and new odd periods. -/
theorem stem_odd_band_disjoint (d n f g : ℤ) (hd : 1 ≤ n) (hn : n < d)
    (hf : 1 ≤ f) (hg : 0 ≤ g) (hdet : -1 ≤ d * g - n * f ∧ d * g - n * f ≤ 1)
    (hparity : (f + g) % 2 = 0) (odd : Bool) (t : Site) :
    let A : Site := (2 * d, 2 * n)
    let B : Site := (n - d, n + d)
    let U : Site := (f, g)
    let V : Site := (g - f, g + f)
    let Δ := if odd then B - A + U + V else A + B + V - U
    Band A B 0 0 t → ¬ Band A B 0 0 (t - Δ) := by
  dsimp only
  let A : Site := (2 * d, 2 * n)
  let B : Site := (n - d, n + d)
  let U : Site := (f, g)
  let V : Site := (g - f, g + f)
  let Δ := if odd then B - A + U + V else A + B + V - U
  change Band A B 0 0 t → ¬ Band A B 0 0 (t - Δ)
  have hJ : n + d ≤ f * (n + d) + g * (d - n) := by
    have h1 := mul_nonneg (show 0 ≤ f - 1 by omega) (show 0 ≤ n + d by omega)
    have h2 := mul_nonneg hg (show 0 ≤ d - n by omega)
    nlinarith
  have hΔ : (Δ.1 + Δ.2) % 2 = 0 := by
    cases odd
    · change ((2 * d + (n - d) + (g - f) - f) +
        (2 * n + (n + d) + (g + f) - g)) % 2 = 0
      omega
    · change ((n - d - 2 * d + f + (g - f)) +
        (n + d - 2 * n + g + (g + f))) % 2 = 0
      omega
  have hpar : oddSite (t - Δ) = oddSite t := by
    have hmod : ((t.1 - Δ.1) + (t.2 - Δ.2)) % 2 = (t.1 + t.2) % 2 := by omega
    simp only [oddSite, Prod.fst_sub, Prod.snd_sub, hmod]
  intro ht hp
  simp only [Band, Nat.cast_zero, zero_mul, add_zero, hpar] at ht hp
  obtain ⟨_, ht, _, _⟩ := ht
  obtain ⟨hp, _, _, _⟩ := hp
  cases ho : oddSite t <;> cases odd <;>
    simp [allowances, probe, cross, ho, A, B, U, V, Δ] at ht hp
  all_goals try (split_ifs at ht hp)
  all_goals nlinarith [hJ, hdet.1, hdet.2]

set_option maxHeartbeats 400000 in
/-- The positive stem is disjoint from the selected odd-register subcopy
of the opposite standard even tile. -/
theorem stem_avoids_opposite_p (v : Word) (z : Site)
    (hz : z - ConnectedAltL.eStemPos (v ++ [Digit.two]) true 0 ∈ oddTile v) :
    let u := v ++ [Digit.two]
    z - CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true -
      CorrectedLQOppStd2.pSubOff u true ∉ oddTile v := by
  dsimp only
  let u := v ++ [Digit.two]
  let P := (parentsAt v).current .odd
  let Q := (parentsAt v).even
  let A := vP1 u
  let B := vP2 u
  let U := vQ1 u
  let V := vQ2 u
  let S := ConnectedAltL.eStemPos u true 0
  let D := CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true
  let T := CorrectedLQOppStd2.pSubOff u true
  let Δ := if W1Odd v then B - A + U + V else A + B + V - U
  change z - D - T ∉ oddTile v
  have hP := (parentsAt_valid v).current_interior .odd
  change 0 < P.num ∧ P.num < P.den at hP
  have hQ := (parentsAt_valid v).even_bounds
  change 0 < Q.den ∧ 0 ≤ Q.num ∧ Q.num ≤ Q.den at hQ
  have hQpar := (parentsAt_valid v).even_parity
  change (Q.num + Q.den) % 2 = 0 at hQpar
  have hdet := (parentsAt_valid v).unit_det
  have hdet' : -1 ≤ P.den * Q.num - P.num * Q.den ∧
      P.den * Q.num - P.num * Q.den ≤ 1 := by
    dsimp [P, Q, Parents.current, Parents.combine, Fraction.det] at hdet ⊢
    rcases hdet with h | h <;> constructor <;> nlinarith
  have hA : A = texV1Odd P := by
    simp [A, P, u, vP1, parentsAt_append_singleton, Parents.step]
  have hB : B = texV2 P := by
    simp [B, P, u, vP2, parentsAt_append_singleton, Parents.step]
  have hU : U = texV1Even Q := by
    simp [U, Q, u, vQ1, parentsAt_append_singleton, Parents.step]
  have hV : V = texV2 Q := by
    simp [V, Q, u, vQ2, parentsAt_append_singleton, Parents.step]
  have hphase : W1Odd u = W1Odd v := by
    exact ConnectedAltL.W1Odd_snoc_two v
  have hword : v ++ [Digit.two, Digit.three] = u ++ [Digit.three] := by
    simp [u, List.append_assoc]
  have hphase3 : W1Odd (v ++ [Digit.two, Digit.three]) = W1Odd v := by
    rw [hword, ConnectedAltL.W1Odd_snoc_three, hphase]
  have hparents3 : parentsAt (v ++ [Digit.two, Digit.three]) =
      ((parentsAt v).step Digit.two).step Digit.three := by
    rw [hword, parentsAt_append_singleton]
    simp [u, parentsAt_append_singleton]
  have hframe : D + T - S = Δ := by
    cases ho : W1Odd v <;> apply Prod.ext
    all_goals simp [D, T, S, Δ, A, B, U, V, u, ConnectedAltL.eStemPos,
      evenLInitOff, CorrectedLQOppStd.oppStd, CorrectedLQOppStd2.pSubOff,
      JointRot.stripTrailing_snoc, p0Off, q0Off, offsetP0, offsetQ0,
      altOff, coeffOff, hphase, hphase3, hparents3, ho, vP1, vP2, vQ1, vQ2,
      parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine,
      texV1Odd, texV1Even, texV2] <;> ring
  have hzband : Band A B 0 0 (z - S) := by
    have h := (odd_band v _).1 hz
    simpa [S, hA, hB, P, SiteInduction.curO] using h
  have hno := stem_odd_band_disjoint P.den P.num Q.den Q.num (by omega) (by omega)
    (by omega) (by omega) hdet' (by omega) (W1Odd v) (z - S)
  have hno' : ¬ Band A B 0 0 (z - S - Δ) := by
    have h := hno (by simpa [hA, hB, texV1Odd, texV2] using hzband)
    simpa [Δ, hA, hB, hU, hV, texV1Odd, texV1Even, texV2] using h
  have he : z - D - T = z - S - Δ := by rw [← hframe]; abel
  intro hp
  have h := (odd_band v _).1 hp
  rw [he] at h
  apply hno'
  simpa [hA, hB, P, SiteInduction.curO] using h

/-- Every positive stem point in the opposite even tile is covered by the
selected even register. The selected odd register cannot cover it. -/
theorem stem_opposite_only_q (v : Word) (hv : ¬ IsBase v) (z : Site)
    (hz : z - ConnectedAltL.eStemPos (v ++ [Digit.two]) true 0 ∈ oddTile v)
    (ho : z - CorrectedLQOppStd.oppStd ((v ++ [Digit.two]) ++ [Digit.three]) true ∈
      evenTile (v ++ [Digit.two])) :
    let u := v ++ [Digit.two]
    z - CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true - q0Off u .q1Plus ∈
      (regOdo cellData (fun w => domOdo (oddTile w)) (fun w => domOdo (evenTile w))
        (regsAt u).2 false).dom ∧
    z - CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true -
      CorrectedLQOppStd2.pSubOff u true ∉ oddTile v := by
  dsimp only
  let u := v ++ [Digit.two]
  let P := JointRot.eStem cellData (fun w => domOdo (oddTile w))
    (fun w => domOdo (evenTile w)) u true 0
  have hpre : stripTrailing Digit.three u = u := by
    simp [u, JointRot.stripTrailing_snoc]
  have hr : (regsAt u).1 = some v := by
    rw [show u = v ++ [Digit.two] from rfl, WeakStepPaper.regsAt_snoc]
    rfl
  have hp : P ∈ evenLPieces cellData (fun w => domOdo (oddTile w))
      (fun w => domOdo (evenTile w)) (fun w => domOdo (LCorrecProps.altOddT w))
      (fun w => domOdo (LCorrecProps.altEvenT w)) u true false := by
    rw [JointRot.evenLPieces_split]
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩
  have hm : z ∈ P.placed := by
    apply JointRot.mem_placed.mpr
    change z - ConnectedAltL.eStemPos u true 0 ∈
      (regOdo cellData (fun w => domOdo (oddTile w)) (fun w => domOdo (evenTile w))
        (regsAt (stripTrailing Digit.three u)).1 true).dom
    simpa [hpre, hr, regOdo, domOdo, u] using hz
  have hL : z ∈ evenLCells u true false := by
    unfold evenLCells
    exact JointGlue.mem_pieceUnion.2 ⟨P, hp, hm⟩
  have hno := stem_avoids_opposite_p v z hz
  have hcover := CorrectedLQOppTwoNonbase.opposite_cover v hv true z hL ho
  have hr' : (regsAt (v ++ [Digit.two])).1 = some v := hr
  simp only [CorrectedLQOpp.oppSub, if_true, hr'] at hcover
  exact ⟨hcover.resolve_right hno, hno⟩

/-- The physical positive stem meets the opposite child only through the
selected even register. -/
theorem placed_stem_opposite_only_q (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (f : Word → JSlice) (v q : Word) (hv : ¬ IsBase v) (hq : (regsAt v).2 = some q)
    (n : ℕ) (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let O := CorrectedHeadColumn.evenOff u true false
    let C := O + CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true
    let P := stdPiece (f v).tOdd (ConnectedAltL.eStemPos u true 0 + O)
      (TileHalfTurnL.eAffAt u true (TileHalfTurnL.eStemC u true 0) + CorrectedHeadHeights.outerAff u true false)
    ∀ z ∈ P.placed, z - C ∈ (f u).tEven.dom →
      z - (C + q0Off u .q1Plus) ∈ (f q).tEven.dom := by
  dsimp only
  let u := v ++ [Digit.two]
  let O := CorrectedHeadColumn.evenOff u true false
  let C := O + CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true
  let P := stdPiece (f v).tOdd (ConnectedAltL.eStemPos u true 0 + O)
    (TileHalfTurnL.eAffAt u true (TileHalfTurnL.eStemC u true 0) + CorrectedHeadHeights.outerAff u true false)
  change ∀ z ∈ P.placed, z - C ∈ (f u).tEven.dom →
    z - (C + q0Off u .q1Plus) ∈ (f q).tEven.dom
  have hvl : v.length < n := lt_trans (by simp) hlen
  have hql : q.length < n := lt_trans (JointInduction.regsAt_lt v q (Or.inr hq)) hvl
  have hPdom : (f v).tOdd.dom = oddTile v := by
    rw [(WeakStepAssembly.slice_domains D f v (hg v hvl).1).1, hS]
    rfl
  have hQdom : (f q).tEven.dom = evenTile q := by
    rw [(WeakStepAssembly.slice_domains D f q (hg q hql).1).2, hS]
    rfl
  have hUdom : (f u).tEven.dom = evenTile u := CorrectedLQFam.tEven_dom D hS f u (hg u hlen).1
  have hqu : (regsAt u).2 = some q := by
    rw [show u = v ++ [Digit.two] from rfl, WeakStepPaper.regsAt_snoc]
    simpa [regStep] using hq
  intro z hz ho
  have hs : z - O - ConnectedAltL.eStemPos u true 0 ∈ oddTile v := by
    have h := (LTransport.mem_placed_std _ _ _ _).1 hz
    have he : z - O - ConnectedAltL.eStemPos u true 0 =
        z - (ConnectedAltL.eStemPos u true 0 + O) := by abel
    rw [he, ← hPdom]
    exact h
  have hop : z - O - CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true ∈ evenTile u := by
    have he : z - O - CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true = z - C := by
      dsimp [C]
      abel
    rw [he, ← hUdom]
    exact ho
  have h := (stem_opposite_only_q v hv (z - O) hs hop).1
  have hqu' : (regsAt (v ++ [Digit.two])).2 = some q := hqu
  simp only [hqu', regOdo, domOdo] at h
  have he : z - O - CorrectedLQOppStd.oppStd (u ++ [Digit.three]) true - q0Off u .q1Plus =
      z - (C + q0Off u .q1Plus) := by
    dsimp [C]
    abel
  rw [he] at h
  rwa [hQdom]

end FLatticePaper.Tiles.CorrectedLQOppTwoNonbaseStem
