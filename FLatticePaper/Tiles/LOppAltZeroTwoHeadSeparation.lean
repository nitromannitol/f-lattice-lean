import FLatticePaper.Tiles.CorrectedLQOppTwoNonbaseP
import FLatticePaper.Tiles.LOppAltZeroTwoDonor

/-! # Separation of the added head from the first odd copy

Transverse band bounds separate the added alternate head from the first
ordinary odd-register copy in both phases.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoHeadSeparation

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps CorrectedCellsBands CorrectedHeadHeights

/-- Every zero-length band with an odd-period transverse vector has these
uniform transverse bounds. -/
theorem transverse_bounds (a x : Site) (m n : ℤ) (hn : 0 ≤ n) (hm : n ≤ m)
    (hx : Band a (n - m, n + m) 0 0 x) :
    -m ≤ cross x (n - m, n + m) ∧
      cross x (n - m, n + m) ≤ cross a (n - m, n + m) + 2 * m := by
  obtain ⟨_, _, hlo, hhi⟩ := hx
  cases hp : oddSite x <;>
    simp [allowances, probe, cross, mulI, hp] at hlo hhi ⊢
  all_goals try (split_ifs at hlo hhi)
  all_goals constructor <;> nlinarith

set_option maxHeartbeats 400000 in
/-- The added head's two polygons are disjoint from either transverse
translate of the first odd copy. The determinant sign is the phase sign
of the Farey parents. -/
theorem added_head_first_odd_disjoint_extra (m n f g : ℤ) (hn : 1 ≤ n) (hnm : n < m)
    (hf : 3 ≤ f) (hg : 0 ≤ g) (odd : Bool)
    (hdet : f * n - g * m = if odd then 1 else -1) (x : Site) (extra : Bool) :
    let A : Site := (2 * m, 2 * n)
    let B : Site := (n - m, n + m)
    let U : Site := (f, g)
    let V : Site := (g - f, g + f)
    let W := A - U
    let gap := B - V + (if odd then -U else U)
    let off := (if odd then A + (2 : ℤ) • U + V else V - A - U) -
      (if extra then B else 0)
    (Band W B 0 0 x ∨ Band W B 0 0 (x - gap)) → ¬ Band A B 0 0 (x + off) := by
  dsimp only
  let A : Site := (2 * m, 2 * n)
  let B : Site := (n - m, n + m)
  let U : Site := (f, g)
  let V : Site := (g - f, g + f)
  let W := A - U
  let gap := B - V + (if odd then -U else U)
  let off := (if odd then A + (2 : ℤ) • U + V else V - A - U) -
      (if extra then B else 0)
  change (Band W B 0 0 x ∨ Band W B 0 0 (x - gap)) → ¬ Band A B 0 0 (x + off)
  have hC : 3 * (m + n) ≤ f * (m + n) + g * (m - n) := by
    have h₁ := mul_nonneg (show 0 ≤ f - 3 by omega) (show 0 ≤ m + n by omega)
    have h₂ := mul_nonneg hg (show 0 ≤ m - n by omega)
    nlinarith
  intro hh hp
  obtain ⟨hplo, hphi⟩ := transverse_bounds A (x + off) m n (by omega) (by omega) hp
  rcases hh with hh | hh
  · obtain ⟨hhlo, hhhi⟩ := transverse_bounds W x m n (by omega) (by omega) hh
    cases ho : odd <;> cases he : extra <;> simp [ho] at hdet
    all_goals simp only [A, B, U, V, W, off, ho, Bool.false_eq_true, if_false, if_true,
      cross, he, sub_zero, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, two_smul] at hhlo hhhi hplo hphi
    all_goals nlinarith [hC]
  · obtain ⟨hhlo, hhhi⟩ := transverse_bounds W (x - gap) m n (by omega) (by omega) hh
    cases ho : odd <;> cases he : extra <;> simp [ho] at hdet
    all_goals simp only [A, B, U, V, W, gap, off, ho, Bool.false_eq_true, if_false, if_true,
      cross, he, sub_zero, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg,
      Prod.snd_neg, two_smul] at hhlo hhhi hplo hphi
    all_goals nlinarith [hC]

/-- The added head is disjoint from the first odd copy. -/
theorem added_head_first_odd_disjoint (m n f g : ℤ) (hn : 1 ≤ n) (hnm : n < m)
    (hf : 3 ≤ f) (hg : 0 ≤ g) (odd : Bool)
    (hdet : f * n - g * m = if odd then 1 else -1) (x : Site) :
    let A : Site := (2 * m, 2 * n)
    let B : Site := (n - m, n + m)
    let U : Site := (f, g)
    let V : Site := (g - f, g + f)
    let W := A - U
    let gap := B - V + (if odd then -U else U)
    let off := if odd then A + (2 : ℤ) • U + V else V - A - U
    (Band W B 0 0 x ∨ Band W B 0 0 (x - gap)) → ¬ Band A B 0 0 (x + off) := by
  simpa only [Bool.false_eq_true, if_false, sub_zero] using
    added_head_first_odd_disjoint_extra m n f g hn hnm hf hg odd hdet x false

set_option maxHeartbeats 400000 in
/-- The offset from the first ordinary odd copy to the added positive head. -/
theorem added_head_first_odd_offset (v : Word) :
    let u := v ++ [Digit.two]
    let w := u ++ [Digit.three]
    ConnectedAltL.eHeadPos u true 1 + CorrectedHeadColumn.evenOff u true true -
      (CorrectedLQ.offQ w false + q0Off u .p1DPlus) =
        (if W1Odd v then vP1 u + (2 : ℤ) • vQ1 u + vQ2 u
          else vQ2 u - vP1 u - vQ1 u) := by
  dsimp only
  let u := v ++ [Digit.two]
  have hpre : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hk : trailingCount Digit.three u = 0 := by simp [u, JointRot.trailingCount_snoc]
  have hlast : u.getLast? = some Digit.two := by simp [u]
  have hp : W1Odd u = W1Odd v := ConnectedAltL.W1Odd_snoc_two v
  have hword : v ++ [Digit.two, Digit.three] = u ++ [Digit.three] := by
    simp [u, List.append_assoc]
  have hw : W1Odd (v ++ [Digit.two, Digit.three]) = W1Odd v := by
    rw [hword, ConnectedAltL.W1Odd_snoc_three, hp]
  have hparents : parentsAt (v ++ [Digit.two, Digit.three]) =
      ((parentsAt v).step Digit.two).step Digit.three := by
    rw [hword, parentsAt_append_singleton]
    simp [u, parentsAt_append_singleton]
  cases ho : W1Odd v <;> apply Prod.ext
  all_goals simp [ConnectedAltL.eHeadPos, CorrectedHeadColumn.evenOff, CorrectedLQ.offQ,
    evenKCoeff, evenLInitOff, q0Off, offsetQ0, altOff, altQ0Coeff, coeffOff,
    hpre, hk, hlast, hp, hw, hparents, ho, u, vP1, vP2, vQ1, vQ2,
    parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine,
    texV1Odd, texV1Even, texV2]
  all_goals ring

set_option maxHeartbeats 400000 in
/-- The offsets from the two even-register copies to the added positive head. -/
theorem added_head_even_offsets (v : Word) :
    let u := v ++ [Digit.two]
    let w := u ++ [Digit.three]
    let H := ConnectedAltL.eHeadPos u true 1 + CorrectedHeadColumn.evenOff u true true
    let C := CorrectedLQ.offQ w false
    H - (C + q0Off u .q1Plus) =
        (if W1Odd v then (2 : ℤ) • vQ1 u + vQ2 u else vQ2 u - vP1 u) ∧
    H - (C + q0Off u .q1Minus) =
        (if W1Odd v then vP1 u - (2 : ℤ) • vP2 u + (2 : ℤ) • vQ1 u + vQ2 u
          else vQ2 u - (2 : ℤ) • vP1 u - (2 : ℤ) • vP2 u) := by
  dsimp only
  let u := v ++ [Digit.two]
  have hpre : stripTrailing Digit.three u = u := by simp [u, JointRot.stripTrailing_snoc]
  have hk : trailingCount Digit.three u = 0 := by simp [u, JointRot.trailingCount_snoc]
  have hlast : u.getLast? = some Digit.two := by simp [u]
  have hp : W1Odd u = W1Odd v := ConnectedAltL.W1Odd_snoc_two v
  have hword : v ++ [Digit.two, Digit.three] = u ++ [Digit.three] := by
    simp [u, List.append_assoc]
  have hw : W1Odd (v ++ [Digit.two, Digit.three]) = W1Odd v := by
    rw [hword, ConnectedAltL.W1Odd_snoc_three, hp]
  have hparents : parentsAt (v ++ [Digit.two, Digit.three]) =
      ((parentsAt v).step Digit.two).step Digit.three := by
    rw [hword, parentsAt_append_singleton]
    simp [u, parentsAt_append_singleton]
  cases ho : W1Odd v <;> constructor <;> apply Prod.ext
  all_goals simp [ConnectedAltL.eHeadPos, CorrectedHeadColumn.evenOff, CorrectedLQ.offQ,
    evenKCoeff, evenLInitOff, q0Off, offsetQ0, altOff, altQ0Coeff, coeffOff,
    hpre, hk, hlast, hp, hw, hparents, ho, u, vP1, vP2, vQ1, vQ2,
    parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine,
    texV1Odd, texV1Even, texV2]
  all_goals ring

set_option maxHeartbeats 400000 in
/-- The added positive head is disjoint from either full odd-register copy
of the first doubled entry, in both phases. -/
theorem added_head_avoids_first_odd_extra (v : Word) (hv : ¬ IsBase v) (z : Site) (extra : Bool) :
    let u := v ++ [Digit.two]
    let H := ConnectedAltL.eHeadPos u true 1 + CorrectedHeadColumn.evenOff u true true
    let P := CorrectedLQ.offQ (u ++ [Digit.three]) false + q0Off u .p1DPlus
    z - H ∈ altOddT v → z - (P + (if extra then vP2 u else 0)) ∉ oddTile v := by
  dsimp only
  let u := v ++ [Digit.two]
  let H := ConnectedAltL.eHeadPos u true 1 + CorrectedHeadColumn.evenOff u true true
  let P := CorrectedLQ.offQ (u ++ [Digit.three]) false + q0Off u .p1DPlus
  let A := vP1 u
  let B := vP2 u
  let U := vQ1 u
  let V := vQ2 u
  let m := ((parentsAt v).current .odd).den
  let n := ((parentsAt v).current .odd).num
  let f := (parentsAt v).even.den
  let g := (parentsAt v).even.num
  let x := z - H
  change x ∈ altOddT v → z - (P + (if extra then B else 0)) ∉ oddTile v
  intro hx hp
  have hpar := (parentsAt_valid v).current_interior .odd
  change 0 < n ∧ n < m at hpar
  have hproper := SiteScope.proper_of_not_base v hv
  have heven := (parentsAt_valid v).even_parity
  change (g + f) % 2 = 0 at heven
  have hgpos : 0 < g := hproper.2.2.1
  have hgf : g < f := hproper.2.2.2
  have hf : 3 ≤ f := by omega
  have hg : 0 ≤ g := by omega
  have hsign := AltParentSharedSites.phase_at v
  have hdet : f * n - g * m = if W1Odd v then 1 else -1 := by
    dsimp [f, g, n, m, Parents.current, Parents.combine, Fraction.det] at hsign ⊢
    cases ho : W1Odd v <;> simp [ho] at hsign ⊢ <;> nlinarith [hsign]
  have hA : A = (2 * m, 2 * n) := by
    ext <;> simp [A, u, m, n, vP1, parentsAt_append_singleton, Parents.step, texV1Odd]
  have hB : B = (n - m, n + m) := by
    ext <;> simp [B, u, m, n, vP2, parentsAt_append_singleton, Parents.step, texV2]
  have hU : U = (f, g) := by
    ext <;> simp [U, u, f, g, vQ1, parentsAt_append_singleton, Parents.step, texV1Even]
  have hV : V = (g - f, g + f) := by
    ext <;> simp [V, u, f, g, vQ2, parentsAt_append_singleton, Parents.step, texV2]
  have haxis : vP1 v + vQ1 v = A - U := by
    ext <;> simp [A, U, u, vP1, vQ1, parentsAt_append_singleton,
      Parents.step, Parents.current, Parents.combine, texV1Odd, texV1Even] <;> ring
  have hvertical : vP2 v + vQ2 v = B := by
    ext <;> simp [B, u, vP2, vQ2, parentsAt_append_singleton,
      Parents.step, Parents.current, Parents.combine, texV2] <;> ring
  have hq : vQ1 v = U := by simp [U, u, vQ1, parentsAt_append_singleton, Parents.step]
  have hy : vP2 v = B - V := by
    rw [← hvertical]
    simp [V, u, vQ2, parentsAt_append_singleton, Parents.step]
  have hpoly := (CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first
    MixedOrientedCoverage.mixed v hv false x).mp hx
  change Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0 x ∨
    Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
      (x - (vP2 v + (-(parentsAt v).odd.det (parentsAt v).even) • vQ1 v)) at hpoly
  rw [haxis, hvertical, AltParentSharedSites.phase_at, hq, hy] at hpoly
  have hpoly' : Band (A - U) B 0 0 x ∨
      Band (A - U) B 0 0 (x - (B - V + if W1Odd v then -U else U)) := by
    cases ho : W1Odd v <;> simpa [ho] using hpoly
  have hoff := added_head_first_odd_offset v
  change H - P = (if W1Odd v then A + (2 : ℤ) • U + V else V - A - U) at hoff
  have he : z - (P + (if extra then B else 0)) =
      x + ((if W1Odd v then A + (2 : ℤ) • U + V else V - A - U) - (if extra then B else 0)) := by
    rw [← hoff]
    dsimp [x]
    abel
  have hp' : Band A B 0 0
      (x + ((if W1Odd v then A + (2 : ℤ) • U + V else V - A - U) - (if extra then B else 0))) := by
    rw [← he]
    have h := (odd_band v (z - (P + (if extra then B else 0)))).1 hp
    simpa [hA, hB, A, B, u, m, n, vP1, vP2, SiteInduction.curO,
      parentsAt_append_singleton, Parents.step, texV1Odd, texV2] using h
  apply added_head_first_odd_disjoint_extra m n f g (by omega) hpar.2 hf hg (W1Odd v) hdet x extra
  · simpa only [hA, hB, hU, hV] using hpoly'
  · simpa only [hA, hB, hU, hV] using hp'

/-- The added positive head is disjoint from entry zero of the opposite
standard even child, in both phases. -/
theorem added_head_avoids_first_odd (v : Word) (hv : ¬ IsBase v) (z : Site) :
    let u := v ++ [Digit.two]
    let H := ConnectedAltL.eHeadPos u true 1 + CorrectedHeadColumn.evenOff u true true
    let P := CorrectedLQ.offQ (u ++ [Digit.three]) false + q0Off u .p1DPlus
    z - H ∈ altOddT v → z - P ∉ oddTile v := by
  simpa only [Bool.false_eq_true, if_false, add_zero] using
    added_head_avoids_first_odd_extra v hv z false

/-- The first ordinary odd-register copy is entry zero of the standard
even child after a two. -/
theorem first_odd_entry (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.two]
    (TileStepAssembly.tEP D f u)[0]? =
      some (stdPiece (f v).tOdd (q0Off u .p1DPlus) (q0Aff u .p1DPlus)) := by
  dsimp only
  have hr : (regsAt (v ++ [Digit.two])).1 = some v := by
    rw [WeakStepPaper.regsAt_snoc]
    rfl
  have hb : below f (v ++ [Digit.two]) v = f v := JointRot.below_of_lt f _ _ (by simp)
  simp [TileStepAssembly.tEP, tileEvenPieces, hr, regOdo, hb]

/-- The actual placed added head avoids the physical translate of entry
zero of the opposite standard even child. -/
theorem physical_added_head_avoids_first_odd (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (n : ℕ) (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let H := head D f u true true 1
    let P := stdPiece (f v).tOdd (C + q0Off u .p1DPlus)
      (CorrectedLQ.affQ (u ++ [Digit.three]) false + q0Aff u .p1DPlus)
    (TileStepAssembly.tEP D f u)[0]? =
      some (stdPiece (f v).tOdd (q0Off u .p1DPlus) (q0Aff u .p1DPlus)) ∧
    ∀ z ∈ H.placed, z ∉ P.placed := by
  dsimp only
  let u := v ++ [Digit.two]
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let H := head D f u true true 1
  let P := stdPiece (f v).tOdd (C + q0Off u .p1DPlus)
    (CorrectedLQ.affQ (u ++ [Digit.three]) false + q0Aff u .p1DPlus)
  refine ⟨first_odd_entry D f v, ?_⟩
  have hvl : v.length < n := lt_trans (by simp) hlen
  have hdom : (f v).tOdd.dom = oddTile v := by
    rw [(WeakStepAssembly.slice_domains D f v (hg v hvl).1).1, hS]
    rfl
  obtain ⟨_, _, tile, _⟩ := (hg v hvl).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, halt, _⟩ := tile
  have halt' : (f v).aOdd.dom = altOddT v := halt.trans (hB v).1
  have hodo : H.odo = (f v).aOdd := by
    change (head D f u false true 0).odo = (f v).aOdd
    exact CorrectedLQOppTwo.head_odo D f v true
  have hoff : H.off = ConnectedAltL.eHeadPos u true 1 + CorrectedHeadColumn.evenOff u true true := by
    rfl
  intro z hz hp
  have hh : z - (ConnectedAltL.eHeadPos u true 1 + CorrectedHeadColumn.evenOff u true true) ∈
      altOddT v := by
    have h := JointRot.mem_placed.mp hz
    rwa [hodo, hoff, halt'] at h
  have ho : z - (C + q0Off u .p1DPlus) ∈ oddTile v := by
    have h := (LTransport.mem_placed_std _ _ _ _).1 hp
    change z - (C + q0Off u .p1DPlus) ∈ (f v).tOdd.dom at h
    rwa [hdom] at h
  exact added_head_avoids_first_odd v hv z hh ho

/-- The corrected second copy of the first doubled odd register is entry
one of the standard even child after a two. -/
theorem first_odd_corrected_entry (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.two]
    (TileStepAssembly.tEP D f u)[1]? = some (stdPiece ((f v).lOdd false false)
      (q0Off u .p1DPlus + vP2 u) (q0Aff u .p1DPlus + aP2 u)) := by
  dsimp only
  have hr : (regsAt (v ++ [Digit.two])).1 = some v := by
    rw [WeakStepPaper.regsAt_snoc]
    rfl
  have hb : below f (v ++ [Digit.two]) v = f v := JointRot.below_of_lt f _ _ (by simp)
  simp [TileStepAssembly.tEP, tileEvenPieces, hr, regOdo, hb]

/-- The added head avoids the actual corrected odd-register donor at entry
one of the opposite standard even child. -/
theorem physical_added_head_avoids_corrected_odd (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (hB : PaperAltBdry D)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (n : ℕ) (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let H := head D f u true true 1
    let P := stdPiece ((f v).lOdd false false) (C + q0Off u .p1DPlus + vP2 u)
      (CorrectedLQ.affQ (u ++ [Digit.three]) false + q0Aff u .p1DPlus + aP2 u)
    (TileStepAssembly.tEP D f u)[1]? = some (stdPiece ((f v).lOdd false false)
      (q0Off u .p1DPlus + vP2 u) (q0Aff u .p1DPlus + aP2 u)) ∧
    ∀ z ∈ H.placed, z ∉ P.placed := by
  dsimp only
  let u := v ++ [Digit.two]
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let H := head D f u true true 1
  let P := stdPiece ((f v).lOdd false false) (C + q0Off u .p1DPlus + vP2 u)
    (CorrectedLQ.affQ (u ++ [Digit.three]) false + q0Aff u .p1DPlus + aP2 u)
  refine ⟨first_odd_corrected_entry D f v, ?_⟩
  have hvl : v.length < n := lt_trans (by simp) hlen
  obtain ⟨_, _, tile, _⟩ := (hg v hvl).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, halt, _⟩ := tile
  have halt' : (f v).aOdd.dom = altOddT v := halt.trans (hB v).1
  have hodo : H.odo = (f v).aOdd := by
    change (head D f u false true 0).odo = (f v).aOdd
    exact CorrectedLQOppTwo.head_odo D f v true
  have hoff : H.off = ConnectedAltL.eHeadPos u true 1 + CorrectedHeadColumn.evenOff u true true := by
    rfl
  have hdonor := LOppAltZeroTwoDonor.donor_domain_subset D hS hB f v hv n hg hlen
  intro z hz hp
  have hh : z - (ConnectedAltL.eHeadPos u true 1 + CorrectedHeadColumn.evenOff u true true) ∈
      altOddT v := by
    have h := JointRot.mem_placed.mp hz
    rwa [hodo, hoff, halt'] at h
  have ho : z - (C + q0Off u .p1DPlus + vP2 u) ∈ oddTile v := by
    apply hdonor
    exact (LTransport.mem_placed_std _ _ _ _).1 hp
  have hsep := added_head_avoids_first_odd_extra v hv z true hh
  apply hsep
  simpa only [if_true] using ho

end FLatticePaper.Tiles.LOppAltZeroTwoHeadSeparation
