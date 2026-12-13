import FLatticePaper.Tiles.LOppAltZeroTwoSecondEntryValues

/-! # Retained support of the second odd entry

The positive short odd donor is contained in its ordinary odd tile. The
added head then forces the signed first-period overlap of that tile.
-/

namespace FLatticePaper.Tiles.LOppAltZeroTwoSecondSupport

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles Standard
open JointFamily JointInduction JointGlue JointRot SurgicalWeak SurgicalAlt SurgicalDict
open LCorrecProps CorrectedCellsBands CorrectedHeadHeights SiteStrings
open LOppAltZeroTwoDonor LOppAltZeroTwoSecondEntryValues

private theorem oddSite_add_even (x y : Site) (hy : (y.1 + y.2) % 2 = 0) :
    oddSite (x + y) = oddSite x := by
  simp only [oddSite, Prod.fst_add, Prod.snd_add]
  have h : (x.1 + y.1 + (x.2 + y.2)) % 2 = (x.1 + x.2) % 2 := by omega
  exact congrArg (fun r : ℤ => decide (r = 1)) h

private theorem oddSite_sub_even (x y : Site) (hy : (y.1 + y.2) % 2 = 0) :
    oddSite (x - y) = oddSite x := by
  simp only [oddSite, Prod.fst_sub, Prod.snd_sub]
  have h : (x.1 - y.1 + (x.2 - y.2)) % 2 = (x.1 + x.2) % 2 := by omega
  exact congrArg (fun r : ℤ => decide (r = 1)) h

/-- Either short odd correction at a nonbase word lies in the ordinary odd
tile, by rotating the corresponding even short correction. -/
theorem odd_short_subset (v : Word) (hv : ¬ IsBase v) (plus : Bool) :
    oddLCells v plus false ⊆ oddTile v := by
  let w := swapW v
  have hw : ¬ IsBase w := Standard.nonbase_swap hv
  have hw3 : ¬ IsBase (w ++ [Digit.three]) :=
    CorrectedSixCopyAlternates.nonbase_append w [Digit.three] hw
  obtain ⟨p, one, hpre⟩ := CorrectedAllRotations.exit_of_nonbase w hw3
  have hdef : EvenLDefined w := by
    apply JointRot.evenLDefined_of_mem
    by_contra h
    apply hw
    right; left
    intro d hd
    by_contra hne
    exact h ⟨d, hd, hne⟩
  have hrot := CorrectedAllRotations.columns w p one (plus != W1Odd w) false hpre
  have hstd := CorrectedCellRotation.even w
  intro z hz
  have he : mulI z + (texV1Even ((parentsAt w).current .even) - ((0, 1) : Site)) ∈
      evenLCells w (plus != W1Odd w) false := by
    apply (hrot z).mp
    cases plus <;> cases hw1 : W1Odd w <;>
      simpa [w, hw1, JointRot.swapW_swapW'] using hz
  have ht := even_short_subset w hdef (plus != W1Odd w) he
  have ho := (hstd z).mpr ht
  simpa [w, JointRot.swapW_swapW'] using ho

/-- The actual short odd donor has its domain in the standard odd tile. -/
theorem odd_short_domain_subset (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (n : ℕ) (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two]).length < n) (plus : Bool) :
    ((f v).lOdd plus false).dom ⊆ oddTile v := by
  have hdef : OddLDefined v := by
    apply JointRot.oddLDefined_of_mem
    by_contra h
    apply hv
    right; right
    intro d hd
    by_contra hne
    exact h ⟨d, hd, hne⟩
  have hgood : GoodBelow D f (v ++ [Digit.two]).length := by
    intro x hx
    exact hg x (lt_trans hx hlen)
  have hdom := CorrectedDomainsFamily.oddL_dom D hS hB f (v ++ [Digit.two]) hgood v
    (by simp) hdef plus false
  rw [JointRot.below_of_lt f (v ++ [Digit.two]) v (by simp)] at hdom
  rw [hdom]
  exact odd_short_subset v hv plus

/-- The second-head band forces the retained first-period translate in the
even phase. -/
theorem even_second_period_band (A B U Y t : Site)
    (hAB : 0 ≤ cross A B) (hU : 0 ≤ cross U B) (hY : cross Y B = -2)
    (hp : oddSite (t + A) = oddSite t)
    (h2 : oddSite (t + A - (Y + U)) = oddSite t)
    (ht : Band A B 0 0 t)
    (hh : Band (A - U) B 0 0 (t + A) ∨
      Band (A - U) B 0 0 (t + A - (Y + U))) :
    Band A B 0 0 (t + A) := by
  simp only [Band, Nat.cast_zero, zero_mul, add_zero, hp, h2] at ht hh ⊢
  rcases ht with ⟨ht₁, ht₂, ht₃, ht₄⟩
  rcases hh with hh | hh
  all_goals rcases hh with ⟨_, _, hh₃, hh₄⟩
  all_goals simp only [allowances, transverse, cross, mulI, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub] at *
  all_goals refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- The second-head band forces the retained first-period translate in the
odd phase. -/
theorem odd_second_period_band (A B U Y t : Site)
    (hAB : 0 ≤ cross A B) (hU : 0 ≤ cross U B) (hY : cross Y B = 2)
    (hp : oddSite (t - A) = oddSite t)
    (h1 : oddSite (t - A - U) = oddSite t)
    (h2 : oddSite (t - A - U - (Y - U)) = oddSite t)
    (ht : Band A B 0 0 t)
    (hh : Band (A - U) B 0 0 (t - A - U) ∨
      Band (A - U) B 0 0 (t - A - U - (Y - U))) :
    Band A B 0 0 (t - A) := by
  simp only [Band, Nat.cast_zero, zero_mul, add_zero, hp, h1, h2] at ht hh ⊢
  rcases ht with ⟨ht₁, ht₂, ht₃, ht₄⟩
  rcases hh with hh | hh
  all_goals rcases hh with ⟨_, _, hh₃, hh₄⟩
  all_goals simp only [allowances, transverse, cross, mulI, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub] at *
  all_goals refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Every point of the added alternate head in the opposite odd subcopy
also lies in the appropriate horizontal-period translate of that subcopy. -/
theorem added_head_period_overlap (v : Word) (hv : ¬ IsBase v) (x : Site)
    (hx : x ∈ LCorrecProps.altOddT v) :
    let u := v ++ [Digit.two]
    let A := vP1 u
    let U := vQ1 u
    let t := x + (if W1Odd v then A + U else -A)
    t ∈ oddTile v →
      (if W1Odd v then t - A else t + A) ∈ oddTile v := by
  dsimp only
  let u := v ++ [Digit.two]
  let A := vP1 u
  let B := vP2 u
  let U := vQ1 u
  let Y := vP2 v
  let t := x + (if W1Odd v then A + U else -A)
  change t ∈ oddTile v → (if W1Odd v then t - A else t + A) ∈ oddTile v
  intro ht
  have hA : A = texV1Odd (SiteInduction.curO v) := by
    ext <;> simp [A, u, vP1, SiteInduction.curO, parentsAt_append_singleton,
      Parents.step, texV1Odd]
  have hB : B = texV2 (SiteInduction.curO v) := by
    ext <;> simp [B, u, vP2, SiteInduction.curO, parentsAt_append_singleton,
      Parents.step, texV2]
  have hAB : 0 ≤ cross A B := by
    let p := (parentsAt v).current .odd
    have hp := (parentsAt_valid v).current_interior .odd
    change 0 < p.num ∧ p.num < p.den at hp
    rw [hA, hB]
    change 0 ≤ 2 * p.den * (p.num + p.den) - 2 * p.num * (p.num - p.den)
    have h₁ := mul_nonneg (show 0 ≤ 2 * p.den by omega) (show 0 ≤ p.num + p.den by omega)
    have h₂ := mul_nonneg (show 0 ≤ 2 * p.num by omega) (show 0 ≤ p.den - p.num by omega)
    linarith only [h₁, h₂]
  have haxis : vP1 v + vQ1 v = A - U := by
    ext <;> simp [A, U, u, vP1, vQ1, parentsAt_append_singleton,
      Parents.step, Parents.current, Parents.combine, texV1Odd, texV1Even] <;> ring
  have hvertical : vP2 v + vQ2 v = B := by
    ext <;> simp [B, u, vP2, vQ2, parentsAt_append_singleton,
      Parents.step, Parents.current, Parents.combine, texV2] <;> ring
  have eA : (A.1 + A.2) % 2 = 0 := by simp [A, vP1, texV1Odd]
  have eY : (Y.1 + Y.2) % 2 = 0 := by simp [Y, vP2, texV2]; omega
  have eU : (U.1 + U.2) % 2 = 0 := by
    have h := (parentsAt_valid v).even_parity
    dsimp [Fraction.Even] at h
    simp [U, u, vQ1, parentsAt_append_singleton, Parents.step, texV1Even]; omega
  have hU : 0 ≤ cross U B := by
    have hp := (parentsAt_valid v).current_interior .odd
    have hq := (parentsAt_valid v).even_bounds
    dsimp [Fraction.Interior, Fraction.InUnitInterval] at hp hq
    have h₁ := mul_nonneg (show 0 ≤ (parentsAt v).even.den - (parentsAt v).even.num by omega)
      (show 0 ≤ ((parentsAt v).current .odd).num by omega)
    have h₂ := mul_nonneg (show 0 ≤ (parentsAt v).even.den + (parentsAt v).even.num by omega)
      (show 0 ≤ ((parentsAt v).current .odd).den by omega)
    simp only [U, B, u, vQ1, vP2, parentsAt_append_singleton, Parents.step,
      cross, texV1Even, texV2]
    nlinarith
  have hcross : cross Y B = 2 * (parentsAt v).odd.det (parentsAt v).even := by
    simp [Y, B, u, vP2, parentsAt_append_singleton, Parents.step,
      Parents.current, Parents.combine, texV2, cross, Fraction.det]; ring
  have hh := (CorrectedAlternateRecursion.all_words CorrectedAlternateFirstExits.first
    MixedOrientedCoverage.mixed v hv false x).mp hx
  change Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0 x ∨
    Band (vP1 v + vQ1 v) (vP2 v + vQ2 v) 0 0
      (x - (Y + (-(parentsAt v).odd.det (parentsAt v).even) • vQ1 v)) at hh
  rw [haxis, hvertical, AltParentSharedSites.phase_at v] at hh
  have hUv : vQ1 v = U := by simp [U, u, vQ1, parentsAt_append_singleton, Parents.step]
  rw [hUv] at hh
  have htb : Band A B 0 0 t := by
    rw [hA, hB]
    exact (odd_band v t).mp ht
  cases ho : W1Odd v
  · have hdet : cross Y B = -2 := by
      have h := AltParentSharedSites.phase_at v
      simp [ho] at h
      rw [hcross]
      omega
    have hpos : x = t + A := by simp [t, ho]
    have hpar1 : oddSite (t + A) = oddSite t := oddSite_add_even t A eA
    have hpar2 : oddSite (t + A - (Y + U)) = oddSite t :=
      (oddSite_sub_even _ _ (by simp only [Prod.fst_add, Prod.snd_add]; omega)).trans hpar1
    have hh' : Band (A - U) B 0 0 (t + A) ∨
        Band (A - U) B 0 0 (t + A - (Y + U)) := by
      simpa [ho, hpos] using hh
    have h := even_second_period_band A B U Y t hAB hU hdet hpar1 hpar2 htb hh'
    simp only [Bool.false_eq_true, if_false]
    apply (odd_band v _).mpr
    simpa [hA, hB] using h
  · have hdet : cross Y B = 2 := by
      have h := AltParentSharedSites.phase_at v
      simp [ho] at h
      rw [hcross]
      omega
    have hpos : x = t - A - U := by simp [t, ho]; abel
    have hpar1 : oddSite (t - A - U) = oddSite t :=
      (oddSite_sub_even (t - A) U eU).trans (oddSite_sub_even t A eA)
    have hpar2 : oddSite (t - A - U - (Y - U)) = oddSite t :=
      (oddSite_sub_even _ _ (by simp only [Prod.fst_sub, Prod.snd_sub]; omega)).trans hpar1
    have hh' : Band (A - U) B 0 0 (t - A - U) ∨
        Band (A - U) B 0 0 (t - A - U - (Y - U)) := by
      simpa [ho, hpos, sub_eq_add_neg] using hh
    have h := odd_second_period_band A B U Y t hAB hU hdet (oddSite_sub_even t A eA) hpar1 hpar2 htb hh'
    simp only [if_true]
    apply (odd_band v _).mpr
    simpa [hA, hB] using h


/-- The actual second odd donor uses this coordinate in the added head. -/
theorem second_entry_offset (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.two]
    let H := head D f u true true 1
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    H.off - (C + q0Off u .p1DMinus) =
      if W1Odd v then vP1 u + vQ1 u else -vP1 u := by
  dsimp only
  let u := v ++ [Digit.two]
  let H := head D f u true true 1
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let B := vP2 u
  have h := LOppAltZeroTwoThirdEntry.third_entry_offset v
  change H.off - (C + (q0Off u .p1DMinus + B)) =
    (if W1Odd v then vP1 u + vQ1 u - B else -vP1 u - B) at h
  change H.off - (C + q0Off u .p1DMinus) = _
  calc
    H.off - (C + q0Off u .p1DMinus) =
        (H.off - (C + (q0Off u .p1DMinus + B))) + B := by abel
    _ = (if W1Odd v then vP1 u + vQ1 u else -vP1 u) := by
      rw [h]
      cases hp : W1Odd v <;> simp

/-- On every added-head/second-entry overlap, the actual corrected odd
donor lies in the ordinary odd tile and on its retained signed-period side. -/
theorem second_entry_retained_support (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (n : ℕ) (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let H := head D f u true true 1
    let P₂ := stdPiece ((f v).lOdd true false) (q0Off u .p1DMinus) (q0Aff u .p1DMinus)
    ∀ z ∈ H.placed, z - C ∈ P₂.placed →
      let t := z - (C + q0Off u .p1DMinus)
      t ∈ oddTile v ∧
      (if W1Odd v then t - texV1Odd (StandardClause.fracOdd v)
        else t + texV1Odd (StandardClause.fracOdd v)) ∈ oddTile v ∧
      t ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0
        (if W1Odd v then Side.vPlus else Side.vMinus)) := by
  dsimp only
  let u := v ++ [Digit.two]
  let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
  let H := head D f u true true 1
  let P₂ := stdPiece ((f v).lOdd true false) (q0Off u .p1DMinus) (q0Aff u .p1DMinus)
  let t := fun z : Site => z - (C + q0Off u .p1DMinus)
  have hvl : v.length < n := lt_trans (by simp) hlen
  obtain ⟨_, _, tile, _⟩ := (hg v hvl).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, halt, _⟩ := tile
  have halt' : (f v).aOdd.dom = altOddT v := halt.trans (hB v).1
  have hodo : H.odo = (f v).aOdd := by
    change (head D f u false true 0).odo = (f v).aOdd
    exact CorrectedLQOppTwo.head_odo D f v true
  have hoff := second_entry_offset D f v
  change H.off - (C + q0Off u .p1DMinus) =
    (if W1Odd v then vP1 u + vQ1 u else -vP1 u) at hoff
  intro z hz hp
  have hx : z - H.off ∈ altOddT v := by
    have h := JointRot.mem_placed.mp hz
    rwa [hodo, halt'] at h
  have htL : t z ∈ ((f v).lOdd true false).dom := by
    have h := (LTransport.mem_placed_std _ _ _ _).1 hp
    have he : t z = z - C - q0Off u .p1DMinus := by dsimp [t]; abel
    rw [he]
    exact h
  have ht : t z ∈ oddTile v := odd_short_domain_subset D hS hB f v hv n hg hlen true htL
  have he : t z = (z - H.off) +
      (if W1Odd v then vP1 u + vQ1 u else -vP1 u) := by
    rw [← hoff]
    dsimp [t]
    abel
  have ht' : (z - H.off) +
      (if W1Odd v then vP1 u + vQ1 u else -vP1 u) ∈ oddTile v := by
    rw [← he]
    exact ht
  have hp' := added_head_period_overlap v hv (z - H.off) hx ht'
  have hperiod : (if W1Odd v then t z - texV1Odd (StandardClause.fracOdd v)
      else t z + texV1Odd (StandardClause.fracOdd v)) ∈ oddTile v := by
    rw [he, (ConnectedAltL.fracOdd_snoc_two v).1]
    exact hp'
  exact ⟨ht, hperiod, CorrectedLQOppTwoNonbaseP.retained_of_period_overlap v (t z) ht hperiod⟩

/-- The second-entry overlap has the same corrected-versus-standard odd
normalization as the retained-side contact. -/
theorem second_entry_retained_values (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (n : ℕ) (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let t₀ : Site := if W1Odd v then vP1 u - (0, 1) else (1, 0)
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let H := head D f u true true 1
    let P₂ := stdPiece ((f v).lOdd true false) (q0Off u .p1DMinus) (q0Aff u .p1DMinus)
    ∃ c : ℤ, t₀ ∈ ((f v).lOdd true false).dom ∧ t₀ ∈ (f v).tOdd.dom ∧
      ((f v).lOdd true false).val t₀ = (f v).tOdd.val t₀ + c ∧
      ∀ z ∈ H.placed, z - C ∈ P₂.placed →
        let t := z - (C + q0Off u .p1DMinus)
        t ∈ ((f v).lOdd true false).dom ∧ t ∈ (f v).tOdd.dom ∧
          ((f v).lOdd true false).val t = (f v).tOdd.val t + c := by
  dsimp only
  obtain ⟨_, c, _, ht₀, hc, _, _⟩ :=
    CorrectedLQOppTwoNonbase.positive_kept_contact D hS hlS f v hv n hg hlen
  obtain ⟨htL, htT, htV⟩ := hc _ ht₀
  refine ⟨c, htL, htT, htV, ?_⟩
  intro z hz hp
  have hside := second_entry_retained_support D hS hB f v hv n hg hlen z hz hp
  exact hc _ hside.2.2

/-- Entries two and three use the same corrected-versus-standard odd
normalization on their respective added-head overlaps. -/
theorem second_third_retained_values (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (hlS : D.lSides = paperLSides)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (n : ℕ) (hg : GoodBelow D f n) (hlen : (v ++ [Digit.two]).length < n) :
    let u := v ++ [Digit.two]
    let C := CorrectedLQ.offQ (u ++ [Digit.three]) false
    let H := head D f u true true 1
    let P₂ := stdPiece ((f v).lOdd true false) (q0Off u .p1DMinus) (q0Aff u .p1DMinus)
    let P₃ := stdPiece (f v).tOdd (q0Off u .p1DMinus + vP2 u)
      (q0Aff u .p1DMinus + aP2 u)
    ∃ c : ℤ,
      (∀ z ∈ H.placed, z - C ∈ P₂.placed →
        let t := z - (C + q0Off u .p1DMinus)
        t ∈ ((f v).lOdd true false).dom ∧ t ∈ (f v).tOdd.dom ∧
          ((f v).lOdd true false).val t = (f v).tOdd.val t + c) ∧
      (∀ z ∈ H.placed, z - C ∈ P₃.placed →
        let t := z - (C + (q0Off u .p1DMinus + vP2 u))
        t ∈ ((f v).lOdd true false).dom ∧ t ∈ (f v).tOdd.dom ∧
          ((f v).lOdd true false).val t = (f v).tOdd.val t + c) := by
  dsimp only
  obtain ⟨_, c, _, _, hc, _, _⟩ :=
    CorrectedLQOppTwoNonbase.positive_kept_contact D hS hlS f v hv n hg hlen
  refine ⟨c, ?_, ?_⟩
  · intro z hz hp
    exact hc _ (second_entry_retained_support D hS hB f v hv n hg hlen z hz hp).2.2
  · intro z hz hp
    exact hc _ (LOppAltZeroTwoThirdEntry.third_entry_retained_side D hS hB f v hv n hg hlen z hz hp).2.1

set_option maxHeartbeats 400000 in
/-- The fourth-entry coordinate after subtracting the transverse period,
and its relation to the signed first-period coordinates in the odd child. -/
theorem translated_fourth_offset (v : Word) :
    let u := v ++ [Digit.two]
    let B := vP2 u
    let A := vP1 u
    let U := vQ1 v
    let Y := vP2 v
    let po := q0Off u .p1DMinus
    let qo := q0Off u .q1Plus
    let ro := p0Off v .q1DMinus
    B + qo - po = oddLInitOff v true + Y ∧
    (if W1Odd v then A + (ro + U) else ro - A) =
      oddLInitOff v true + Y + (if W1Odd v then (2 : ℤ) • U else -(2 : ℤ) • U) := by
  dsimp only
  let u := v ++ [Digit.two]
  have hp : W1Odd u = W1Odd v := ConnectedAltL.W1Odd_snoc_two v
  cases ho : W1Odd v <;> constructor <;> apply Prod.ext
  all_goals simp [q0Off, p0Off, oddLInitOff, offsetQ0, offsetP0,
    hp, ho, vP1, vP2, vQ1, vQ2, u, parentsAt_append_singleton,
    Parents.step, Parents.current, Parents.combine, texV1Odd, texV1Even, texV2]
  all_goals ring

set_option maxHeartbeats 400000 in
/-- Using the other negative even copy leaves a single signed even-parent
period between its coordinate and the translated fourth-entry coordinate. -/
theorem translated_fourth_adjacent_offset (v : Word) :
    let u := v ++ [Digit.two]
    let A := vP1 u
    let U := vQ1 v
    let Y := vP2 v
    let ro := p0Off v .q1DMinus
    (if W1Odd v then A + ro else ro + U - A) =
      oddLInitOff v true + Y + (if W1Odd v then U else -U) := by
  dsimp only
  let u := v ++ [Digit.two]
  cases ho : W1Odd v <;> apply Prod.ext
  all_goals simp [p0Off, oddLInitOff, offsetP0, ho, vP1, vP2, vQ1,
    parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine,
    texV1Odd, texV1Even, texV2]
  all_goals ring

/-- In this odd-phase example the translated fourth coordinate differs from
the unshifted fifth-entry coordinate. -/
theorem odd_example_coordinates :
    let v : Word := [Digit.one]
    let t : Site := (8, 10)
    t - (oddLInitOff v true + vP2 v) = ((2 : ℤ), (4 : ℤ)) ∧
    (t - vP1 (v ++ [Digit.two])) - (p0Off v .q1DMinus + vQ1 v) =
      ((-4 : ℤ), (2 : ℤ)) := by
  decide

end FLatticePaper.Tiles.LOppAltZeroTwoSecondSupport
