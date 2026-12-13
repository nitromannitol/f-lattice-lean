import FLatticePaper.Tiles.WeakAltReflectedUse
import FLatticePaper.Tiles.AltCorrectedGlueEven

/-! Selection of constants and marked alternate fields. -/

namespace FLatticePaper.Tiles.WeakAltSelection

open FLatticePaper.Farey
open Standard (IsBase oddTile evenTile stateAt)
open ChildGlue ClosedPathAlt SiteInduction
open AltCorrectedNodeEven
open WeakAltCentralContacts (EvenAgreement)
open WeakAltReflectedUse (keptField keptOffset keptParent)
open SurgicalAltTiles (altEvenTile)
open PaperAltBase (paperAltBaseTiles)

/-- The full domains of the six placed standard copies in the weak glue. -/
abbrev copies (w u1 u2 : Word) (i : ℕ) : Set Site :=
  pieceSet (altEvenDp w) (altEvenR w) (tEvenSet u2) (tOddSet u1) i

/-- The canonical fields of different parent registers agree on the full
overlaps of their placed domains. -/
theorem mixed_fields_agree (w u1 u2 : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ)
    (hw : ¬ IsBase w) (hP : (stateAt w).tOdd = oddTile u1)
    (hQ : (stateAt w).tEven = evenTile u2) (hA : EvenAgreement w u1 u2 P Q κ)
    (i j : ℕ) (hi : i < 4) (hj₁ : 4 ≤ j) (hj₂ : j < 6) (z : Site)
    (hz₁ : z ∈ copies w u1 u2 i) (hz₂ : z ∈ copies w u1 u2 j) :
    keptField w P Q κ i z = keptField w P Q κ j z := by
  have hi₆ : i < 6 := by omega
  set a := (altEvenDp w).getD i 0
  set b := (altEvenR w).getD (j - 4) 0
  have ha : a ∈ altEvenD w := by
    apply (mem_altEvenDp_iff w a).1
    dsimp [a]
    exact AltSixOverlaps.getD_mem _ i (by simpa [altEvenDp_length] using hi)
  have hb : b ∈ altEvenR w := by
    dsimp [b]
    exact AltSixOverlaps.getD_mem _ (j - 4) (by simp [altEvenR]; omega)
  have hia : i < (altEvenDp w).length := by simpa [altEvenDp_length] using hi
  have hqz : z ∈ shiftS (tEvenSet u2) a := by
    simpa [copies, pieceSet, hia, a] using hz₁
  have hpz : z ∈ shiftS (tOddSet u1) b := by
    simpa only [copies, pieceSet, altEvenDp_length, if_neg (show ¬ j < 4 by omega), b] using hz₂
  obtain ⟨ma, mb⟩ := AltCorrectedGlueEven.altEven_mixed w u1 u2 hw hP hQ a ha b hb z hqz hpz
  have hma : z ∈ pieceSet (altEvenDp w) (altEvenR w) (marksEven u2) (marksOdd u1) i := by
    simpa [pieceSet, hia, a] using ma
  have hmb : z ∈ pieceSet (altEvenDp w) (altEvenR w) (marksEven u2) (marksOdd u1) j := by
    simpa only [pieceSet, altEvenDp_length, if_neg (show ¬ j < 4 by omega), b] using mb
  rw [pieceSet_perm w _ _ i hi₆] at hma
  rw [pieceSet_perm w _ _ j hj₂] at hmb
  have hi' : evenCopyIdx i < 4 := by
    have := (evenCopyIdx_flag i hi₆).2
    omega
  have hj' : 4 ≤ evenCopyIdx j := (evenCopyIdx_flag j hj₂).1 hj₁
  have hlt₁ : evenCopyIdx i < (altEvenD w).length + (altEvenR w).length :=
    evenCopyIdx_lt i hi₆
  have hlt₂ : evenCopyIdx j < (altEvenD w).length + (altEvenR w).length :=
    evenCopyIdx_lt j hj₂
  have hflag : pieceFlag (altEvenD w) (evenCopyIdx i) ≠
      pieceFlag (altEvenD w) (evenCopyIdx j) := by
    simp [pieceFlag, show (altEvenD w).length = 4 from rfl,
      show ¬ 4 ≤ evenCopyIdx i by omega, hj']
  exact hA.1 _ _ hlt₁ hlt₂ hflag z hma hmb

/-- The two doubled pairs agree on the full overlaps, with the same closed
path constants. -/
theorem doubled_fields_agree (w u1 u2 : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ)
    (h : EvenAgreement w u1 u2 P Q κ) :
    (∀ z ∈ copies w u1 u2 0, z ∈ copies w u1 u2 3 →
      keptField w P Q κ 0 z = keptField w P Q κ 3 z) ∧
    (∀ z ∈ copies w u1 u2 1, z ∈ copies w u1 u2 2 →
      keptField w P Q κ 1 z = keptField w P Q κ 2 z) := by
  constructor
  · intro z hz₀ hz₃
    rw [copies, pieceSet_perm w _ _ 0 (by decide)] at hz₀
    rw [copies, pieceSet_perm w _ _ 3 (by decide)] at hz₃
    exact h.2 0 1 (by simp [altEvenD, altEvenR]) (by simp [altEvenD, altEvenR])
      (by decide) (by simp [pieceFlag, altEvenD]) (by simp [dblEven]) z hz₀ hz₃
  · intro z hz₁ hz₂
    rw [copies, pieceSet_perm w _ _ 1 (by decide)] at hz₁
    rw [copies, pieceSet_perm w _ _ 2 (by decide)] at hz₂
    exact h.2 2 3 (by simp [altEvenD, altEvenR]) (by simp [altEvenD, altEvenR])
      (by decide) (by simp [pieceFlag, altEvenD]) (by simp [dblEven]) z hz₁ hz₂


/-- The required domains are compatible once their three remaining
same-register comparisons and the two disjoint pairs have been shown. -/
theorem required_fields_agree (w u1 u2 : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ)
    (hw : ¬ IsBase w) (hP : (stateAt w).tOdd = oddTile u1)
    (hQ : (stateAt w).tEven = evenTile u2) (hA : EvenAgreement w u1 u2 P Q κ)
    (K : ℕ → Finset Site) (hsub : ∀ i < 6, ∀ z ∈ K i, z ∈ copies w u1 u2 i)
    (h01 : ∀ z ∈ K 0, z ∈ K 1 → keptField w P Q κ 0 z = keptField w P Q κ 1 z)
    (h02 : ∀ z ∈ K 0, z ∈ K 2 → keptField w P Q κ 0 z = keptField w P Q κ 2 z)
    (h23 : ∀ z ∈ K 2, z ∈ K 3 → keptField w P Q κ 2 z = keptField w P Q κ 3 z)
    (h13 : Disjoint (K 1) (K 3)) (h45 : Disjoint (K 4) (K 5)) :
    ∀ i j : Fin 6, ∀ z ∈ K i, z ∈ K j → keptField w P Q κ i z = keptField w P Q κ j z := by
  obtain ⟨h03, h12⟩ := doubled_fields_agree w u1 u2 P Q κ hA
  have ordered (i j : ℕ) (hj : j < 6) (hij : i < j) (z : Site)
      (hzi : z ∈ K i) (hzj : z ∈ K j) :
      keptField w P Q κ i z = keptField w P Q κ j z := by
    have hi : i < 6 := by omega
    by_cases hcases : i < 4 ∧ 4 ≤ j
    · exact mixed_fields_agree w u1 u2 P Q κ hw hP hQ hA i j
        hcases.1 hcases.2 hj z (hsub i hi z hzi) (hsub j hj z hzj)
    interval_cases i <;> interval_cases j <;>
      first
      | omega
      | exact h01 z hzi hzj
      | exact h02 z hzi hzj
      | exact h03 z (hsub 0 (by decide) z hzi) (hsub 3 (by decide) z hzj)
      | exact h12 z (hsub 1 (by decide) z hzi) (hsub 2 (by decide) z hzj)
      | exact h23 z hzi hzj
      | exact False.elim (Finset.disjoint_left.mp h13 hzi hzj)
      | exact False.elim (Finset.disjoint_left.mp h45 hzi hzj)
  intro i j z hzi hzj
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
  · exact ordered i j j.isLt hij z hzi hzj
  · rw [hij]
  · exact (ordered j i i.isLt hij z hzj hzi).symm


/-- The finite domain of an untrimmed copy, in the same order as its field. -/
def fullDomains (w : Word) (P Q : PartialOdometer) (i : Fin 6) : Finset Site :=
  (keptParent P Q i).dom.image (· + keptOffset w i)

/-- Full finite copy membership is the existing six-copy geometry. -/
theorem mem_fullDomains (w u1 u2 : Word) (P Q : PartialOdometer)
    (hp : P.dom = oddTile u1) (hq : Q.dom = evenTile u2) (i : Fin 6) (z : Site) :
    z ∈ fullDomains w P Q i ↔ z ∈ copies w u1 u2 i := by
  have hi := i.isLt
  obtain ⟨i, hi'⟩ := i
  change i < 6 at hi
  interval_cases i <;>
    simp [fullDomains, copies, keptOffset, keptParent, WeakAltCoherentHalfTurn.placedOffset,
      WeakAltCoherentHalfTurn.placedParent, hp, hq, pieceSet, altEvenDp, altEvenD, altEvenR,
      evenCopyIdx, shiftS, tEvenSet, tOddSet]

/-- The union of the exact full copy domains is the normalized alternate tile. -/
theorem fullDomains_union (w u1 u2 : Word) (P Q : PartialOdometer)
    (hp : P.dom = oddTile u1) (hq : Q.dom = evenTile u2)
    (hw : ¬ IsBase w) (hc : w.getLast? = some Digit.three)
    (hP : (stateAt w).tOdd = oddTile u1) (hQ : (stateAt w).tEven = evenTile u2) :
    Finset.univ.biUnion (fullDomains w P Q) = altEvenTile paperAltBaseTiles w := by
  ext z
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    have hx := (mem_fullDomains w u1 u2 P Q hp hq i z).1 hi
    exact kept_sub_even w u1 u2 hc hw hP hQ i i.isLt z
      ((copies6_even w u1 u2 i i.isLt).symm ▸ hx)
  · intro hz
    rcases (AltCorrectedGlueEven.altEven_cover w u1 u2 hc hw hP hQ z).1 hz with
      ⟨a, ha, hza⟩ | ⟨b, hb, hzb⟩
    · have ha' := (mem_altEvenDp_iff w a).2 ha
      obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.1 ha'
      have hii : i < 6 := by rw [altEvenDp_length] at hi; omega
      refine ⟨⟨i, hii⟩, (mem_fullDomains w u1 u2 P Q hp hq ⟨i, hii⟩ z).2 ?_⟩
      change z ∈ pieceSet (altEvenDp w) (altEvenR w) (tEvenSet u2) (tOddSet u1) i
      rw [pieceSet, if_pos hi, List.getD_eq_getElem _ _ hi, hia]
      exact hza
    · obtain ⟨j, hj, hjb⟩ := List.mem_iff_getElem.1 hb
      have hj₂ : j < 2 := hj
      have hj₆ : j + 4 < 6 := by omega
      refine ⟨⟨j + 4, hj₆⟩, (mem_fullDomains w u1 u2 P Q hp hq ⟨j + 4, hj₆⟩ z).2 ?_⟩
      change z ∈ pieceSet (altEvenDp w) (altEvenR w) (tEvenSet u2) (tOddSet u1) (j + 4)
      rw [pieceSet, altEvenDp_length, if_neg (by omega : ¬ j + 4 < 4), Nat.add_sub_cancel,
        List.getD_eq_getElem _ _ hj, hjb]
      exact hzb

end FLatticePaper.Tiles.WeakAltSelection
