import FLatticePaper.Tiles.WeakAltRotatedSideSites
import FLatticePaper.Tiles.SiteVertLink
import FLatticePaper.Tiles.SiteVertWord
import FLatticePaper.Tiles.ClosedPathTriOdd

/-! # Rotation of standard marked sides in both parities

The reversed-complement cursor gives one word cover for both standard parities. -/

namespace FLatticePaper.Tiles.WeakAltTwoParityMarkRotation

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.WeakAltRotatedSideSites FLatticePaper.Tiles.SiteStrings
open FLatticePaper.Tiles.SiteInduction FLatticePaper.Tiles.SiteFwdLink
open FLatticePaper.Tiles.SiteVertLink FLatticePaper.Tiles.SiteVertWord
open FLatticePaper.Tiles.SiteMarksCursor FLatticePaper.Tiles.CeilWords
open FLatticePaper.Tiles.Standard (swapW oddTile evenTile)
open FLatticePaper.Tiles.StandardClause (fracOdd fracEven)

/-- The reversed complemented word has the complementary letter at the matching horizontal index. -/
theorem reverse_complement_letter (h : BinaryWord) (k : ℕ) (hk : k < h.length) :
    ((h.map swapLetter).reverse).getD k Letter.p = swapLetter (h.getD (h.length - 1 - k) Letter.p) := by
  rw [ClosedPathTriOdd.getD_reverse_eq (h.map swapLetter) k (by simpa using hk)]
  have hj : h.length - 1 - k < h.length := by omega
  rw [show (h.map swapLetter).length - 1 - k = h.length - 1 - k by simp]
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj]
  simp

/-- A regular square offset is accepted by a `q` tile, whether or not it is enlarged. -/
theorem q_offset_of_regular (h : BinaryWord) (j : ℕ) (hq : h.getD j Letter.p = Letter.q) (b : Site)
    (hx0 : 0 ≤ b.1) (hx1 : b.1 ≤ 1) (hy0 : 0 ≤ b.2) (hy1 : b.2 ≤ 1) :
    FwdOffset h j b := by
  by_cases hprev : j ≠ 0 ∧ h.getD (j - 1) Letter.p = Letter.q
  · exact Or.inr (Or.inr ⟨hq, hprev.1, hprev.2, Or.inl ⟨hx0, hx1, hy0, hy1⟩⟩)
  · exact Or.inr (Or.inl ⟨hq, hprev, hx0, hx1, hy0, hy1⟩)

/-- The horizontal tip of a `q` following `q` is in the enlarged tile. -/
theorem q_offset_of_lower_tip (h : BinaryWord) (j : ℕ)
    (hq : h.getD j Letter.p = Letter.q) (hj : j ≠ 0)
    (hprev : h.getD (j - 1) Letter.p = Letter.q) : FwdOffset h j (1, -1) :=
  Or.inr (Or.inr ⟨hq, hj, hprev, Or.inr (Or.inr rfl)⟩)

/-- The indexed forward-site characterization, with the first letter exposed as a hypothesis. -/
theorem forward_site_of_index (h t : BinaryWord) (hh : h = Letter.q :: t) (j : ℕ) (hj : j < h.length)
    (b : Site) (hb : FwdOffset h j b) :
    ((2 * (j : ℤ) + 1 - qPrefix h (j + 1) + b.1,
      qPrefix h (j + 1) - 1 + b.2) : Site) ∈ stringSites false false h := by
  subst h
  exact (stringSites_fwd_iff_cons t _).2 ⟨j, hj, b, hb, rfl⟩

/-- The rotated vertical offset is covered by the horizontal tile at `j` or its successor. -/
theorem forward_rotated_offset (h t : BinaryWord) (hh : h = Letter.q :: t)
    (hlast : h.getLast? = some Letter.p) (j : ℕ) (hj : j < h.length) (b : Site)
    (hb0 : 0 ≤ b.1 ∧ b.1 ≤ 1)
    (hbp : h.getD j Letter.p = Letter.p → 0 ≤ b.2 ∧ b.2 ≤ 1)
    (hbq : h.getD j Letter.p = Letter.q → 0 ≤ b.2 ∧ b.2 ≤ 2) :
    ((2 * (j : ℤ) + 1 - qPrefix h (j + 1), qPrefix h (j + 1) - 1) : Site) +
      ((1 + (qPrefix h (j + 1) - qPrefix h j) - b.2, b.1) : Site) ∈ stringSites false false h := by
  have hstep := qPrefix_succ h j hj
  rw [← List.getD_eq_getElem h Letter.p hj] at hstep
  change qPrefix h (j + 1) = qPrefix h j + (if h.getD j Letter.p = Letter.q then 1 else 0) at hstep
  cases hletter : h.getD j Letter.p with
  | p =>
    have hb := hbp hletter
    rw [hletter] at hstep
    simp only [reduceCtorEq, if_false, add_zero] at hstep
    have hoff : FwdOffset h j (1 - b.2, b.1) := by
      left
      refine ⟨hletter, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
    have hm := forward_site_of_index h t hh j hj (1 - b.2, b.1) hoff
    have he : ((2 * (j : ℤ) + 1 - qPrefix h (j + 1), qPrefix h (j + 1) - 1) : Site) +
        ((1 + (qPrefix h (j + 1) - qPrefix h j) - b.2, b.1) : Site) =
        ((2 * (j : ℤ) + 1 - qPrefix h (j + 1) + (1 - b.2), qPrefix h (j + 1) - 1 + b.1) : Site) := by
      ext <;> simp
      all_goals linarith
    rw [he]
    exact hm
  | q =>
    have hb := hbq hletter
    rw [hletter] at hstep
    simp only [if_true] at hstep
    by_cases hz : b.2 = 0
    · have hj1 := q_has_successor h hlast j hj hletter
      have hstep' := qPrefix_succ h (j + 1) hj1
      rw [← List.getD_eq_getElem h Letter.p hj1] at hstep'
      change qPrefix h (j + 1 + 1) = qPrefix h (j + 1) +
        (if h.getD (j + 1) Letter.p = Letter.q then 1 else 0) at hstep'
      cases hnext : h.getD (j + 1) Letter.p with
      | p =>
        rw [hnext] at hstep'
        simp only [reduceCtorEq, if_false, add_zero] at hstep'
        have hoff : FwdOffset h (j + 1) (0, b.1) := by
          left
          refine ⟨hnext, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
        have hm := forward_site_of_index h t hh (j + 1) hj1 (0, b.1) hoff
        have he : ((2 * (j : ℤ) + 1 - qPrefix h (j + 1), qPrefix h (j + 1) - 1) : Site) +
            ((1 + (qPrefix h (j + 1) - qPrefix h j) - b.2, b.1) : Site) =
            ((2 * ((j + 1 : ℕ) : ℤ) + 1 - qPrefix h (j + 1 + 1) + 0,
              qPrefix h (j + 1 + 1) - 1 + b.1) : Site) := by
          ext <;> simp <;> linarith
        rw [he]
        exact hm
      | q =>
        rw [hnext] at hstep'
        simp only [if_true] at hstep'
        have hprev : h.getD (j + 1 - 1) Letter.p = Letter.q := by simpa using hletter
        have hjne : j + 1 ≠ 0 := by omega
        by_cases hb1 : b.1 = 0
        · have hoff := q_offset_of_lower_tip h (j + 1) hnext hjne hprev
          have hm := forward_site_of_index h t hh (j + 1) hj1 (1, -1) hoff
          have he : ((2 * (j : ℤ) + 1 - qPrefix h (j + 1), qPrefix h (j + 1) - 1) : Site) +
              ((1 + (qPrefix h (j + 1) - qPrefix h j) - b.2, b.1) : Site) =
              ((2 * ((j + 1 : ℕ) : ℤ) + 1 - qPrefix h (j + 1 + 1) + 1,
                qPrefix h (j + 1 + 1) - 1 + (-1)) : Site) := by
            ext <;> simp <;> linarith
          rw [he]
          exact hm
        · have hb1' : b.1 = 1 := by omega
          have hoff := q_offset_of_regular h (j + 1) hnext (1, 0) (by decide) (by decide) (by decide) (by decide)
          have hm := forward_site_of_index h t hh (j + 1) hj1 (1, 0) hoff
          have he : ((2 * (j : ℤ) + 1 - qPrefix h (j + 1), qPrefix h (j + 1) - 1) : Site) +
              ((1 + (qPrefix h (j + 1) - qPrefix h j) - b.2, b.1) : Site) =
              ((2 * ((j + 1 : ℕ) : ℤ) + 1 - qPrefix h (j + 1 + 1) + 1,
                qPrefix h (j + 1 + 1) - 1 + 0) : Site) := by
            ext <;> simp <;> linarith
          rw [he]
          exact hm
    · have hoff : FwdOffset h j (2 - b.2, b.1) :=
        q_offset_of_regular h j hletter (2 - b.2, b.1) (by simp; omega) (by simp; omega)
          (by simp; omega) (by simp; omega)
      have hm := forward_site_of_index h t hh j hj (2 - b.2, b.1) hoff
      have he : ((2 * (j : ℤ) + 1 - qPrefix h (j + 1), qPrefix h (j + 1) - 1) : Site) +
          ((1 + (qPrefix h (j + 1) - qPrefix h j) - b.2, b.1) : Site) =
          ((2 * (j : ℤ) + 1 - qPrefix h (j + 1) + (2 - b.2), qPrefix h (j + 1) - 1 + b.1) : Site) := by
        ext <;> simp
        all_goals linarith
      rw [he]
      exact hm

/-- The sum of the horizontal tile steps, in terms of the two letter counts. -/
theorem sum_horizontal_steps (h : BinaryWord) :
    (h.map hOffset).sum = ((2 * (h.count Letter.p : ℤ) + (h.count Letter.q : ℤ)),
      (h.count Letter.q : ℤ)) := by
  induction h with
  | nil => simp [← Prod.mk_zero_zero]
  | cons a h ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases a <;> ext <;> simp [hOffset] <;> omega

/-- The horizontal chart has its exact cursor total when the word starts with `q`. -/
theorem word_chart_total (h t : BinaryWord) (hh : h = Letter.q :: t) :
    lastPosOf (hStringAt h 0) + ((1 : ℤ), (0 : ℤ)) =
      ((2 * (h.length : ℤ) - (h.count Letter.q : ℤ), (h.count Letter.q : ℤ)) : Site) -
        ((0 : ℤ), (1 : ℤ)) := by
  subst h
  rw [ClosedPathCorners.hFwd_lastPos _ _ (by simp)]
  simp only [List.tail_cons, zero_add, sum_horizontal_steps]
  have hl := StdCornerAnchors.stdLen_eq_counts t
  ext <;> simp
  all_goals omega

/-- The reversed letter-swapped word starts with `q` when the original word ends with `p`. -/
theorem reverse_complement_head (h : BinaryWord) (hlast : h.getLast? = some Letter.p) :
    ((h.map swapLetter).reverse).head? = some Letter.q := by
  rw [List.head?_reverse, List.getLast?_map, hlast]
  rfl

/-- A horizontal word beginning with `q` and ending with `p` has the reversed vertical word cover. -/
theorem reverse_vertical_word_cover (h : BinaryWord)
    (hhead : h.head? = some Letter.q) (hlast : h.getLast? = some Letter.p) : ReverseVerticalWordCover h := by
  let v : BinaryWord := (h.map swapLetter).reverse
  obtain ⟨t, hh⟩ : ∃ t, h = Letter.q :: t := by
    cases he : h with
    | nil => simp [he] at hhead
    | cons a t =>
      have ha : a = Letter.q := by simpa [he] using hhead
      subst a
      exact ⟨t, rfl⟩
  have hvhead : v.head? = some Letter.q := by
    simpa [v] using reverse_complement_head h hlast
  obtain ⟨s, hs⟩ : ∃ s, v = Letter.q :: s := by
    cases hv : v with
    | nil => simp [hv] at hvhead
    | cons a s =>
      have ha : a = Letter.q := by simpa [hv] using hvhead
      subst a
      exact ⟨s, rfl⟩
  have hvlen : v.length = h.length := by simp [v]
  have hchart := word_chart_total h t hh
  intro x hx
  have hx' : x ∈ (stringSites true true v).map
      (fun z => (z.1 + ((0 : Site).1) - 1, z.2 + ((0 : Site).2) - 1)) :=
    (StdPseudoAnchoredSets.placed_vRevStringAt_iff v x).1 hx
  obtain ⟨z, hz, hzx⟩ := List.mem_map.1 hx'
  have hz' : z ∈ stringSites true true (Letter.q :: s) := by simpa [hs] using hz
  obtain ⟨k, hk, b, hb, hcoord⟩ := (stringSites_vert_iff_cons s z).1 hz'
  have hkV : k < v.length := by simpa [hs] using hk
  have hkH : k < h.length := by simpa [hvlen] using hkV
  let j : ℕ := h.length - 1 - k
  have hj : j < h.length := by dsimp [j]; omega
  have hjk : k + j + 1 = h.length := by dsimp [j]; omega
  have hjkZ : (k : ℤ) + (j : ℤ) + 1 = (h.length : ℤ) := by exact_mod_cast hjk
  have hsub0 : h.length - k = j + 1 := by dsimp [j]; omega
  have hsub1 : h.length - (k + 1) = j := by dsimp [j]; omega
  have hp0 := qPrefix_rev_comp h k (by omega)
  have hp1 := qPrefix_rev_comp h (k + 1) (by omega)
  rw [hsub0] at hp0
  rw [hsub1] at hp1
  have hprefix0 : qPrefix v k = (k : ℤ) - (h.count Letter.q : ℤ) + qPrefix h (j + 1) := by
    simpa [v] using hp0
  have hprefix1 : qPrefix v (k + 1) = (k : ℤ) + 1 - (h.count Letter.q : ℤ) + qPrefix h j := by
    simpa [v] using hp1
  have hletter : v.getD k Letter.p = swapLetter (h.getD j Letter.p) := by
    simpa [v, j] using reverse_complement_letter h k hkH
  have hbV : VertOffset v k b := by simpa [hs] using hb
  have hb0 : 0 ≤ b.1 ∧ b.1 ≤ 1 := by
    rcases hbV with ⟨_, h0, h1, _, _⟩ | ⟨_, h0, h1, _, _⟩ <;> exact ⟨h0, h1⟩
  have hbp : h.getD j Letter.p = Letter.p → 0 ≤ b.2 ∧ b.2 ≤ 1 := by
    intro hp
    have hvq : v.getD k Letter.p = Letter.q := by
      rw [hp] at hletter
      exact hletter
    rcases hbV with ⟨hvp, _, _, h0, h1⟩ | ⟨_, _, _, h0, h1⟩
    · rw [hvq] at hvp
      cases hvp
    · exact ⟨h0, h1⟩
  have hbq : h.getD j Letter.p = Letter.q → 0 ≤ b.2 ∧ b.2 ≤ 2 := by
    intro hq
    have hvp : v.getD k Letter.p = Letter.p := by
      rw [hq] at hletter
      exact hletter
    rcases hbV with ⟨_, _, _, h0, h1⟩ | ⟨hvq, _, _, h0, h1⟩
    · exact ⟨h0, h1⟩
    · rw [hvp] at hvq
      cases hvq
  have hxcoord : x = ((-(k : ℤ) + qPrefix v k + b.1,
      (k : ℤ) + qPrefix v (k + 1) + b.2 - 1) : Site) := by
    rw [← hzx, hcoord]
    rw [← hs]
    ext <;> simp
    all_goals ring
  have hphys : mulI x + lastPosOf (hStringAt h 0) + ((1 : ℤ), (0 : ℤ)) =
      ((2 * (j : ℤ) + 1 - qPrefix h (j + 1), qPrefix h (j + 1) - 1) : Site) +
        ((1 + (qPrefix h (j + 1) - qPrefix h j) - b.2, b.1) : Site) := by
    rw [add_assoc, hchart, hxcoord]
    simpa [sub_eq_add_neg, add_assoc] using
      rotated_cursor (h.length : ℤ) (h.count Letter.q : ℤ) (k : ℤ) (j : ℤ)
        (qPrefix v k) (qPrefix v (k + 1)) (qPrefix h j) (qPrefix h (j + 1)) b hjkZ hprefix0 hprefix1
  have hmem := forward_rotated_offset h t hh hlast j hj b hb0 hbp hbq
  apply (StdPseudoAnchoredSets.placed_hStringAt_iff h _).2
  rw [hphys]
  exact hmem

/-- Both standard horizontal words satisfy the same word-cover theorem. -/
theorem standard_reverse_vertical_word_cover (u : Word) (par : Bool) :
    ReverseVerticalWordCover (hWordOf u par) :=
  reverse_vertical_word_cover (hWordOf u par) (hWordOf_head_last u par).1 (hWordOf_head_last u par).2

/-- The swapped even vertical word is the complemented odd horizontal word. -/
theorem odd_reverse_vertical_word (u : Word) :
    (vWordOf (swapW u) true).reverse = ((hWordOf u false).map swapLetter).reverse := by
  simp [vWordOf, hWordOf, StandardHalfTurn.swapW_swapW]

/-- The chart from the swapped even register to the odd standard register. -/
def oddRegisterTurn (u : Word) (x : Site) : Site :=
  mulI x + texV1Odd (fracOdd u) - ((0 : ℤ), (1 : ℤ))

/-- The odd chart uses the actual first horizontal-string endpoint. -/
theorem oddRegisterTurn_eq_lastPos (u : Word) (x : Site) :
    oddRegisterTurn u x = mulI x + lastPosOf (hStringAt (hWordOf u false) 0) + ((1 : ℤ), (0 : ℤ)) := by
  change oddRegisterTurn u x = mulI x + lastPosOf (hStringAt (hWordOf u false) (0, 0)) + ((1 : ℤ), (0 : ℤ))
  rw [StdCornerAnchors.stdAnchorX_odd]
  unfold oddRegisterTurn
  abel

/-- Reversed vertical sites of the swapped even register rotate into the odd forward horizontal string. -/
theorem odd_reverse_vertical_rotates_to_forward_horizontal (u : Word) :
    ∀ x ∈ placedSites (vRevStringAt (vWordOf (swapW u) true).reverse 0),
      oddRegisterTurn u x ∈ placedSites (hStringAt (hWordOf u false) 0) := by
  intro x hx
  rw [odd_reverse_vertical_word] at hx
  rw [oddRegisterTurn_eq_lastPos]
  exact standard_reverse_vertical_word_cover u false x hx

/-- The quarter-turn of the actual swapped odd first vector is the original even second vector. -/
theorem rotated_odd_first_vector (u : Word) :
    mulI (texV1Odd (fracOdd (swapW u))) = texV2 (fracEven u) := by
  have hpar : ((fracEven u).num + (fracEven u).den) % 2 = 0 :=
    (parentsAt_valid u).current_even_parity
  have hrot : fracOdd (swapW u) = (fracEven u).rotate := by
    change (parentsAt (swapW u)).current .odd = ((parentsAt u).current .even).rotate
    rw [Standard.parentsAt_swapW]
    exact ((parentsAt_valid u).rotate_current_even).symm
  rw [hrot, Fraction.rotate_of_even hpar]
  ext <;> simp [mulI, texV1Odd, texV2] <;> omega

/-- Composing the actual even and odd standard-register charts gives the even half-turn. -/
theorem registerTurn_comp_odd (u : Word) (x : Site) :
    registerTurn u (oddRegisterTurn (swapW u) x) = halfTurnCentre (evenTile u) - x := by
  rw [StdHalfTurnCentre.stdCentre_even, ← rotated_odd_first_vector u]
  unfold registerTurn oddRegisterTurn
  ext <;> simp [mulI] <;> ring

/-- The pullback to the even chart of the odd forward horizontal sites. -/
def expandedRight (u : Word) : Set Site :=
  {y | ∃ x ∈ placedSites (hStringAt (hWordOf (swapW u) false) 0), registerTurn u x = y}

/-- The pullback to the even chart of the odd reversed horizontal sites. -/
def expandedLeft (u : Word) : Set Site :=
  {y | ∃ x ∈ placedSites (hRevStringAt (hWordOf (swapW u) false).reverse
      (lastPosOf (vRevStringAt (vWordOf (swapW u) false).reverse 0))), registerTurn u x = y}

/-- The ordinary even right vertical sites belong to the pulled-back odd forward horizontal sites. -/
theorem even_forward_vertical_subset_expandedRight (u : Word) :
    ∀ y ∈ placedSites (vStringAt (vWordOf u true) (lastPosOf (hStringAt (hWordOf u true) 0))),
      y ∈ expandedRight u := by
  intro y hy
  let z := halfTurnCentre (evenTile u) - y
  have hz : z ∈ placedSites (vRevStringAt (vWordOf u true).reverse 0) :=
    (ReflectedCoverConverse.vFwd_halfTurn_even u y).1 hy
  have hz' : z ∈ placedSites (vRevStringAt (vWordOf (swapW (swapW u)) true).reverse 0) := by
    simpa [StandardHalfTurn.swapW_swapW] using hz
  refine ⟨oddRegisterTurn (swapW u) z, odd_reverse_vertical_rotates_to_forward_horizontal (swapW u) z hz', ?_⟩
  rw [registerTurn_comp_odd]
  dsimp [z]
  abel

/-- The ordinary even reversed vertical sites belong to the pulled-back odd reversed horizontal sites. -/
theorem even_reverse_vertical_subset_expandedLeft (u : Word) :
    ∀ y ∈ placedSites (vRevStringAt (vWordOf u true).reverse 0), y ∈ expandedLeft u := by
  intro y hy
  have hy' : y ∈ placedSites (vRevStringAt (vWordOf (swapW (swapW u)) true).reverse 0) := by
    simpa [StandardHalfTurn.swapW_swapW] using hy
  let x := oddRegisterTurn (swapW u) y
  have hx : x ∈ placedSites (hStringAt (hWordOf (swapW u) false) 0) :=
    odd_reverse_vertical_rotates_to_forward_horizontal (swapW u) y hy'
  refine ⟨halfTurnCentre (oddTile (swapW u)) - x, ?_, ?_⟩
  · apply (ReflectedCoverConverse.hRev_halfTurn_odd (swapW u) _).2
    change x ∈ placedSites (hStringAt (hWordOf (swapW u) false) (0, 0)) at hx
    simpa only [sub_sub_cancel] using hx
  · rw [registerTurn_halfTurn]
    change halfTurnCentre (evenTile u) - registerTurn u (oddRegisterTurn (swapW u) y) = y
    rw [registerTurn_comp_odd]
    abel


/-- Reversed vertical sites of the swapped odd register rotate into the even forward horizontal string. -/
theorem even_reverse_vertical_rotates_to_forward_horizontal (u : Word) :
    ∀ x ∈ placedSites (vRevStringAt (vWordOf (swapW u) false).reverse 0),
      registerTurn u x ∈ placedSites (hStringAt (hWordOf u true) 0) :=
  reverse_vertical_of_word_cover u (standard_reverse_vertical_word_cover u true)

/-- Rotation by the odd chart conjugates the two standard half-turns. -/
theorem oddRegisterTurn_halfTurn (u : Word) (x : Site) :
    oddRegisterTurn u (halfTurnCentre (evenTile (swapW u)) - x) =
      halfTurnCentre (oddTile u) - oddRegisterTurn u x := by
  have hpar : ((fracOdd u).num + (fracOdd u).den) % 2 = 1 :=
    (parentsAt_valid u).current_odd_parity
  have hrot : fracEven (swapW u) = (fracOdd u).rotate := by
    change (parentsAt (swapW u)).current .even = ((parentsAt u).current .odd).rotate
    rw [Standard.parentsAt_swapW]
    exact ((parentsAt_valid u).rotate_current_odd).symm
  rw [StdHalfTurnCentre.stdCentre_even, StdHalfTurnCentre.stdCentre_odd, hrot, Fraction.rotate_of_odd hpar]
  unfold oddRegisterTurn
  ext <;> simp [mulI, texV1Even, texV1Odd, texV2] <;> ring

/-- Forward vertical sites of the swapped even register rotate into the odd reversed horizontal string. -/
theorem odd_forward_vertical_rotates_to_reverse_horizontal (u : Word) :
    ∀ x ∈ placedSites (vStringAt (vWordOf (swapW u) true)
      (lastPosOf (hStringAt (hWordOf (swapW u) true) 0))),
      oddRegisterTurn u x ∈ placedSites (hRevStringAt (hWordOf u false).reverse
        (lastPosOf (vRevStringAt (vWordOf u false).reverse 0))) := by
  intro x hx
  have hx' := (ReflectedCoverConverse.vFwd_halfTurn_even (swapW u) x).1 hx
  have hy := odd_reverse_vertical_rotates_to_forward_horizontal u
    (halfTurnCentre (evenTile (swapW u)) - x) hx'
  rw [oddRegisterTurn_halfTurn] at hy
  exact (ReflectedCoverConverse.hRev_halfTurn_odd u (oddRegisterTurn u x)).2 hy

/-- Forward vertical sites of the swapped odd register rotate into the even reversed horizontal string. -/
theorem even_forward_vertical_rotates_to_reverse_horizontal (u : Word) :
    ∀ x ∈ placedSites (vStringAt (vWordOf (swapW u) false)
      (lastPosOf (hStringAt (hWordOf (swapW u) false) 0))),
      registerTurn u x ∈ placedSites (hRevStringAt (hWordOf u true).reverse
        (lastPosOf (vRevStringAt (vWordOf u true).reverse 0))) :=
  forward_vertical_of_reverse_vertical u (even_reverse_vertical_rotates_to_forward_horizontal u)

end FLatticePaper.Tiles.WeakAltTwoParityMarkRotation
