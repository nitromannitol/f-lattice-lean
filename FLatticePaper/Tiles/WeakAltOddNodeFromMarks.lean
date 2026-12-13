import FLatticePaper.Tiles.WeakAltOddShiftedTransport
import FLatticePaper.Tiles.WeakAltOddShiftedDoublings
import FLatticePaper.Tiles.WeakAltOddGlue
import FLatticePaper.Tiles.AltCorrectedNodeOdd

/-! # The corrected odd alternate node from its marked values

The two shifted pieces and the two plain pieces use one rotated field and one
ordinary-order vector of constants. -/

namespace FLatticePaper.Tiles.WeakAltOddNodeFromMarks

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction
open JointFamily JointInduction JointFamilyPaper ClosedPathAlt ChildGlue
open SurgicalWeak SurgicalAlt SurgicalDict
open Standard (IsBase oddTile evenTile stateAt swapW)
open SurgicalAltTiles (altOddTile)
open PaperAltBase (paperAltBaseTiles)
open SiteStrings (hWordOf vWordOf)
open AltCorrectedGlueOdd AltCorrectedNodeOdd
open WeakAltEvenShiftedDoublings WeakAltOddShiftedDoublings
open WeakAltOddSelectedRespects WeakAltOddShiftedTransport
open WeakAltOddRotationRespects WeakAltOddGlue WeakAltSelectedGlue
open WeakAltSelectedRespects

/-- The complete six-copy domain, in the ordinary order of the odd child. -/
def OddFullGeometry (w : Word) (child P Q : PartialOdometer) : Prop :=
  ∀ x, x ∈ child.dom ↔
    (∃ a ∈ altOddD w, x - a ∈ P.dom) ∨
    (∃ b ∈ altOddR w, x - b ∈ Q.dom)

/-- A plain copy with its specified ordinary-order constant. -/
def PlainAtConstant (child parent : PartialOdometer) (off a : Site) (b : ℤ) : Prop :=
  parent.dom.image (· + off) ⊆ child.dom ∧
    ∀ x ∈ parent.dom.image (· + off),
      child.val x = parent.val (x - off) + dotS a x + b

/-- A plain copy at a specified constant is a placed piece. -/
theorem plainAtConstant_placed (child parent : PartialOdometer) (off a : Site) (b : ℤ)
    (h : PlainAtConstant child parent off a b) : PlacedPiece child parent off a :=
  ⟨b, h.1, h.2⟩

/-- The actual odd alternate domain and its full standard-parent geometry,
with the two shifted doublings and the two plain even-parent copies. -/
def PaperCorrectedOddNode (w u : Word) (child P Q : PartialOdometer) (κ : ℕ → ℤ) : Prop :=
  child.dom = altOddTile paperAltBaseTiles w ∧
  OddFullGeometry w child P Q ∧
  OddShiftedDoublings w u child P κ ∧
  PlainAtConstant child Q (oddOffset w 4) ((altOddAff w).getD 4 0) (κ 4) ∧
  PlainAtConstant child Q (oddOffset w 5) ((altOddAff w).getD 5 0) (κ 5) ∧
  altTypeOf w = some Digit.two ∧
  altQ1Coeff (phase w == 1) Digit.two = none

/-- The corrected two branch has no alternate parent piece. -/
theorem final_two_parent_omitted (w : Word) :
    altQ1Coeff (phase w == 1) Digit.two = none := by
  rfl

/-- The odd-parent formula in local coordinates at an ordinary copy. -/
theorem odd_copy_value (w : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ)
    (j : ℕ) (hj : j < 4) (z : Site) :
    oddField w P Q κ j (z + oddOffset w j) =
      P.val z + dotS ((altOddAff w).getD j 0) (z + oddOffset w j) + κ j := by
  simp [oddField, placedAltOdd, oddOffset, hj, dotS, ClosedPathSum.dot2]

/-- The even-parent formula in local coordinates at a plain copy. -/
theorem even_copy_value (w : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ)
    (j : ℕ) (hj : 4 ≤ j) (z : Site) :
    oddField w P Q κ j (z + oddOffset w j) =
      Q.val z + dotS ((altOddAff w).getD j 0) (z + oddOffset w j) + κ j := by
  simp [oddField, placedAltOdd, oddOffset, show ¬ j < 4 by omega,
    dotS, ClosedPathSum.dot2]

/-- The actual rotated child has precisely the six full standard-parent copies. -/
theorem odd_full_geometry (f : Word → JSlice) (v u1 u2 : Word)
    (hg : GoodBelow paperJointData f (v ++ [Digit.three]).length)
    (hw : ¬ IsBase (v ++ [Digit.three]))
    (hr : regsAt (v ++ [Digit.three]) = (some u1, some u2))
    (o : PartialOdometer) :
    OddFullGeometry (swapW (v ++ [Digit.three])) (oddPullback (v ++ [Digit.three]) o)
      (f (swapW u2)).tOdd (f (swapW u1)).tEven := by
  let w := v ++ [Digit.three]
  have hl1 : u1.length < w.length := regsAt_lt w u1 (Or.inl (by rw [hr]))
  have hl2 : u2.length < w.length := regsAt_lt w u2 (Or.inr (by rw [hr]))
  have hs1 : (swapW u1).length < w.length := by simpa [JointRot.length_swapW] using hl1
  have hs2 : (swapW u2).length < w.length := by simpa [JointRot.length_swapW] using hl2
  have hp : (f (swapW u2)).tOdd.dom = oddTile (swapW u2) := by
    rw [(WeakStepAssembly.slice_domains paperJointData f (swapW u2) (hg _ hs2).1).1, paper_S]
    rfl
  have hq : (f (swapW u1)).tEven.dom = evenTile (swapW u1) := by
    rw [(WeakStepAssembly.slice_domains paperJointData f (swapW u1) (hg _ hs1).1).2, paper_S]
    rfl
  have hlast : (swapW w).getLast? = some Digit.two := by
    change (swapW (v ++ [Digit.three])).getLast? = some Digit.two
    rw [Standard.swapW_snoc_three]
    simp
  have hnonbase : ¬ IsBase (swapW w) := Standard.nonbase_swap hw
  have hreg : regsAt (swapW w) = (some (swapW u2), some (swapW u1)) := by
    rw [JointRot.regsAt_swapW, hr]
    rfl
  have hP : (stateAt (swapW w)).tOdd = oddTile (swapW u2) :=
    (WeakStepPaper.regsAt_tiles (swapW w)).1 (swapW u2) (by rw [hreg])
  have hQ : (stateAt (swapW w)).tEven = evenTile (swapW u1) :=
    (WeakStepPaper.regsAt_tiles (swapW w)).2.2.1 (swapW u1) (by rw [hreg])
  intro x
  have hc := altOdd_cover (swapW w) (swapW u2) (swapW u1) hlast hnonbase hP hQ x
  simpa only [oddPullback, mem_shiftS_odd_iff, mem_shiftS_even_iff, ← hp, ← hq] using hc

/-- Every one of the four ordinary odd-parent copies is in the child. -/
theorem odd_copy_subset (w : Word) (child P Q : PartialOdometer)
    (h : OddFullGeometry w child P Q) (j : ℕ) (hj : j < 4) :
    P.dom.image (· + oddOffset w j) ⊆ child.dom := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
  apply (h _).2
  left
  refine ⟨oddOffset w j, ?_, ?_⟩
  · interval_cases j <;> simp [oddOffset, altOddD]
  · simpa using hz

/-- Each plain even-parent copy is in the child. -/
theorem even_copy_subset (w : Word) (child P Q : PartialOdometer)
    (h : OddFullGeometry w child P Q) (j : ℕ) (hj : j = 4 ∨ j = 5) :
    Q.dom.image (· + oddOffset w j) ⊆ child.dom := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
  apply (h _).2
  right
  refine ⟨oddOffset w j, ?_, ?_⟩
  · rcases hj with rfl | rfl <;> simp [oddOffset, altOddR]
  · simpa using hz

/-- The two full doubled domains lie in the same odd child. -/
theorem doubled_domains (w : Word) (child P Q : PartialOdometer)
    (h : OddFullGeometry w child P Q) :
    (P.dom ∪ P.dom.image (· + shiftP w)).image (· + oddOffset w 0) ⊆ child.dom ∧
    (P.dom ∪ P.dom.image (· + shiftP w)).image (· + oddOffset w 2) ⊆ child.dom := by
  obtain ⟨ho1, ho3, -, -⟩ := odd_doubling_charts w
  have hpair (i j : ℕ) (hi : i < 4) (hj : j < 4)
      (he : oddOffset w j = shiftP w + oddOffset w i) :
      (P.dom ∪ P.dom.image (· + shiftP w)).image (· + oddOffset w i) ⊆ child.dom := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rcases Finset.mem_union.1 hy with hy | hy
    · exact odd_copy_subset w child P Q h i hi (Finset.mem_image.2 ⟨y, hy, rfl⟩)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      apply odd_copy_subset w child P Q h j hj
      exact Finset.mem_image.2 ⟨z, hz, by rw [he]; abel⟩
  exact ⟨hpair 0 1 (by decide) (by decide) ho1,
    hpair 2 3 (by decide) (by decide) ho3⟩

/-- The six transported values give the two shifted odd doublings and the
plain placements with the same constants. -/
theorem paper_corrected_odd_node_of_selected (f : Word → JSlice) (v u1 u2 : Word)
    (hg : GoodBelow paperJointData f (v ++ [Digit.three]).length)
    (hw : ¬ IsBase (v ++ [Digit.three]))
    (hr : regsAt (v ++ [Digit.three]) = (some u1, some u2))
    (o : PartialOdometer) (κ : ℕ → ℤ)
    (hrequired : RequiredValues (v ++ [Digit.three]) u2
      (f u1).tOdd (f u2).tEven κ o.val)
    (hselected : SelectedValues (v ++ [Digit.three]) u1 u2
      (f u1).tOdd (f u2).tEven κ o.val) :
    ∃ κR : ℕ → ℤ,
      PaperCorrectedOddNode (swapW (v ++ [Digit.three])) (swapW u2)
        (oddPullback (v ++ [Digit.three]) o) (f (swapW u2)).tOdd (f (swapW u1)).tEven κR := by
  let w := v ++ [Digit.three]
  let r := swapW w
  let P := (f (swapW u2)).tOdd
  let Q := (f (swapW u1)).tEven
  let child := oddPullback w o
  have hl : u2.length < w.length := regsAt_lt w u2 (Or.inr (by rw [hr]))
  have hls : (swapW u2).length < w.length := by simpa [JointRot.length_swapW] using hl
  have hR : RespectsAnchored P.dom (hWordOf (swapW u2) false)
      (vWordOf (swapW u2) false) P.val :=
    (WeakStepAssembly.slice_respects paperJointData f (swapW u2) (hg _ hls).1).1
  have hgeom : OddFullGeometry r child P Q := odd_full_geometry f v u1 u2 hg hw hr o
  obtain ⟨hD0, hD2⟩ := doubled_domains r child P Q hgeom
  obtain ⟨κR, hfull, hh, hv⟩ :=
    paper_odd_shifted_values f w u1 u2 o.val κ hg hw hr hrequired hselected
  have hPlusSide : ∀ s, s = .hPlus ∨ s = plusVertical r →
      PhysicalSide child P (hWordOf (swapW u2) false) (vWordOf (swapW u2) false) s
        (oddOffset r 1) ((altOddAff r).getD 1 0) (κR 1) := by
    intro s hs t ht x hx
    have hs0 := side_tile_site _ _ s t ht x hx
    have he : child.val (x + t.2 + oddOffset r 1) =
        oddField r P Q κR 1 (x + t.2 + oddOffset r 1) := by
      rcases hs with rfl | rfl
      · exact hh 1 (Or.inl rfl) _ (by simpa [horizontalSide] using hs0)
      · exact hv 1 (Or.inl rfl) _ (by
          simpa [verticalSide, plusVertical, r, Standard.phase_swapW] using hs0)
    rw [he, odd_copy_value r P Q κR 1 (by decide)]
  have hMinusSide : ∀ s, s = .hMinus ∨ s = minusVertical r →
      PhysicalSide child P (hWordOf (swapW u2) false) (vWordOf (swapW u2) false) s
        (oddOffset r 2) ((altOddAff r).getD 2 0) (κR 2) := by
    intro s hs t ht x hx
    have hs0 := side_tile_site _ _ s t ht x hx
    have he : child.val (x + t.2 + oddOffset r 2) =
        oddField r P Q κR 2 (x + t.2 + oddOffset r 2) := by
      rcases hs with rfl | rfl
      · exact hh 2 (Or.inr rfl) _ (by simpa [horizontalSide] using hs0)
      · exact hv 2 (Or.inr rfl) _ (by
          simpa [verticalSide, minusVertical, r, Standard.phase_swapW] using hs0)
    rw [he, odd_copy_value r P Q κR 2 (by decide)]
  have hpFull (j : ℕ) (hj : j = 0 ∨ j = 3) :
      PhysicalFull child P (oddOffset r j) ((altOddAff r).getD j 0) (κR j) := by
    intro z hz
    have he := hfull j (by rcases hj with rfl | rfl <;> simp)
      (z + oddOffset r j) (by
        change z + oddOffset r j - oddOffset r j ∈ (if j < 4 then P else Q).dom
        rcases hj with rfl | rfl <;> simpa using hz)
    change rotatedField w o.val (z + oddOffset r j) = _
    rw [he, odd_copy_value r P Q κR j (by rcases hj with rfl | rfl <;> decide)]
  have hvalues : OddDoublingValues r (swapW u2) child P κR :=
    ⟨hPlusSide, hMinusSide, hpFull 0 (Or.inl rfl), hpFull 3 (Or.inr rfl)⟩
  have hdoubling := odd_shifted_doublings_of_values r (swapW u2) child P κR hR hvalues hD0 hD2
  have hplain (j : ℕ) (hj : j = 4 ∨ j = 5) :
      PlainAtConstant child Q (oddOffset r j) ((altOddAff r).getD j 0) (κR j) := by
    refine ⟨even_copy_subset r child P Q hgeom j hj, ?_⟩
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    have he := hfull j (by rcases hj with rfl | rfl <;> simp)
      (z + oddOffset r j) (by
        change z + oddOffset r j - oddOffset r j ∈ (if j < 4 then P else Q).dom
        rcases hj with rfl | rfl <;> simpa using hz)
    change rotatedField w o.val (z + oddOffset r j) = _
    rw [he, even_copy_value r P Q κR j (by rcases hj with rfl | rfl <;> decide)]
    simp
  have htype : altTypeOf r = some Digit.two := by
    change (swapW (v ++ [Digit.three])).getLast? = some Digit.two
    rw [Standard.swapW_snoc_three]
    simp
  exact ⟨κR, rfl, hgeom, hdoubling, hplain 4 (Or.inl rfl),
    hplain 5 (Or.inr rfl), htype, final_two_parent_omitted r⟩

/-- The selected even witness produces a corrected odd node for its own pullback. -/
theorem paper_selected_odd_node (f : Word → JSlice) (v u1 u2 : Word)
    (hg : GoodBelow paperJointData f (v ++ [Digit.three]).length)
    (hw : ¬ IsBase (v ++ [Digit.three]))
    (hr : regsAt (v ++ [Digit.three]) = (some u1, some u2)) :
    ∃ (o : PartialOdometer) (κ κR : ℕ → ℤ),
      o.dom = SurgicalAltTiles.altEvenTile paperAltBaseTiles (v ++ [Digit.three]) ∧
      RequiredValues (v ++ [Digit.three]) u2 (f u1).tOdd (f u2).tEven κ o.val ∧
      SelectedValues (v ++ [Digit.three]) u1 u2 (f u1).tOdd (f u2).tEven κ o.val ∧
      PaperCorrectedOddNode (swapW (v ++ [Digit.three])) (swapW u2)
        (oddPullback (v ++ [Digit.three]) o) (f (swapW u2)).tOdd (f (swapW u1)).tEven κR := by
  obtain ⟨o, κ, hdom, hreq, hsel, -, -⟩ := paper_even_selected_glue f v u1 u2 hw hg hr
  obtain ⟨κR, hnode⟩ := paper_corrected_odd_node_of_selected f v u1 u2 hg hw hr o κ hreq hsel
  exact ⟨o, κ, κR, hdom, hreq, hsel, hnode⟩

end FLatticePaper.Tiles.WeakAltOddNodeFromMarks
