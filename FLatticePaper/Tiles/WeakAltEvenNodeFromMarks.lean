import FLatticePaper.Tiles.WeakAltEvenShiftedDoublings
import FLatticePaper.Tiles.WeakAltSelectedGlue
import FLatticePaper.Tiles.WeakAltSelectedRespects

/-! # The selected corrected even alternate node

The two weak shifted doublings and the two plain pieces use one selected field and one vector of constants. -/

namespace FLatticePaper.Tiles.WeakAltEvenNodeFromMarks

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction
open JointFamily JointInduction JointFamilyPaper ClosedPathAlt ChildGlue
open SurgicalWeak SurgicalAlt SurgicalDict
open Standard (IsBase oddTile evenTile stateAt)
open SurgicalAltTiles (altEvenTile)
open PaperAltBase (paperAltBaseTiles)
open SiteStrings (hWordOf vWordOf)
open StandardClause (fracEven)
open AltCorrectedNodeEven WeakAltCoherentHalfTurn WeakAltReflectedUse
open WeakAltSelection WeakAltSelectedGlue WeakAltSelectedV1 WeakAltSelectedRespects
open WeakAltEvenShiftedDoublings WeakAltExpandedCross WeakAltExpandedMasks
open WeakAltExpandedContactAssembly WeakAltPartialPairBridge WeakAltFirstVectorGeometry

/-- A tile point on a marked string belongs to its placed sites. -/
theorem side_site (wh wv : BinaryWord) (s : Side) (t : ZTile × Site)
    (ht : t ∈ sideString wh wv 0 s) (x : Site) (hx : x ∈ tileShape t.1) :
    x + t.2 ∈ placedSites (sideString wh wv 0 s) := by
  unfold placedSites
  exact List.mem_flatMap.2 ⟨t, ht, List.mem_map.2 ⟨x, hx, rfl⟩⟩

/-- Marked sites remain marked after translation. -/
theorem translated_site (ts : List (ZTile × Site)) (o x : Site)
    (hx : x ∈ placedSites ts) :
    x + o ∈ placedSites (ts.map (fun t => (t.1, t.2 + o))) := by
  rw [GlueRespectsAll.ps_map_shift]
  exact List.mem_map.2 ⟨x, hx, rfl⟩

/-- Kept indices zero and two carry the marked forward and reversed horizontal sides. -/
theorem required_horizontal (w u : Word) (hu : (regsAt w).2 = some u) (x : Site) :
    (x ∈ qForward w u → OnRequired w u 0 x) ∧
    (x ∈ qReverse w u → OnRequired w u 2 x) := by
  have hc : centre w = AltGlueOdd.Cq w := by
    simp [centre, AltGlueOdd.Cq]
  constructor
  · intro hx
    have hm := qForward_in_firstMask w u x hx
    have hm' : x - copyOffset w 0 ∈ firstMask w u := by
      simpa [qFirstMask, firstMask, copyOffset, keptOffset, placedOffset, evenCopyIdx] using hm
    change x ∈ firstPhysical w u
    exact firstMask_subset w u hu hm'
  · intro hx
    have hparent : (parentsAt w).even = fracEven u := (WeakStepAssembly.regsAt_parents w).2 u hu
    have hm := qReverse_in_oppositeMask w u hparent x hx
    change x ∈ oppositePhysical w u
    rw [oppositePhysical_iff]
    apply firstMask_subset w u hu
    simpa [qOppositeMask, qFirstMask, firstMask, hc, copyOffset, keptOffset, placedOffset,
      evenCopyIdx] using hm

/-- The two selected vertical sides are required in the physical partial-copy masks. -/
theorem required_vertical (w u : Word) (hu : (regsAt w).2 = some u)
    (s : Side) (x : Site) :
    (s = plusSide w → x ∈ placedSites (sideString (hWordOf u true) (vWordOf u true) 0 s) →
      OnRequired w u 0 (x + keptOffset w 0)) ∧
    (s = minusSide w → x ∈ placedSites (sideString (hWordOf u true) (vWordOf u true) 0 s) →
      OnRequired w u 2 (x + keptOffset w 2)) := by
  constructor
  · intro hs hx
    apply required_of_selected_vertical w u hu 0
    subst s
    by_cases hp : phase w = 1 <;>
      simpa [OnSelectedV, plusSide, DoublingRespect.doublingSide, hp, sideString,
        evenRegisterVerticalPlus, evenRegisterVerticalMinus] using hx
  · intro hs hx
    apply required_of_selected_vertical w u hu 2
    subst s
    by_cases hp : phase w = 1 <;>
      simpa [OnSelectedV, minusSide, DoublingRespect.doublingSide, hp, sideString,
        evenRegisterVerticalPlus, evenRegisterVerticalMinus] using hx

/-- Full kept-copy agreement is available at indices one, three, four and five. -/
theorem required_full (w u : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ) (g : Field)
    (hv : RequiredValues w u P Q κ g) (i : ℕ)
    (hi : i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 5) (x : Site) (hx : InPlaced w P Q i x) :
    g x = keptField w P Q κ i x := by
  apply hv i (by rcases hi with rfl | rfl | rfl | rfl <;> decide) x hx
  rcases hi with rfl | rfl | rfl | rfl <;> simp [OnRequired]

/-- Every selected full-domain copy belongs to the actual final-three alternate tile. -/
theorem full_copy_subset (v u1 u2 : Word) (P Q : PartialOdometer)
    (hw : ¬ IsBase (v ++ [Digit.three]))
    (hp : P.dom = oddTile u1) (hq : Q.dom = evenTile u2)
    (hP : (stateAt (v ++ [Digit.three])).tOdd = oddTile u1)
    (hQ : (stateAt (v ++ [Digit.three])).tEven = evenTile u2)
    (i : Fin 6) : fullDomains (v ++ [Digit.three]) P Q i ⊆
      altEvenTile paperAltBaseTiles (v ++ [Digit.three]) := by
  intro x hx
  rw [← fullDomains_union (v ++ [Digit.three]) u1 u2 P Q hp hq hw (by simp) hP hQ]
  exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hx⟩

/-- In the final-three branch the alternate parent piece is omitted in both phases. -/
theorem final_three_parent_omitted (v : Word) :
    altP1Coeff (phase (v ++ [Digit.three]) == 1) Digit.three = none := by
  cases h : (phase (v ++ [Digit.three]) == 1) <;> simp [altP1Coeff]

/-- The two horizontal and two vertical partial-side sites lie in the required masks. -/
theorem required_partial_sides (w u : Word) (hu : (regsAt w).2 = some u) :
    (∀ s, s = .hPlus ∨ s = plusSide w → ∀ x,
      x ∈ placedSites (sideString (hWordOf u true) (vWordOf u true) 0 s) →
      OnRequired w u 0 (x + keptOffset w 0)) ∧
    (∀ s, s = .hMinus ∨ s = minusSide w → ∀ x,
      x ∈ placedSites (sideString (hWordOf u true) (vWordOf u true) 0 s) →
      OnRequired w u 2 (x + keptOffset w 2)) := by
  constructor
  · intro s hs x hx
    rcases hs with rfl | hs
    · apply (required_horizontal w u hu _).1
      have h := translated_site (hStringAt (hWordOf u true) 0) (keptOffset w 0) x (by simpa [sideString] using hx)
      simpa [qForward, GlueChain.hStringAt_shift] using h
    · exact (required_vertical w u hu s x).1 hs hx
  · intro s hs x hx
    rcases hs with rfl | hs
    · apply (required_horizontal w u hu _).2
      have h := translated_site
        (hRevStringAt (hWordOf u true).reverse (lastPosOf (vRevStringAt (vWordOf u true).reverse 0)))
        (keptOffset w 2) x (by simpa [sideString] using hx)
      simpa [qReverse, GlueChain.hRevStringAt_shift, StdCornerAnchors.stdAnchorY_even] using h
    · exact (required_vertical w u hu s x).2 hs hx

/-- A required kept even-copy value in physical affine coordinates. -/
theorem required_even_value (w u : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ) (g : Field)
    (hv : RequiredValues w u P Q κ g) (i j : ℕ) (hi : i < 6) (hj : evenCopyIdx i = j) (hj4 : j < 4)
    (off aff y : Site) (ho : (altEvenD w).getD j 0 = off)
    (ha : (altEvenAff w).getD j 0 = aff) (hy : y ∈ Q.dom)
    (hm : OnRequired w u i (y + off)) :
    g (y + off) = Q.val y + dotS aff (y + off) + κ j := by
  have hk : keptOffset w i = off := by
    simp only [keptOffset, placedOffset, hj, if_pos hj4]
    exact ho
  have hp : keptParent P Q i = Q := by simp [keptParent, placedParent, hj, hj4]
  have hx : InPlaced w P Q i (y + off) := by
    simpa [InPlaced, hk, hp] using hy
  rw [hv i hi _ hx hm, keptField_even w P Q κ i j hj hj4 off aff ho ha]
  simp [GlueRespectsStd.pl, dotS]; ring

/-- A plain parent is placed on its full domain with the specified constant. -/
def PlainAtConstant (child parent : PartialOdometer) (off a : Site) (b : ℤ) : Prop :=
  parent.dom.image (· + off) ⊆ child.dom ∧
    ∀ x ∈ parent.dom.image (· + off),
      child.val x = parent.val (x - off) + dotS a x + b

/-- A placement with a specified constant is a placed piece. -/
theorem plainAtConstant_placed (child parent : PartialOdometer) (off a : Site) (b : ℤ)
    (h : PlainAtConstant child parent off a b) : PlacedPiece child parent off a := by
  exact ⟨b, h.1, h.2⟩

/-- A full retained plain-parent copy is placed on its entire physical domain. -/
theorem required_plain_placement (w u : Word) (P Q child : PartialOdometer) (κ : ℕ → ℤ)
    (hv : RequiredValues w u P Q κ child.val) (i : ℕ) (hi : i = 4 ∨ i = 5)
    (hdom : P.dom.image (· + keptOffset w i) ⊆ child.dom) :
    PlainAtConstant child P (keptOffset w i) ((altEvenAff w).getD i 0) (κ i) := by
  have hidx : evenCopyIdx i = i := by rcases hi with rfl | rfl <;> rfl
  have hi4 : 4 ≤ i := by rcases hi with rfl | rfl <;> decide
  refine ⟨hdom, ?_⟩
  intro z hz
  have hmem : InPlaced w P Q i z := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    simpa [InPlaced, keptParent, placedParent, hidx, show ¬ i < 4 by omega] using hy
  have ho : (altEvenR w).getD (i - 4) 0 = keptOffset w i := by
    simp [keptOffset, placedOffset, hidx, show ¬ i < 4 by omega]
  rw [required_full w u P Q κ child.val hv i (by rcases hi with rfl | rfl <;> simp) z hmem,
    keptField_odd w P Q κ i i hidx hi4 (keptOffset w i) ((altEvenAff w).getD i 0) ho rfl]
  simp [GlueRespectsStd.pl, dotS]; ring

/-- The paper's corrected even node on the actual full standard-parent geometry. -/
def PaperCorrectedEvenNode (w u : Word) (child P Q : PartialOdometer) (κ : ℕ → ℤ) : Prop :=
  child.dom = altEvenTile paperAltBaseTiles w ∧
  PaperEvenShiftedDoublings w u child Q Q.dom Q.dom κ ∧
  PlainAtConstant child P (cofW w (altQ0Coeff (phase w == 1) .p1Plus))
    (cafW w (altQ0Coeff (phase w == 1) .p1Plus)) (κ 4) ∧
  PlainAtConstant child P (cofW w (altQ0Coeff (phase w == 1) .p1Minus))
    (cafW w (altQ0Coeff (phase w == 1) .p1Minus)) (κ 5) ∧
  altP1Coeff (phase w == 1) Digit.three = none

/-- Required marked values give the corrected even node of the same child field. -/
theorem paper_corrected_even_node_of_required (f : Word → JSlice) (v u1 u2 : Word)
    (hg : GoodBelow paperJointData f (v ++ [Digit.three]).length)
    (hw : ¬ IsBase (v ++ [Digit.three]))
    (hr : regsAt (v ++ [Digit.three]) = (some u1, some u2))
    (κ : ℕ → ℤ) (g : Field)
    (hv : RequiredValues (v ++ [Digit.three]) u2 (f u1).tOdd (f u2).tEven κ g) :
    let w := v ++ [Digit.three]
    PaperCorrectedEvenNode w u2 ⟨altEvenTile paperAltBaseTiles w, g⟩
      (f u1).tOdd (f u2).tEven κ := by
  let w := v ++ [Digit.three]
  let P := (f u1).tOdd
  let Q := (f u2).tEven
  let child : PartialOdometer := ⟨altEvenTile paperAltBaseTiles w, g⟩
  have hl1 : u1.length < w.length := regsAt_lt w u1 (Or.inl (by rw [hr]))
  have hl2 : u2.length < w.length := regsAt_lt w u2 (Or.inr (by rw [hr]))
  have hp : P.dom = oddTile u1 := by
    rw [(WeakStepAssembly.slice_domains paperJointData f u1 (hg u1 hl1).1).1, paper_S]
    rfl
  have hq : Q.dom = evenTile u2 := by
    rw [(WeakStepAssembly.slice_domains paperJointData f u2 (hg u2 hl2).1).2, paper_S]
    rfl
  have hR : RespectsAnchored Q.dom (hWordOf u2 true) (vWordOf u2 true) Q.val :=
    (WeakStepAssembly.slice_respects paperJointData f u2 (hg u2 hl2).1).2
  have hP : (stateAt w).tOdd = oddTile u1 := (WeakStepPaper.regsAt_tiles w).1 u1 (by rw [hr])
  have hQ : (stateAt w).tEven = evenTile u2 := (WeakStepPaper.regsAt_tiles w).2.2.1 u2 (by rw [hr])
  have hu : (regsAt w).2 = some u2 := by rw [hr]
  have hcopies (i : Fin 6) : fullDomains w P Q i ⊆ child.dom :=
    full_copy_subset v u1 u2 P Q hw hp hq hP hQ i
  have d0 : Q.dom.image (· + plusOffset w) ⊆ child.dom := by
    simpa [fullDomains, keptParent, placedParent, keptOffset, placedOffset, evenCopyIdx, altEvenD,
      plusOffset] using hcopies (⟨0, by decide⟩ : Fin 6)
  have d1 : Q.dom.image (· + minusOffset w) ⊆ child.dom := by
    simpa [fullDomains, keptParent, placedParent, keptOffset, placedOffset, evenCopyIdx, altEvenD,
      minusOffset] using hcopies (⟨1, by decide⟩ : Fin 6)
  have d2 : Q.dom.image (· + (shiftQ w + minusOffset w)) ⊆ child.dom := by
    simpa [fullDomains, keptParent, placedParent, keptOffset, placedOffset, evenCopyIdx, altEvenD,
      minusOffset] using hcopies (⟨2, by decide⟩ : Fin 6)
  have d3 : Q.dom.image (· + (shiftQ w + plusOffset w)) ⊆ child.dom := by
    simpa [fullDomains, keptParent, placedParent, keptOffset, placedOffset, evenCopyIdx, altEvenD,
      plusOffset] using hcopies (⟨3, by decide⟩ : Fin 6)
  have d4 : P.dom.image (· + keptOffset w 4) ⊆ child.dom := by
    simpa [fullDomains, keptParent, placedParent, evenCopyIdx] using hcopies (⟨4, by decide⟩ : Fin 6)
  have d5 : P.dom.image (· + keptOffset w 5) ⊆ child.dom := by
    simpa [fullDomains, keptParent, placedParent, evenCopyIdx] using hcopies (⟨5, by decide⟩ : Fin 6)
  have hplusDom : (Q.dom ∪ Q.dom.image (· + shiftQ w)).image (· + plusOffset w) ⊆ child.dom := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rcases Finset.mem_union.1 hy with hy | hy
    · exact d0 (Finset.mem_image.2 ⟨y, hy, rfl⟩)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      exact d3 (Finset.mem_image.2 ⟨z, hz, by abel⟩)
  have hminusDom : (Q.dom ∪ Q.dom.image (· + shiftQ w)).image (· + minusOffset w) ⊆ child.dom := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rcases Finset.mem_union.1 hy with hy | hy
    · exact d1 (Finset.mem_image.2 ⟨y, hy, rfl⟩)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      exact d2 (Finset.mem_image.2 ⟨z, hz, by abel⟩)
  have hsides := required_partial_sides w u2 hu
  have hplusSide : ∀ s, s = .hPlus ∨ s = plusSide w →
      PhysicalSide child Q (hWordOf u2 true) (vWordOf u2 true) s (plusOffset w) (plusAffine w) (κ 0) := by
    intro s hs t ht x hx
    have hy := WeakStepPaper.side_inside Q.dom _ _ Q.val hR s t ht x hx
    have hm := hsides.1 s hs (x + t.2) (side_site _ _ s t ht x hx)
    have ho : keptOffset w 0 = plusOffset w := by simp [keptOffset, placedOffset, evenCopyIdx, altEvenD, plusOffset]
    rw [ho] at hm
    exact required_even_value w u2 P Q κ g hv 0 0 (by decide) rfl (by decide)
      (plusOffset w) (plusAffine w) (x + t.2) (by simp [altEvenD, plusOffset])
      (by simp [altEvenAff, plusAffine]) hy hm
  have hminusSide : ∀ s, s = .hMinus ∨ s = minusSide w →
      PhysicalSide child Q (hWordOf u2 true) (vWordOf u2 true) s
        (shiftQ w + minusOffset w) (minusAffine w + affS w) (κ 3) := by
    intro s hs t ht x hx
    have hy := WeakStepPaper.side_inside Q.dom _ _ Q.val hR s t ht x hx
    have hm := hsides.2 s hs (x + t.2) (side_site _ _ s t ht x hx)
    have ho : keptOffset w 2 = shiftQ w + minusOffset w := by
      simp [keptOffset, placedOffset, evenCopyIdx, altEvenD, minusOffset]
    rw [ho] at hm
    exact required_even_value w u2 P Q κ g hv 2 3 (by decide) rfl (by decide)
      (shiftQ w + minusOffset w) (minusAffine w + affS w) (x + t.2)
      (by simp [altEvenD, minusOffset]) (by simp [altEvenAff, minusAffine]) hy hm
  have hplusFull : PhysicalFull child Q (shiftQ w + plusOffset w) (plusAffine w + affS w) (κ 1) := by
    intro y hy
    apply required_even_value w u2 P Q κ g hv 3 1 (by decide) rfl (by decide)
      (shiftQ w + plusOffset w) (plusAffine w + affS w) y
      (by simp [altEvenD, plusOffset]) (by simp [altEvenAff, plusAffine]) hy
    simp [OnRequired]
  have hminusFull : PhysicalFull child Q (minusOffset w) (minusAffine w) (κ 2) := by
    intro y hy
    apply required_even_value w u2 P Q κ g hv 1 2 (by decide) rfl (by decide)
      (minusOffset w) (minusAffine w) y
      (by simp [altEvenD, minusOffset]) (by simp [altEvenAff, minusAffine]) hy
    simp [OnRequired]
  have hdbl : PaperEvenShiftedDoublings w u2 child Q Q.dom Q.dom κ :=
    paper_even_shifted_doublings_of_values w u2 child Q Q.dom Q.dom κ hR
      (fun s _ => WeakStepPaper.side_inside Q.dom _ _ Q.val hR s)
      (fun s _ => WeakStepPaper.side_inside Q.dom _ _ Q.val hR s)
      hplusSide hminusSide hplusFull hminusFull hplusDom hminusDom
  have hp4 := required_plain_placement w u2 P Q child κ hv 4 (Or.inl rfl) d4
  have hp5 := required_plain_placement w u2 P Q child κ hv 5 (Or.inr rfl) d5
  refine ⟨rfl, hdbl, ?_, ?_, final_three_parent_omitted v⟩
  · simpa [keptOffset, placedOffset, evenCopyIdx, altEvenR, altEvenAff] using hp4
  · simpa [keptOffset, placedOffset, evenCopyIdx, altEvenR, altEvenAff] using hp5

end FLatticePaper.Tiles.WeakAltEvenNodeFromMarks
