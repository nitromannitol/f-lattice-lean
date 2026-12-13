import FLatticePaper.Tiles.CorrectedStandardDoubling
import FLatticePaper.Tiles.WeakAltNode
import FLatticePaper.Tiles.LSidesEven
import FLatticePaper.Tiles.CorrectedStdOdd
import FLatticePaper.Tiles.GlueFull
import FLatticePaper.Tiles.JointFamilyPaper

/-! # The corrected odd standard tile as a weak node

A corrected copy may use arbitrary values away from the marked side. -/

namespace FLatticePaper.Tiles.CorrectedOddStandardWeak

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open SurgicalWeak SurgicalAlt JointFamily JointInduction JointFamilyPaper
open FLatticePaper.Tiles.Standard (IsBase oddTile evenTile stateAt)
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)
open FLatticePaper.Tiles.WeakStepPaper (dblSecondA paperS)
open CorrectedStandardDoubling

/-- The two short even L-corrections retain the signed horizontal sides of their parent. -/
theorem actual_short_sides (f : Word → JSlice) (w : Word)
    (hg : GoodBelow paperJointData f w.length) (hc : CorrectedAfterThree w) :
    LSidesAgree ((f w.dropLast).lEven true false) (f w.dropLast).tEven
        (hWordOf w.dropLast true) (vWordOf w.dropLast true) [.hPlus] ∧
    LSidesAgree ((f w.dropLast).lEven false false) (f w.dropLast).tEven
        (hWordOf w.dropLast true) (vWordOf w.dropLast true) [.hMinus] := by
  have hl : w.dropLast.length < w.length := JointRot.dropLast_length_lt hc.2
  have hdef : EvenLDefined w.dropLast := JointRot.evenLDefined_dropLast hc.1 hc.2
  have hL := (hg w.dropLast hl).1.2.2.2
  constructor
  · simpa [paperJointData, paperLSides] using (hL.2 true false hdef).2
  · simpa [paperJointData, paperLSides] using (hL.2 false false hdef).2

/-- The even register of a word ending in three is the even child of its prefix. -/
theorem actual_even_register (w : Word) (hc : CorrectedAfterThree w) :
    (regsAt w).2 = some w.dropLast := by
  have he : w = w.dropLast ++ [Digit.three] := JointRot.eq_dropLast_append hc.2
  have hr := ConnectedAltL.regs_pre_snd w.dropLast Digit.three (by decide)
  rwa [← he] at hr

/-- A full piece gives its physical placement, including a single integer constant. -/
def ActualCopy (child p : PartialOdometer) (off aff : Site) : Prop :=
  ∃ b : ℤ, ∀ y ∈ p.dom, y + off ∈ child.dom ∧
    child.val (y + off) = p.val y + dotS aff (y + off) + b

/-- Extract the exact child values of one entry of its decomposition. -/
theorem actual_copy_of_entry (child p : PartialOdometer) (ps : List Piece) (i : ℕ) (off aff : Site)
    (hR : RespectsPieces child ps) (hi : ps[i]? = some (stdPiece p off aff)) :
    ActualCopy child p off aff := by
  obtain ⟨b, hb⟩ := WeakAltNode.std_at hR (List.mem_of_getElem? hi)
  refine ⟨b, ?_⟩
  intro y hy
  obtain ⟨hd, hv⟩ := hb (y + off) (Finset.mem_image.2 ⟨y, hy, rfl⟩)
  exact ⟨hd, by simpa using hv⟩

/-- The six actual full and short-L copies, in both phases. -/
def ActualCorrectedCopies (f : Word → JSlice) (w u1 u2 : Word) : Prop :=
  let child := (f w).tOdd
  let P := (f u1).tOdd
  let Q := (f u2).tEven
  let Lp := (f w.dropLast).lEven true false
  let Lm := (f w.dropLast).lEven false false
  let op := p0Off w .q1DPlus
  let om := p0Off w .q1DMinus
  let ap := p0Aff w .q1DPlus
  let am := p0Aff w .q1DMinus
  let V := vQ1 w
  ActualCopy child P (p0Off w .p1Plus) (p0Aff w .p1Plus) ∧
  ActualCopy child P (p0Off w .p1Minus) (p0Aff w .p1Minus) ∧
  ActualCopy child Q (if W1Odd w then op + V else op) ap ∧
  ActualCopy child Lp (if W1Odd w then op else op + V) ap ∧
  ActualCopy child Q (if W1Odd w then om else om + V) am ∧
  ActualCopy child Lm (if W1Odd w then om + V else om) am

/-- The current `TilePart` supplies the actual six corrected-piece placements. -/
theorem actual_corrected_copies (f : Word → JSlice) (w u1 u2 : Word)
    (hc : CorrectedAfterThree w)
    (hr : regsAt w = (some u1, some u2)) (hcurrent : IsJointSlice paperJointData f w) :
    ActualCorrectedCopies f w u1 u2 := by
  have hl1 : u1.length < w.length := regsAt_lt w u1 (Or.inl (by rw [hr]))
  have hl2 : u2.length < w.length := regsAt_lt w u2 (Or.inr (by rw [hr]))
  have hdl : w.dropLast.length < w.length := JointRot.dropLast_length_lt hc.2
  have hRt : RespectsPieces (f w).tOdd (TileStepAssembly.tOP paperJointData f w) := by
    exact ((hcurrent.2.2.1).2.1 hc.1).1
  have hfull := StdPairCompatPaper.tOP_get paperJointData f w u1 u2 hr hl1 hl2 hc.2
  have hL := CorrectedStdOdd.tOP_getL paperJointData f w hdl hc.2
  have hp := actual_copy_of_entry _ _ _ 0 _ _ hRt hfull.1
  have hm := actual_copy_of_entry _ _ _ 1 _ _ hRt hfull.2.1
  unfold ActualCorrectedCopies
  dsimp only
  refine ⟨hp, hm, ?_⟩
  cases hph : W1Odd w
  · obtain ⟨qplus, qminus⟩ := hfull.2.2.2 hph
    obtain ⟨lplus, lminus⟩ := hL.2 hph
    simp only [Bool.false_eq_true, if_false]
    exact ⟨actual_copy_of_entry _ _ _ 2 _ _ hRt qplus,
      actual_copy_of_entry _ _ _ 3 _ _ hRt lplus,
      actual_copy_of_entry _ _ _ 5 _ _ hRt qminus,
      actual_copy_of_entry _ _ _ 4 _ _ hRt lminus⟩
  · obtain ⟨qplus, qminus⟩ := hfull.2.2.1 hph
    obtain ⟨lplus, lminus⟩ := hL.1 hph
    simp only [if_true]
    exact ⟨actual_copy_of_entry _ _ _ 3 _ _ hRt qplus,
      actual_copy_of_entry _ _ _ 2 _ _ hRt lplus,
      actual_copy_of_entry _ _ _ 4 _ _ hRt qminus,
      actual_copy_of_entry _ _ _ 5 _ _ hRt lminus⟩

/-- The physical sites of a marked tile lie in its full side string. -/
theorem tile_site_on_side (wh wv : BinaryWord) (s : Side) (t : ZTile × Site)
    (ht : t ∈ sideString wh wv 0 s) (x : Site) (hx : x ∈ tileShape t.1) :
    x + t.2 ∈ placedSites (sideString wh wv 0 s) := by
  unfold placedSites
  exact List.mem_flatMap.2 ⟨t, ht, List.mem_map.2 ⟨x, hx, rfl⟩⟩

/-- One actual L piece and one full parent piece give a standard weak doubling.
The partial field is read from the child on the full parent geometry; its marked
side can differ from the parent by a constant. -/
theorem doubling_of_actual_copies (child Q L : PartialOdometer) (off a v : Site)
    (wh wv : BinaryWord) (n d : ℤ) (sign first : Bool)
    (hR : RespectsAnchored Q.dom wh wv Q.val)
    (hside : LSidesAgree L Q wh wv [DoublingRespect.doublingSide true sign])
    (hfull : ActualCopy child Q (if first then off + v else off) a)
    (hpartial : ActualCopy child L (if first then off else off + v) a) :
    ∃ D : PartialOdometer,
      IsWeakDoublingStd true sign first n d false wh wv Q.dom Q.dom v Q D ∧
      ∀ K : Set Site, K ⊆ (↑child.dom : Set Site) → PlacedOn child D K off a := by
  obtain ⟨b, hb⟩ := hfull
  obtain ⟨bL, hbL⟩ := hpartial
  obtain ⟨_, c, hc⟩ := hside
  let s := DoublingRespect.doublingSide true sign
  have hin : ∀ t ∈ sideString wh wv 0 s, ∀ x ∈ tileShape t.1, x + t.2 ∈ Q.dom :=
    WeakStepPaper.side_inside Q.dom wh wv Q.val hR s
  have hs : ∀ t ∈ sideString wh wv 0 s, ∀ x ∈ tileShape t.1,
      x + t.2 ∈ L.dom ∧ L.val (x + t.2) = Q.val (x + t.2) + c := by
    intro t ht x hx
    have h := hc s (by simp [s]) (x + t.2) (tile_site_on_side wh wv s t ht x hx)
    exact ⟨h.1, h.2.2⟩
  let g := pulledField child off a b
  let T := Q.dom ∪ Q.dom.image (· + v)
  let D : PartialOdometer := ⟨T, g⟩
  refine ⟨D, ?_, fun K hK => pullback_placed child T off a b K hK⟩
  cases first
  · simp only [Bool.false_eq_true, if_false] at hb hbL
    have hF : ∀ y ∈ Q.dom, g y = Q.val y := by
      intro y hy
      have hv := (hb y hy).2
      simp only [g, pulledField, hv]
      ring
    have hS : ∀ t ∈ sideString wh wv 0 s, ∀ x ∈ tileShape t.1,
        g (x + (t.2 + v)) = (dblSecondA Q v (offsetA n d false) 0).val
          (x + (t.2 + v)) + (c + bL - b) := by
      intro t ht x hx
      let y := x + t.2
      have hL := hs t ht x hx
      have hv := (hbL y hL.1).2
      have he : x + (t.2 + v) + off = y + (off + v) := by dsimp [y]; abel
      simp only [g, pulledField, dblSecondA, offsetA, he, hv, dotS, zero_mul, add_zero]
      dsimp [y]
      rw [hL.2]
      ring
    exact second_partial_std_of_field true sign n d false wh wv Q v 0 (c + bL - b) g hF hin hS
  · simp only [if_true] at hb hbL
    have hF : ∀ y ∈ (dblSecondA Q v (offsetA n d false) 0).dom,
        g y = (dblSecondA Q v (offsetA n d false) 0).val y := by
      intro y hy
      change y ∈ Q.dom.image (· + v) at hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      have hv := (hb z hz).2
      have he : z + v + off = z + (off + v) := by abel
      simp only [g, pulledField, dblSecondA, offsetA, he, hv, dotS,
        zero_mul, add_zero, add_sub_cancel_right]
      ring
    have hS : ∀ t ∈ sideString wh wv 0 s, ∀ x ∈ tileShape t.1,
        g (x + t.2) = Q.val (x + t.2) + (c + bL - b) := by
      intro t ht x hx
      have hL := hs t ht x hx
      have hv := (hbL (x + t.2) hL.1).2
      simp only [g, pulledField, hv, hL.2]
      ring
    exact first_partial_std_of_field true sign n d false wh wv Q v 0 (c + bL - b) g hF hin hS

/-- The six full raw register copies used by `paperS`, with its actual kept-part rule. -/
def rawKept (w u1 u2 : Word) (i : ℕ) : Set Site :=
  keptPart (oddCopies w (oddTile u1) (evenTile u2) (evenTile u2) (evenTile u2))
    (fun j => decide (2 ≤ j)) (fun j k => (j = 2 ∧ k = 3) ∨ (j = 4 ∧ k = 5)) i

/-- Every kept raw register copy lies in the actual odd child tile. -/
theorem raw_kept_subset (w u1 u2 : Word) (hw : ¬ IsBase w)
    (hP : (stateAt w).tOdd = oddTile u1) (hQ : (stateAt w).tEven = evenTile u2)
    (i : ℕ) (hi : i < 6) : rawKept w u1 u2 i ⊆ ↑(oddTile w) := by
  intro x hx
  exact WeakStepPaper.oddCopy_sub w u1 u2 hw hP hQ i hi hx.1

/-- An actual placed parent copy is placed on any part of its physical domain. -/
theorem actual_copy_placed_on (child P : PartialOdometer) (off a : Site)
    (h : ActualCopy child P off a) (K : Set Site) (hK : K ⊆ ↑(P.dom.image (· + off))) :
    PlacedOn child P K off a := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 (hK hx))
    exact (hb y hy).1
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 (hK hx))
    have hv := (hb y hy).2
    rw [hv]
    simp only [add_sub_cancel_right, dotS]

/-- Both plain kept pieces lie on their full parent copies. -/
theorem raw_kept_plain (w u1 u2 : Word) :
    rawKept w u1 u2 0 ⊆ ↑((oddTile u1).image (· + p0Off w .p1Plus)) ∧
    rawKept w u1 u2 1 ⊆ ↑((oddTile u1).image (· + p0Off w .p1Minus)) := by
  constructor <;> intro x hx <;> simpa [rawKept, oddCopies, p0Off, W1Odd, vP1, vP2, vQ1, vQ2] using hx.1

/-- The actual corrected odd standard tile odometer satisfies the paper weak node. -/
theorem corrected_odd_standard_is_weak (f : Word → JSlice) (w : Word)
    (hg : GoodBelow paperJointData f w.length) (hc : CorrectedAfterThree w)
    (hcurrent : IsJointSlice paperJointData f w) :
    OddNodeP paperS (f w).tOdd (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) w := by
  obtain ⟨u1, u2, hr, hl1, hl2, hpdom, hqdom, _, _, hP, hQ⟩ :=
    StdPairCompatPaper.regs_data paperJointData paper_S f w hg hc.1
  have hu2 : u2 = w.dropLast := by
    have h := actual_even_register w hc
    rw [hr] at h
    exact Option.some.inj h
  subst u2
  have hchild : (f w).tOdd.dom = oddTile w := by
    rw [(WeakStepAssembly.slice_domains paperJointData f w hcurrent).1, paper_S]
    rfl
  have hRQ : RespectsAnchored (f w.dropLast).tEven.dom (hWordOf w.dropLast true)
      (vWordOf w.dropLast true) (f w.dropLast).tEven.val :=
    (WeakStepAssembly.slice_respects paperJointData f w.dropLast (hg _ hl2).1).2
  obtain ⟨hp0, hp1, hfullP, hpartP, hfullM, hpartM⟩ :=
    actual_corrected_copies f w u1 w.dropLast hc hr hcurrent
  obtain ⟨hsP, hsM⟩ := actual_short_sides f w hg hc
  have hfM : ActualCopy (f w).tOdd (f w.dropLast).tEven
      (if !(W1Odd w) then p0Off w .q1DMinus + vQ1 w else p0Off w .q1DMinus)
      (p0Aff w .q1DMinus) := by
    cases h : W1Odd w <;> simpa [h] using hfullM
  have hlM : ActualCopy (f w).tOdd ((f w.dropLast).lEven false false)
      (if !(W1Odd w) then p0Off w .q1DMinus else p0Off w .q1DMinus + vQ1 w)
      (p0Aff w .q1DMinus) := by
    cases h : W1Odd w <;> simpa [h] using hpartM
  obtain ⟨dp, hdp, hpplace⟩ := doubling_of_actual_copies (f w).tOdd (f w.dropLast).tEven
    ((f w.dropLast).lEven true false) (p0Off w .q1DPlus) (p0Aff w .q1DPlus) (vQ1 w)
    (hWordOf w.dropLast true) (vWordOf w.dropLast true)
    (parentsAt w).even.num (parentsAt w).even.den true (W1Odd w) hRQ
    (by simpa [DoublingRespect.doublingSide] using hsP) hfullP hpartP
  obtain ⟨dm, hdm, hmplace⟩ := doubling_of_actual_copies (f w).tOdd (f w.dropLast).tEven
    ((f w.dropLast).lEven false false) (p0Off w .q1DMinus) (p0Aff w .q1DMinus) (vQ1 w)
    (hWordOf w.dropLast true) (vWordOf w.dropLast true)
    (parentsAt w).even.num (parentsAt w).even.den false (!(W1Odd w)) hRQ
    (by simpa [DoublingRespect.doublingSide] using hsM) hfM hlM
  have hK (i : ℕ) (hi : i < 6) : rawKept w u1 w.dropLast i ⊆ ↑((f w).tOdd.dom) := by
    rw [hchild]
    exact raw_kept_subset w u1 w.dropLast hc.1 hP hQ i hi
  have hplain := raw_kept_plain w u1 w.dropLast
  have hpp : PlacedOn (f w).tOdd (f u1).tOdd (rawKept w u1 w.dropLast 0)
      (p0Off w .p1Plus) (p0Aff w .p1Plus) := by
    apply actual_copy_placed_on _ _ _ _ hp0
    simpa [hpdom] using hplain.1
  have hpm : PlacedOn (f w).tOdd (f u1).tOdd (rawKept w u1 w.dropLast 1)
      (p0Off w .p1Minus) (p0Aff w .p1Minus) := by
    apply actual_copy_placed_on _ _ _ _ hp1
    simpa [hpdom] using hplain.2
  have hdpplace : PlacedOn (f w).tOdd dp (rawKept w u1 w.dropLast 2 ∪ rawKept w u1 w.dropLast 3)
      (p0Off w .q1DPlus) (p0Aff w .q1DPlus) :=
    hpplace _ (Set.union_subset (hK 2 (by decide)) (hK 3 (by decide)))
  have hdmplace : PlacedOn (f w).tOdd dm (rawKept w u1 w.dropLast 4 ∪ rawKept w u1 w.dropLast 5)
      (p0Off w .q1DMinus) (p0Aff w .q1DMinus) :=
    hmplace _ (Set.union_subset (hK 4 (by decide)) (hK 5 (by decide)))
  unfold OddNodeP
  simp only [hr, regOdo, JointRot.below_of_lt f w u1 hl1,
    JointRot.below_of_lt f w w.dropLast hl2, paperS, WeakStepPaper.regTile,
    DoublingRespect.regWords, Bool.not_false]
  rw [hpdom]
  change ∃ dqp dqm : PartialOdometer,
    IsWeakDoublingStd true true (W1Odd w) (parentsAt w).even.num (parentsAt w).even.den false
        (hWordOf w.dropLast true) (vWordOf w.dropLast true) (evenTile w.dropLast) (evenTile w.dropLast)
        (vQ1 w) (f w.dropLast).tEven dqp ∧
    IsWeakDoublingStd true false (!(W1Odd w)) (parentsAt w).even.num (parentsAt w).even.den false
        (hWordOf w.dropLast true) (vWordOf w.dropLast true) (evenTile w.dropLast) (evenTile w.dropLast)
        (vQ1 w) (f w.dropLast).tEven dqm ∧
    PlacedOn (f w).tOdd (f u1).tOdd (rawKept w u1 w.dropLast 0) (p0Off w .p1Plus) (p0Aff w .p1Plus) ∧
    PlacedOn (f w).tOdd (f u1).tOdd (rawKept w u1 w.dropLast 1) (p0Off w .p1Minus) (p0Aff w .p1Minus) ∧
    PlacedOn (f w).tOdd dqp (rawKept w u1 w.dropLast 2 ∪ rawKept w u1 w.dropLast 3)
      (p0Off w .q1DPlus) (p0Aff w .q1DPlus) ∧
    PlacedOn (f w).tOdd dqm (rawKept w u1 w.dropLast 4 ∪ rawKept w u1 w.dropLast 5)
      (p0Off w .q1DMinus) (p0Aff w .q1DMinus)
  rw [← hqdom]
  exact ⟨dp, dm, hdp, hdm, hpp, hpm, hdpplace, hdmplace⟩

/-- The corrected odd weak node for a joint family. -/
theorem corrected_odd_standard_is_weak_of_family (f : Word → JSlice) (w : Word)
    (hf : IsJointFamily paperJointData f) (hc : CorrectedAfterThree w) :
    OddNodeP paperS (f w).tOdd (fun u => (below f w u).tOdd) (fun u => (below f w u).tEven) w :=
  corrected_odd_standard_is_weak f w (fun u _ => hf u) hc (hf w).1

end FLatticePaper.Tiles.CorrectedOddStandardWeak
