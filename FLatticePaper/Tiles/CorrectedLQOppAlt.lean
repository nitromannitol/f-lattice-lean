import FLatticePaper.Tiles.CorrectedLQGlue
import FLatticePaper.Tiles.CorrectedLQOppStd

/-! # The L entries of the even alternate decomposition after `3 3` against their opposite Q copies

In `aEP` of `w = u 3` the elongated L-correction `L^±(u)` (entry `0` for `+`, `3` for `-`) and the copy of `T(q_1)` adjacent to
the other L-correction (entry `2` for `+`, `1` for `-`) sit at the same offset and affine factor relative to each other as the
short L-correction and its opposite copy in `tOP` of `w` (`rel_off`, `rel_aff`). On the short L-correction the elongated one is
the short one plus a constant (`CorrectedEdges.elong_const`), so there the two entries differ by the constant of `tOP`
(`CorrectedLQOppStd.opp_std`). When `u` ends with a `3`, the other points of the overlap lie in the other L-correction
(`OppOutside`) and some point of the short part lies in all three (`OppTie`), statements about sets; since the other
L-correction is compatible with both entries (the two L-corrections; `CorrectedLQ.adj_alt`), the two constants agree
(`CorrectedLQGlue.pairCompat_glue`, `opp_alt`). -/

namespace FLatticePaper.Tiles.CorrectedLQOppAlt

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.SurgicalWeak (regsAt)
open FLatticePaper.Tiles.JointGlue (pieceVal)
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.Standard (IsBase evenTile)
open FLatticePaper.Tiles.TileCompatInputs (PairCompat)
open FLatticePaper.Tiles.TileStepAssembly (aEP tOP)
open FLatticePaper.Tiles.LCorrecProps (evenLCells)
open FLatticePaper.Tiles.CorrectedHeadColumn (evenOff)
open FLatticePaper.Tiles.CorrectedHeadHeights (outerAff)
open FLatticePaper.Tiles.CorrectedLQ (offL affL offQ affQ aEP_entries)
open FLatticePaper.Tiles.CorrectedLQOpp (oppOff oppAff)
open FLatticePaper.Tiles.CorrectedLQOppStd (OppSubStd lIdx oIdx)

/-! ### The relative placement -/

theorem rel_off (u : Word) (plus : Bool) :
    offQ (u ++ [Digit.three]) (!plus) =
      offL (u ++ [Digit.three]) plus + (oppOff (u ++ [Digit.three]) plus - evenOff u plus false) := by
  cases plus <;> cases h : W1Odd (u ++ [Digit.three]) <;>
    ext <;> simp [offQ, offL, oppOff, evenOff, h, altOff, SurgicalAlt.coeffOff, SurgicalAlt.altQ0Coeff,
      SurgicalDict.altShifts, p0Off, SurgicalDict.offsetP0] <;> ring

theorem rel_aff (u : Word) (plus : Bool) :
    affQ (u ++ [Digit.three]) (!plus) =
      affL (u ++ [Digit.three]) plus + (oppAff (u ++ [Digit.three]) plus - outerAff u plus false) := by
  cases plus <;> cases h : W1Odd (u ++ [Digit.three]) <;>
    simp [affQ, affL, oppAff, outerAff, h, altAff, SurgicalAlt.coeffAffine, SurgicalAlt.altQ0Coeff, p0Aff, aP2,
      pairAffine, offsetA]

/-! ### The statements about sets -/

/-- **Outside the short L-correction, the opposite Q copy meets an elongated L-correction inside the other one** (a statement
about sets), after a `3`: in `aEP` of `u 3`, a site of `L^±(u)` outside the short `L^±(u)` that lies in the copy of `T(q_1)`
adjacent to `L^∓(u)` lies in `L^∓(u)`. -/
def OppOutside : Prop :=
  ∀ u : Word, EvenLDefined u → ¬ IsBase (u ++ [Digit.three]) → u.getLast? = some Digit.three → ∀ plus : Bool,
    ∀ y ∈ evenLCells u plus true, y ∉ evenLCells u plus false →
      y + offL (u ++ [Digit.three]) plus - offQ (u ++ [Digit.three]) (!plus) ∈ evenTile u →
      y + offL (u ++ [Digit.three]) plus - offL (u ++ [Digit.three]) (!plus) ∈ evenLCells u (!plus) true

/-- **A common point** of the short `L^±(u)`, the copy of `T(q_1)` adjacent to `L^∓(u)` and `L^∓(u)`, placed in `aEP` of `u 3`,
after a `3` (a statement about sets). -/
def OppTie : Prop :=
  ∀ u : Word, EvenLDefined u → ¬ IsBase (u ++ [Digit.three]) → u.getLast? = some Digit.three → ∀ plus : Bool,
    ∃ y ∈ evenLCells u plus false, y + offL (u ++ [Digit.three]) plus - offQ (u ++ [Digit.three]) (!plus) ∈ evenTile u ∧
      y + offL (u ++ [Digit.three]) plus - offL (u ++ [Digit.three]) (!plus) ∈ evenLCells u (!plus) true

/-- The added head of either elongated correction is a head of the opposite correction. -/
theorem opp_outside : OppOutside := by
  intro u _ _ _ plus y hy hs _
  exact CorrectedHeadColumn.even_mem_other_of_not_short u plus y hy hs

/-! ### The opposite copies -/

set_option maxHeartbeats 400000 in
/-- **An elongated L entry of `aEP` against its opposite Q copy, after `3 3`**, from the short L entry of `tOP` against its
opposite copy, the two L entries, the other L entry against its adjacent copy and the statements about sets. -/
theorem opp_alt (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hB : PaperAltBdry D) (hout : OppOutside) (htie : OppTie) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (v ++ [Digit.three] ++ [Digit.three]).length) (hn : ¬ IsBase (v ++ [Digit.three])) (plus : Bool)
    (hT : PairCompat (tOP D f (v ++ [Digit.three] ++ [Digit.three])) (lIdx (v ++ [Digit.three] ++ [Digit.three]) plus)
      (oIdx (v ++ [Digit.three] ++ [Digit.three]) plus))
    (hLM : PairCompat (aEP D f (v ++ [Digit.three] ++ [Digit.three])) (if plus then 0 else 3) (if plus then 3 else 0))
    (hMQ : PairCompat (aEP D f (v ++ [Digit.three] ++ [Digit.three])) (if plus then 3 else 0) (if plus then 2 else 1)) :
    PairCompat (aEP D f (v ++ [Digit.three] ++ [Digit.three])) (if plus then 0 else 3) (if plus then 2 else 1) := by
  have lu : (v ++ [Digit.three]).length < (v ++ [Digit.three] ++ [Digit.three]).length := by simp
  have hb : ¬ IsBase (v ++ [Digit.three] ++ [Digit.three]) := by
    rintro (h | h | h)
    · simp at h
    · exact hn (Or.inr (Or.inl fun d hd => h d (List.mem_append_left _ hd)))
    · exact absurd (h Digit.three (by simp)) (by decide)
  have h3 : (v ++ [Digit.three]).getLast? = some Digit.three := by simp
  obtain ⟨-, hdef⟩ := CorrectedAdjacentPCompat.defined v hn
  have hr2 : (regsAt (v ++ [Digit.three] ++ [Digit.three])).2 = some (v ++ [Digit.three]) := by
    rw [WeakStepPaper.regsAt_snoc]; simp [SurgicalWeak.regStep]
  obtain ⟨⟨u1, hr1⟩, -⟩ := JointRot.regs_some _ hb
  have hr : regsAt (v ++ [Digit.three] ++ [Digit.three]) = (some u1, some (v ++ [Digit.three])) := Prod.ext hr1 hr2
  have hl1 : u1.length < (v ++ [Digit.three] ++ [Digit.three]).length := JointInduction.regsAt_lt _ u1 (Or.inl hr1)
  -- the entries of `aEP`
  obtain ⟨hpE, -⟩ := aEP_entries D f (v ++ [Digit.three]) u1 hr hl1 plus
  obtain ⟨hrE, hqE⟩ := aEP_entries D f (v ++ [Digit.three]) u1 hr hl1 (!plus)
  have hiQ : (if (!plus) then 1 else 2) = (if plus then 2 else 1) := by cases plus <;> rfl
  have hiM : (if (!plus) then 0 else 3) = (if plus then 3 else 0) := by cases plus <;> rfl
  rw [hiQ] at hqE
  rw [hiM] at hrE
  -- the entries of `tOP`
  obtain ⟨hLt, -⟩ := CorrectedLAdjacentP.entries D f (v ++ [Digit.three]) plus false
  simp only [Bool.false_eq_true, ↓reduceIte] at hLt
  have hQt := CorrectedLQOppStd.tOP_opp D f (v ++ [Digit.three] ++ [Digit.three]) (by simp) (by simp)
    (by rw [hr2, List.dropLast_concat]) plus
  rw [List.dropLast_concat] at hQt
  have hlI : lIdx (v ++ [Digit.three] ++ [Digit.three]) plus =
      (if plus then (if W1Odd (v ++ [Digit.three] ++ [Digit.three]) then 2 else 3)
        else (if W1Odd (v ++ [Digit.three] ++ [Digit.three]) then 5 else 4)) := by
    cases plus <;> rfl
  rw [hlI] at hT
  obtain ⟨cT, hcT⟩ := hT _ _ hLt hQt
  -- the short L-correction inside the elongated one
  obtain ⟨δ, hδ⟩ := CorrectedEdges.elong_const D hS hA f _ hg (v ++ [Digit.three]) lu hdef plus
  -- the domains
  have hdL (s long : Bool) : ((f (v ++ [Digit.three])).lEven s long).dom = evenLCells (v ++ [Digit.three]) s long := by
    have := CorrectedDomainsFamily.evenL_dom D hS hB f _ hg _ lu hdef s long
    rwa [JointRot.below_of_lt f _ _ lu] at this
  have hdT : (f (v ++ [Digit.three])).tEven.dom = evenTile (v ++ [Digit.three]) :=
    CorrectedLQFam.tEven_dom D hS f _ (hg _ lu).1
  have eo := rel_off (v ++ [Digit.three]) plus
  have ea := rel_aff (v ++ [Digit.three]) plus
  refine CorrectedLQGlue.pairCompat_glue (if plus then 3 else 0)
    (fun x => x - offL (v ++ [Digit.three] ++ [Digit.three]) plus ∈ ((f (v ++ [Digit.three])).lEven plus false).dom)
    ⟨cT + δ + dotS (oppAff (v ++ [Digit.three] ++ [Digit.three]) plus - outerAff (v ++ [Digit.three]) plus false)
      (evenOff (v ++ [Digit.three]) plus false - offL (v ++ [Digit.three] ++ [Digit.three]) plus),
      fun p q hp hq x hxp hxq _ _ hP => ?_⟩ hLM hMQ (fun p q hp hq x hxp hxq _ _ => ?_) ?_
  · -- the short part: the constant of `tOP`
    rw [hpE, Option.some.injEq] at hp
    rw [hqE, Option.some.injEq] at hq
    subst hp hq
    have hxQ : x - offQ (v ++ [Digit.three] ++ [Digit.three]) (!plus) ∈ (f (v ++ [Digit.three])).tEven.dom :=
      JointRot.mem_placed.1 hxq
    set x' := x - offL (v ++ [Digit.three] ++ [Digit.three]) plus + evenOff (v ++ [Digit.three]) plus false with hx'
    have e1 : x' - evenOff (v ++ [Digit.three]) plus false = x - offL (v ++ [Digit.three] ++ [Digit.three]) plus := by
      rw [hx']; abel
    have e2 : x' - oppOff (v ++ [Digit.three] ++ [Digit.three]) plus =
        x - offQ (v ++ [Digit.three] ++ [Digit.three]) (!plus) := by
      rw [hx', eo]; abel
    have m1 : x' ∈ (stdPiece ((f (v ++ [Digit.three])).lEven plus false) (evenOff (v ++ [Digit.three]) plus false)
        (outerAff (v ++ [Digit.three]) plus false)).placed :=
      JointRot.mem_placed.2 (by dsimp only [stdPiece]; rw [e1]; exact hP)
    have m2 : x' ∈ (stdPiece (f (v ++ [Digit.three])).tEven (oppOff (v ++ [Digit.three] ++ [Digit.three]) plus)
        (oppAff (v ++ [Digit.three] ++ [Digit.three]) plus)).placed :=
      JointRot.mem_placed.2 (by dsimp only [stdPiece]; rw [e2]; exact hxQ)
    have a := hcT x' m1 m2 (Set.notMem_empty _) (Set.notMem_empty _)
    have b := (hδ _ hP).2
    simp only [pieceVal, stdPiece, e1, e2] at a ⊢
    rw [ea, b]
    rw [hx'] at a
    simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at a ⊢
    linear_combination a
  · -- the rest of the overlap lies in the other L entry
    rw [hpE, Option.some.injEq] at hp
    rw [hqE, Option.some.injEq] at hq
    subst hp hq
    by_cases hP : x - offL (v ++ [Digit.three] ++ [Digit.three]) plus ∈ ((f (v ++ [Digit.three])).lEven plus false).dom
    · exact Or.inl hP
    · right
      refine ⟨_, hrE, ?_, Set.notMem_empty _⟩
      have h1 : x - offL (v ++ [Digit.three] ++ [Digit.three]) plus ∈ evenLCells (v ++ [Digit.three]) plus true := by
        rw [← hdL]; exact JointRot.mem_placed.1 hxp
      have h2 : x - offL (v ++ [Digit.three] ++ [Digit.three]) plus + offL (v ++ [Digit.three] ++ [Digit.three]) plus -
          offQ (v ++ [Digit.three] ++ [Digit.three]) (!plus) ∈ evenTile (v ++ [Digit.three]) := by
        rw [sub_add_cancel, ← hdT]; exact JointRot.mem_placed.1 hxq
      have h3' := hout _ hdef hb h3 plus _ h1 (by rw [← hdL]; exact hP) h2
      rw [sub_add_cancel, ← hdL] at h3'
      exact JointRot.mem_placed.2 h3'
  · -- the common point
    obtain ⟨y, hy, hyQ, hyM⟩ := htie _ hdef hb h3 plus
    have hy' : y ∈ ((f (v ++ [Digit.three])).lEven plus false).dom := by rw [hdL]; exact hy
    refine ⟨_, _, _, hpE, hqE, hrE, y + offL (v ++ [Digit.three] ++ [Digit.three]) plus, ?_, ?_, ?_,
      Set.notMem_empty _, Set.notMem_empty _, Set.notMem_empty _, ?_⟩
    · exact JointRot.mem_placed.2 (by dsimp only [stdPiece]; rw [add_sub_cancel_right]; exact (hδ _ hy').1)
    · exact JointRot.mem_placed.2 (by dsimp only [stdPiece]; rw [hdT]; exact hyQ)
    · exact JointRot.mem_placed.2 (by dsimp only [stdPiece]; rw [hdL]; exact hyM)
    · show y + offL (v ++ [Digit.three] ++ [Digit.three]) plus - offL (v ++ [Digit.three] ++ [Digit.three]) plus ∈ _
      rw [add_sub_cancel_right]
      exact hy'

/-- **After `1 3^k 3 3`**, with `CorrectedLQOppStd.opp_std`. -/
theorem opp_alt_one (D : JointData) (hS : D.S = WeakStepPaper.paperS) (hA : D.altBase = SurgicalAlt.PaperAltBaseCond)
    (hB : PaperAltBdry D) (hgeo : OppSubStd) (hout : OppOutside) (htie : OppTie) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (v ++ [Digit.three] ++ [Digit.three]).length) (hn : ¬ IsBase (v ++ [Digit.three]))
    (hs1 : (stripTrailing Digit.three v).getLast? = some Digit.one) (plus : Bool)
    (hLM : PairCompat (aEP D f (v ++ [Digit.three] ++ [Digit.three])) (if plus then 0 else 3) (if plus then 3 else 0))
    (hMQ : PairCompat (aEP D f (v ++ [Digit.three] ++ [Digit.three])) (if plus then 3 else 0) (if plus then 2 else 1)) :
    PairCompat (aEP D f (v ++ [Digit.three] ++ [Digit.three])) (if plus then 0 else 3) (if plus then 2 else 1) :=
  opp_alt D hS hA hB hout htie f v hg hn plus (CorrectedLQOppStd.opp_std D hS hA hB hgeo f v hg hn hs1 plus) hLM hMQ

end FLatticePaper.Tiles.CorrectedLQOppAlt
