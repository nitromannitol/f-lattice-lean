import FLatticePaper.Tiles.JointFamilyPaper
import FLatticePaper.Tiles.LSidesOddV
import FLatticePaper.Tiles.CorrectedStandardDoubling

/-! The weak parent fields and marked sides inside the corrected standard even tile. -/

namespace FLatticePaper.Tiles.CorrectedEvenStandardFields

open FLatticePaper.Farey FLatticePaper.Construction
open JointFamily JointFamilyPaper JointInduction
open Standard (IsBase oddTile evenTile stateAt)
open SurgicalWeak
open CorrectedStandardDoubling
open SiteStrings (hWordOf vWordOf)
open LSidesOddV (PlacedEqA placedEqA_of_respects)

/-- The actual six placed subodometers of a corrected standard even child. -/
theorem placed_copies (f : Word → JSlice) (hf : IsJointFamily paperJointData f) (v u : Word)
    (hw : ¬ IsBase (v ++ [Digit.two]))
    (hr : regsAt (v ++ [Digit.two]) = (some v, some u)) :
    let w := v ++ [Digit.two]
    let C := (f w).tEven
    let P := (f v).tOdd
    let Q := (f u).tEven
    let op := q0Off w .p1DPlus
    let om := q0Off w .p1DMinus
    let ap := q0Aff w .p1DPlus
    let am := q0Aff w .p1DMinus
    let B := vP2 w
    let a := aP2 w
    PlacedEqA C P op ap ∧
    PlacedEqA C ((f v).lOdd false false) (op + B) (ap + a) ∧
    PlacedEqA C ((f v).lOdd true false) om am ∧
    PlacedEqA C P (om + B) (am + a) ∧
    PlacedEqA C Q (q0Off w .q1Plus) (q0Aff w .q1Plus) ∧
    PlacedEqA C Q (q0Off w .q1Minus) (q0Aff w .q1Minus) := by
  let w := v ++ [Digit.two]
  let C := (f w).tEven
  let P := (f v).tOdd
  let Q := (f u).tEven
  let op := q0Off w .p1DPlus
  let om := q0Off w .p1DMinus
  let ap := q0Aff w .p1DPlus
  let am := q0Aff w .p1DMinus
  let B := vP2 w
  let a := aP2 w
  have hv : v.length < w.length := by simp [w]
  have hu := regsAt_lt w u (Or.inr (show (regsAt w).2 = some u by rw [hr]))
  have hb₁ := JointRot.below_of_lt f w v hv
  have hl : w.getLast? = some Digit.two := by simp [w]
  have hdrop : w.dropLast = v := by simp [w]
  let ps := tileEvenPieces paperJointData.S (fun t => (below f w t).tOdd)
    (fun t => (below f w t).tEven) (fun t => (below f w t).lOdd) w
  have hR : RespectsPieces C ps := ((hf w).1.2.2.1.2.1 hw).2.1
  obtain ⟨p₀, p₃, p₄, p₅⟩ := StdPairCompatPaper.tEP_get paperJointData f w v u hr hv hu
  have p₁ : ps[1]? = some (stdPiece ((f v).lOdd false false) (op + B) (ap + a)) := by
    simp [ps, tileEvenPieces, hb₁, hdrop, hl, op, ap, B, a]
  have p₂ : ps[2]? = some (stdPiece ((f v).lOdd true false) om am) := by
    simp [ps, tileEvenPieces, hb₁, hdrop, hl, om, am]
  exact ⟨placedEqA_of_respects hR p₀, placedEqA_of_respects hR p₁,
    placedEqA_of_respects hR p₂, placedEqA_of_respects hR p₃,
    placedEqA_of_respects hR p₄, placedEqA_of_respects hR p₅⟩

/-- On each of the short L partials the actual standard field has the parent value up to one local constant. -/
theorem short_side_values (f : Word → JSlice) (hf : IsJointFamily paperJointData f) (v : Word)
    (hw : ¬ IsBase (v ++ [Digit.two])) (plus : Bool) :
    let w := v ++ [Digit.two]
    let s := DoublingRespect.doublingSide false (W1Odd w == plus)
    ∃ c : ℤ, ∀ x ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0 s),
      x ∈ ((f v).lOdd plus false).dom ∧ x ∈ (f v).tOdd.dom ∧
        ((f v).lOdd plus false).val x = (f v).tOdd.val x + c := by
  let w := v ++ [Digit.two]
  have hl : w.getLast? = some Digit.two := by simp [w]
  have hdrop : w.dropLast = v := by simp [w]
  have hdef : OddLDefined v := by
    rw [← hdrop]
    exact JointRot.oddLDefined_dropLast hw hl
  have ht := ((hf v).1.2.2.2).1 plus false hdef
  have hphase : W1Odd w = W1Odd v := JointRot.phase_snoc_two v
  obtain ⟨c, hc⟩ := ht.2.2
  refine ⟨c, ?_⟩
  intro x hx
  apply hc _ ?_ x hx
  rw [paper_lSides, hphase]
  cases plus <;> cases (W1Odd v) <;> simp [paperLSides, DoublingRespect.doublingSide]

/-- The marked sites of the correction pieces, read in the final even tile with their absolute placement constants. -/
theorem corrected_partial_values (f : Word → JSlice) (hf : IsJointFamily paperJointData f) (v u : Word)
    (hw : ¬ IsBase (v ++ [Digit.two]))
    (hr : regsAt (v ++ [Digit.two]) = (some v, some u)) :
    let w := v ++ [Digit.two]
    let C := (f w).tEven
    let P := (f v).tOdd
    let sp := DoublingRespect.doublingSide false (!W1Odd w)
    let sm := DoublingRespect.doublingSide false (W1Odd w)
    let p := q0Off w .p1DPlus + vP2 w
    let m := q0Off w .p1DMinus
    let ap := q0Aff w .p1DPlus + aP2 w
    let am := q0Aff w .p1DMinus
    ∃ b₁ b₂ : ℤ,
      (∀ x ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0 sp),
        C.val (x + p) = P.val x + dotS ap (x + p) + b₁) ∧
      (∀ x ∈ placedSites (sideString (hWordOf v false) (vWordOf v false) 0 sm),
        C.val (x + m) = P.val x + dotS am (x + m) + b₂) := by
  let w := v ++ [Digit.two]
  obtain ⟨-, ⟨k₁, h₁⟩, ⟨k₂, h₂⟩, -, -, -⟩ := placed_copies f hf v u hw hr
  obtain ⟨c₁, hs₁⟩ := short_side_values f hf v hw false
  obtain ⟨c₂, hs₂⟩ := short_side_values f hf v hw true
  refine ⟨k₁ + c₁, k₂ + c₂, ?_, ?_⟩
  · intro x hx
    have h := hs₁ x (by simpa [w] using hx)
    rw [(h₁ x h.1).2, h.2.2]
    abel
  · intro x hx
    have h := hs₂ x (by simpa [w] using hx)
    rw [(h₂ x h.1).2, h.2.2]
    abel


/-- The actual corrected even tile satisfies the weak even node with the short L sides. -/
theorem corrected_even_standard_is_weak (f : Word → JSlice) (hf : IsJointFamily paperJointData f)
    (v u : Word) (hw : ¬ IsBase (v ++ [Digit.two]))
    (hr : regsAt (v ++ [Digit.two]) = (some v, some u)) :
    let w := v ++ [Digit.two]
    EvenNodeP WeakStepPaper.paperS (f w).tEven
      (fun t => (below f w t).tOdd) (fun t => (below f w t).tEven) w := by
  let w := v ++ [Digit.two]
  let C := (f w).tEven
  let P := (f v).tOdd
  let Q := (f u).tEven
  let B := vP2 w
  let a := aP2 w
  let op := q0Off w .p1DPlus
  let om := q0Off w .p1DMinus
  let ap := q0Aff w .p1DPlus
  let am := q0Aff w .p1DMinus
  let wh := hWordOf v false
  let wv := vWordOf v false
  have hP : P.dom = oddTile v := by
    rw [(WeakStepAssembly.slice_domains paperJointData f v (hf v).1).1, paper_S]
    rfl
  have hQ : Q.dom = evenTile u := by
    rw [(WeakStepAssembly.slice_domains paperJointData f u (hf u).1).2, paper_S]
    rfl
  have hC : C.dom = evenTile w := by
    rw [(WeakStepAssembly.slice_domains paperJointData f w (hf w).1).2, paper_S]
    rfl
  have hR := (WeakStepAssembly.slice_respects paperJointData f v (hf v).1).1
  obtain ⟨⟨b₀, h₀⟩, -, -, ⟨b₃, h₃⟩, hq₄, hq₅⟩ := placed_copies f hf v u hw hr
  obtain ⟨b₁, b₂, h₁, h₂⟩ := corrected_partial_values f hf v u hw hr
  let kp := b₁ - b₀ + dotS a op
  let km := b₃ - b₂ + dotS a om
  let gp := pulledField C op ap b₀
  let gm := pulledField C om am b₂
  let T := P.dom ∪ P.dom.image (· + B)
  let dp : PartialOdometer := ⟨T, gp⟩
  let dm : PartialOdometer := ⟨T, gm⟩
  have hin (s : Side) := WeakStepPaper.side_inside P.dom wh wv P.val hR s
  have hm (s : Side) (t : ZTile × Site) (ht : t ∈ sideString wh wv 0 s)
      (x : Site) (hx : x ∈ tileShape t.1) : x + t.2 ∈ placedSites (sideString wh wv 0 s) := by
    unfold placedSites
    exact List.mem_flatMap.2 ⟨t, ht, List.mem_map.2 ⟨x, hx, rfl⟩⟩
  have hpF : ∀ x ∈ P.dom, gp x = P.val x := by
    intro x hx
    exact local_unshifted C P op ap b₀ x (h₀ x hx).2
  have hmF : ∀ x ∈ (WeakStepPaper.dblSecondA P B a km).dom,
      gm x = (WeakStepPaper.dblSecondA P B a km).val x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact local_shifted C P om am B a b₂ b₃ y (h₃ y hy).2
  have hpS : ∀ t ∈ sideString wh wv 0 (DoublingRespect.doublingSide false (!W1Odd w)),
      ∀ x ∈ tileShape t.1,
        gp (x + (t.2 + B)) = (WeakStepPaper.dblSecondA P B a kp).val (x + (t.2 + B)) := by
    intro t ht x hx
    have h := local_shifted C P op ap B a b₀ b₁ (x + t.2) (h₁ _ (hm _ t ht x hx))
    simpa [add_assoc] using h
  have hmS : ∀ t ∈ sideString wh wv 0 (DoublingRespect.doublingSide false (W1Odd w)),
      ∀ x ∈ tileShape t.1, gm (x + t.2) = P.val (x + t.2) := by
    intro t ht x hx
    exact local_unshifted C P om am b₂ _ (h₂ _ (hm _ t ht x hx))
  have hdp : IsWeakDoublingStd false (!W1Odd w) false (parentsAt w).odd.num (parentsAt w).odd.den true
      wh wv P.dom P.dom B P dp :=
    second_partial_std_of_field false (!W1Odd w) _ _ true wh wv P B kp 0 gp hpF
      (hin _) (by simpa [a, aP2, offsetA] using hpS)
  have hdm : IsWeakDoublingStd false (W1Odd w) true (parentsAt w).odd.num (parentsAt w).odd.den true
      wh wv P.dom P.dom B P dm :=
    first_partial_std_of_field false (W1Odd w) _ _ true wh wv P B km 0 gm hmF
      (hin _) (by simpa using hmS)
  let K := keptPart (evenCopies w P.dom P.dom P.dom Q.dom) (fun i => decide (4 ≤ i))
    (fun i j => (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3))
  have hP' := (WeakStepPaper.regsAt_tiles w).1 v (by rw [hr])
  have hQ' := (WeakStepPaper.regsAt_tiles w).2.2.1 u (by rw [hr])
  have hK (i : ℕ) (hi : i < 6) (x : Site) (hx : x ∈ K i) : x ∈ C.dom := by
    rw [hC]
    exact WeakStepPaper.evenCopy_sub w v u hw hP' hQ' i hi
      (by simpa only [hP, hQ] using hx.1)
  have hplus : PlacedOn C dp (K 0 ∪ K 1) op ap :=
    pullback_placed C T op ap b₀ _ (fun x hx =>
      hx.elim (hK 0 (by decide) x) (hK 1 (by decide) x))
  have hminus : PlacedOn C dm (K 2 ∪ K 3) om am :=
    pullback_placed C T om am b₂ _ (fun x hx =>
      hx.elim (hK 2 (by decide) x) (hK 3 (by decide) x))
  have plain (c : SurgicalDict.Q0Piece) (i : ℕ) (hi : (c = .q1Plus ∧ i = 4) ∨ (c = .q1Minus ∧ i = 5))
      (hc : PlacedEqA C Q (q0Off w c) (q0Aff w c)) : PlacedOn C Q (K i) (q0Off w c) (q0Aff w c) := by
    obtain ⟨b, hb⟩ := hc
    refine ⟨b, ?_, ?_⟩
    · have hi' : i < 6 := by rcases hi with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
      exact hK i hi'
    · intro x hx
      have hx' : x ∈ Q.dom.image (· + q0Off w c) := by
        rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hx.1
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
      simpa only [add_sub_cancel_right, dotS] using (hb y hy).2
  have hl₁ : v.length < w.length := by simp [w]
  have hl₂ := regsAt_lt w u (Or.inr (show (regsAt w).2 = some u by rw [hr]))
  simp only [EvenNodeP, hr, regOdo, WeakStepPaper.paperS, WeakStepPaper.regTile,
    DoublingRespect.regWords]
  rw [JointRot.below_of_lt f w v hl₁, JointRot.below_of_lt f w u hl₂, ← hP]
  exact ⟨dp, dm, hdp, hdm, hplus, hminus,
    plain .q1Plus 4 (Or.inl ⟨rfl, rfl⟩) hq₄, plain .q1Minus 5 (Or.inr ⟨rfl, rfl⟩) hq₅⟩

/-- The actual corrected even tile is a weak node at its own register words. -/
theorem corrected_even_standard_is_weak_at (f : Word → JSlice) (hf : IsJointFamily paperJointData f)
    (w : Word) (hc : CorrectedAfterTwo w) :
    EvenNodeP WeakStepPaper.paperS (f w).tEven
      (fun t => (below f w t).tOdd) (fun t => (below f w t).tEven) w := by
  obtain ⟨v, rfl⟩ := List.getLast?_eq_some_iff.mp hc.2
  obtain ⟨u1, u2, hr⟩ := WeakStepAssembly.regsAt_nonbase _ hc.1
  have hu : u1 = v := by
    have h := ConnectedAltL.regs_pre_fst v Digit.two (by decide)
    rw [hr] at h
    exact Option.some.inj h
  subst u1
  exact corrected_even_standard_is_weak f hf v u2 hc.1 hr

end FLatticePaper.Tiles.CorrectedEvenStandardFields
