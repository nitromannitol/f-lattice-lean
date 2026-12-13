import FLatticePaper.Tiles.WeakAltRightTraces
import FLatticePaper.Tiles.WeakAltReflectedUse
import FLatticePaper.Tiles.WeakAltExpandedValues

/-! First-vector compatibility from the six selected placed fields. -/

namespace FLatticePaper.Tiles.WeakAltSelectedV1

open FLatticePaper.Farey FLatticePaper.Construction
open JointFamily JointInduction JointFamilyPaper
open Standard (IsBase stateAt mem_shift)
open SurgicalWeak (regsAt)
open SurgicalAltTiles (altEvenTile)
open WeakAltFirstVectorGeometry
open WeakAltReflectedUse WeakAltCoherentHalfTurn WeakAltCentralContacts
open ClosedPathAlt AltItem4

/-- Membership in the actual translated domain of a kept copy. -/
def InPlaced (w : Word) (P Q : PartialOdometer) (i : ℕ) (x : Site) : Prop :=
  x - keptOffset w i ∈ (keptParent P Q i).dom

/-- The ordinary geometric order of the even-register copies in kept order. -/
def qKeptIndex : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 1
  | _ => 2

theorem qCopy_iff (w : Word) (P Q : PartialOdometer) (hQ : Q.dom = (stateAt w).tEven)
    (j : ℕ) (hj : j < 4) (x : Site) :
    x ∈ evenQCopy w j ↔ InPlaced w P Q (qKeptIndex j) x := by
  rw [evenQCopy, mem_shift, ← hQ]
  interval_cases j <;> rfl

theorem pCopy_iff (w : Word) (P Q : PartialOdometer) (hP : P.dom = (stateAt w).tOdd)
    (j : ℕ) (hj : j < 2) (x : Site) :
    x ∈ evenPCopy w j ↔ InPlaced w P Q (j + 4) x := by
  rw [evenPCopy, mem_shift, ← hP]
  interval_cases j <;> rfl

/-- The required vertical sites on the two partial copies, and all sites on the other four. -/
def OnSelectedV (w u : Word) (i : ℕ) (x : Site) : Prop :=
  if i = 0 then
    if phase w = 1 then x - keptOffset w i ∈ evenRegisterVerticalPlus u
    else x - keptOffset w i ∈ evenRegisterVerticalMinus u
  else if i = 2 then
    if phase w = 1 then x - keptOffset w i ∈ evenRegisterVerticalMinus u
    else x - keptOffset w i ∈ evenRegisterVerticalPlus u
  else True

/-- The first-vector displacement and annihilation by the common half-turn factor. -/
theorem first_vector_data (w : Word) :
    latV w true 1 0 = vP1 w + vQ1 w ∧
      dotS (altE w) (vP1 w + vQ1 w) = 0 := by
  constructor
  · simpa [latV, latV1, fracOf, SiteInduction.curE, vP1, vQ1] using central_displacement w
  · simp [altE, vP1, vQ1, aP2, aQ2, offsetA, texV1Odd, texV1Even, dotS, Prod.smul_mk]
    ring

/-- Both endpoints carry the matching placed fields and the required marks. -/
def SelectedEdge (w u : Word) (P Q : PartialOdometer) (v x : Site) (i j : ℕ) : Prop :=
  InPlaced w P Q i x ∧ InPlaced w P Q j (x + v) ∧
    OnSelectedV w u i x ∧ OnSelectedV w u j (x + v)

/-- Each first-vector edge has endpoints in the requisite two placed fields. -/
theorem selected_edge_geometry (u : Word) (hw : ¬ IsBase (u ++ [Digit.three]))
    (P Q : PartialOdometer) (hP : P.dom = (stateAt (u ++ [Digit.three])).tOdd)
    (hQ : Q.dom = (stateAt (u ++ [Digit.three])).tEven) (x : Site)
    (hx : x ∈ altEvenTile AltRotStep.B (u ++ [Digit.three]))
    (hxv : x + latV (u ++ [Digit.three]) true 1 0 ∈ altEvenTile AltRotStep.B (u ++ [Digit.three])) :
    let w := u ++ [Digit.three]
    let v := latV w true 1 0
    let edge := SelectedEdge w u P Q v x
    if phase w = 1 then edge 1 3 ∨ edge 4 0 ∨ edge 2 5
    else edge 3 1 ∨ edge 0 4 ∨ edge 5 2 := by
  let w := u ++ [Digit.three]
  let v := latV w true 1 0
  have side := firstVectorMixedSideGeometryFull u hw
  have hoff0 : keptOffset w 0 =
      (AltPieces.evenQOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even).getD 0 0 := rfl
  have hoff2 : keptOffset w 2 =
      (AltPieces.evenQOffs (phase w == 1) (parentsAt w).odd (parentsAt w).even).getD 3 0 := rfl
  change if phase w = 1 then
    SelectedEdge w u P Q v x 1 3 ∨ SelectedEdge w u P Q v x 4 0 ∨ SelectedEdge w u P Q v x 2 5
    else SelectedEdge w u P Q v x 3 1 ∨ SelectedEdge w u P Q v x 0 4 ∨ SelectedEdge w u P Q v x 5 2
  by_cases hph : phase w = 1
  · simp only [if_pos hph]
    have hph' : phase (u ++ [Digit.three]) = 1 := hph
    rcases classify_first_odd u hw hph x hx hxv with h | h | h
    · exact Or.inl ⟨(qCopy_iff w P Q hQ 2 (by decide) x).1 h.1,
        (qCopy_iff w P Q hQ 1 (by decide) (x + v)).1 h.2, trivial, trivial⟩
    · have hq := ((side.2 hph x).1 h.1 h.2)
      exact Or.inr (Or.inl ⟨(pCopy_iff w P Q hP 0 (by decide) x).1 h.1,
        (qCopy_iff w P Q hQ 0 (by decide) (x + v)).1 h.2, trivial,
        by simpa [OnSelectedV, hph, hph', hoff0, w, v] using hq⟩)
    · have hq := ((side.2 hph x).2 h.1 h.2)
      exact Or.inr (Or.inr ⟨(qCopy_iff w P Q hQ 3 (by decide) x).1 h.1,
        (pCopy_iff w P Q hP 1 (by decide) (x + v)).1 h.2,
        by simpa [OnSelectedV, hph, hph', hoff2, w, v] using hq, trivial⟩)
  · simp only [if_neg hph]
    rcases classify_first_even u hw hph x hx hxv with h | h | h
    · exact Or.inl ⟨(qCopy_iff w P Q hQ 1 (by decide) x).1 h.1,
        (qCopy_iff w P Q hQ 2 (by decide) (x + v)).1 h.2, trivial, trivial⟩
    · have hq := ((side.1 hph x).1 h.1 h.2)
      exact Or.inr (Or.inl ⟨(qCopy_iff w P Q hQ 0 (by decide) x).1 h.1,
        (pCopy_iff w P Q hP 0 (by decide) (x + v)).1 h.2,
        by simpa [OnSelectedV, hph, hoff0] using hq, trivial⟩)
    · have hq := ((side.1 hph x).2 h.1 h.2)
      exact Or.inr (Or.inr ⟨(pCopy_iff w P Q hP 1 (by decide) x).1 h.1,
        (qCopy_iff w P Q hQ 3 (by decide) (x + v)).1 h.2, trivial,
        by simpa [OnSelectedV, hph, hoff2] using hq⟩)

/-- The forward mixed comparison stated on the physical placed domains. -/
theorem forward_values (f : Word → JSlice) (w u1 u2 : Word)
    (hg : GoodBelow paperJointData f w.length) (hw : ¬ IsBase w)
    (hr : regsAt w = (some u1, some u2)) (κ : ℕ → ℤ)
    (hA : EvenAgreement w u1 u2 (f u1).tOdd (f u2).tEven κ) :
    let P := (f u1).tOdd
    let Q := (f u2).tEven
    let v := latV w true 1 0
    (phase w ≠ 1 → ∀ x, InPlaced w P Q 0 x → InPlaced w P Q 4 (x + v) →
      keptField w P Q κ 0 x = keptField w P Q κ 4 (x + v)) ∧
    (phase w = 1 → ∀ x, InPlaced w P Q 4 x → InPlaced w P Q 0 (x + v) →
      keptField w P Q κ 4 x = keptField w P Q κ 0 (x + v)) := by
  let P := (f u1).tOdd
  let Q := (f u2).tEven
  let A := vP1 w
  let U := vQ1 w
  let v := latV w true 1 0
  have hv : v = A + U := (first_vector_data w).1
  have hs := WeakAltMixedSeams.forward_mixed_period f w u1 u2 hg hw hr κ hA
  constructor
  · intro hph x hx hy
    obtain ⟨hD, hR, -, -⟩ := altEven_ef w hph
    have e : x + latV w true 1 0 - texV1Even (parentsAt w).even = x + A := by
      change x + v - U = _
      rw [hv]; abel
    have hx' : x ∈ Q.dom := by
      simpa [InPlaced, keptParent, placedParent, keptOffset, placedOffset, hD,
        AltCorrectedNodeEven.evenCopyIdx] using hx
    have hy' : x + A ∈ P.dom := by
      simpa [InPlaced, keptParent, placedParent, keptOffset, placedOffset, hR,
        AltCorrectedNodeEven.evenCopyIdx, e] using hy
    change keptField w P Q κ 0 x = keptField w P Q κ 4 (x + v)
    rw [hv]
    exact hs.1 hph x hx' hy'
  · intro hph x hx hy
    obtain ⟨hD, hR, -, -⟩ := altEven_of w hph
    have e : x + latV w true 1 0 - texV1Odd (parentsAt w).odd = x + U := by
      change x + v - A = _
      rw [hv]; abel
    have hx' : x ∈ P.dom := by
      simpa [InPlaced, keptParent, placedParent, keptOffset, placedOffset, hR,
        AltCorrectedNodeEven.evenCopyIdx] using hx
    have hy' : x + U ∈ Q.dom := by
      simpa [InPlaced, keptParent, placedParent, keptOffset, placedOffset, hD,
        AltCorrectedNodeEven.evenCopyIdx, e] using hy
    change keptField w P Q κ 4 x = keptField w P Q κ 0 (x + v)
    rw [hv]
    exact hs.2 hph x hx' hy'

/-- The second mixed period edge is the reflected first mixed edge. -/
theorem turn_edge (w : Word) (P Q : PartialOdometer) (κ : ℕ → ℤ)
    (ht : KeptHalfTurn w P Q κ) (i j : ℕ) (hi : i < 6) (hj : j < 6)
    (x : Site) (hx : InPlaced w P Q i x) (hy : InPlaced w P Q j (x + latV w true 1 0))
    (h : ∀ y, InPlaced w P Q (keptTurnIndex j) y →
      InPlaced w P Q (keptTurnIndex i) (y + latV w true 1 0) →
      keptField w P Q κ (keptTurnIndex j) y =
        keptField w P Q κ (keptTurnIndex i) (y + latV w true 1 0)) :
    keptField w P Q κ i x = keptField w P Q κ j (x + latV w true 1 0) := by
  let v := latV w true 1 0
  let D := AltGlueEven.De w
  obtain ⟨hm₀, he₀⟩ := ht i hi x hx
  obtain ⟨hm₁, he₁⟩ := ht j hj (x + v) hy
  have ey : (D - (x + v)) + v = D - x := by abel
  have hx' : InPlaced w P Q (keptTurnIndex j) (D - (x + v)) := by
    simpa [InPlaced, keptParent_turn P Q j hj] using hm₁
  have hy' : InPlaced w P Q (keptTurnIndex i) ((D - (x + v)) + v) := by
    simpa [InPlaced, ey, keptParent_turn P Q i hi] using hm₀
  have ee := h (D - (x + v)) hx' hy'
  rw [ey] at ee
  have hzero : dotS (altE w) v = 0 := by
    rw [show v = vP1 w + vQ1 w from (first_vector_data w).1]
    exact (first_vector_data w).2
  simp only [JointRot.dotS_add, hzero, add_zero] at he₁
  linarith

/-- First-vector compatibility of a field matching the selected vertical sites of both partial copies. -/
theorem weak_even_v1_of_selected (f : Word → JSlice) (u u1 u2 : Word)
    (hg : GoodBelow paperJointData f (u ++ [Digit.three]).length)
    (hw : ¬ IsBase (u ++ [Digit.three]))
    (hr : regsAt (u ++ [Digit.three]) = (some u1, some u2))
    (o : PartialOdometer) (κ : ℕ → ℤ)
    (hd : o.dom = altEvenTile PaperAltBase.paperAltBaseTiles (u ++ [Digit.three]))
    (hA : EvenAgreement (u ++ [Digit.three]) u1 u2 (f u1).tOdd (f u2).tEven κ)
    (hc : PhaseCentralAgreement (u ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ)
    (ht : KeptHalfTurn (u ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ)
    (hv : ∀ i < 6, ∀ x, InPlaced (u ++ [Digit.three]) (f u1).tOdd (f u2).tEven i x →
      OnSelectedV (u ++ [Digit.three]) u2 i x →
      o.val x = keptField (u ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ i x) :
    LatticeSelfCompatible o (texV1Even ((parentsAt (u ++ [Digit.three])).current .even)) 0 := by
  let w := u ++ [Digit.three]
  let P := (f u1).tOdd
  let Q := (f u2).tEven
  let v := latV w true 1 0
  have hvec : v = texV1Even ((parentsAt w).current .even) := by
    simp [v, latV, latV1, fracOf, SiteInduction.curE]
  have hu2 : u2 = u := by
    have h := congrArg Prod.snd hr
    rw [LSidesEvenK.regsAt_snoc_three] at h
    exact (Option.some.inj h).symm
  have hP : P.dom = (stateAt w).tOdd := by
    have hp : (regsAt w).1 = some u1 := by rw [hr]
    have hl := regsAt_lt w u1 (Or.inl hp)
    rw [(WeakStepAssembly.slice_domains paperJointData f u1 (hg _ hl).1).1, paper_S]
    exact ((WeakStepPaper.regsAt_tiles w).1 u1 hp).symm
  have hQ : Q.dom = (stateAt w).tEven := by
    have hq : (regsAt w).2 = some u2 := by rw [hr]
    have hl := regsAt_lt w u2 (Or.inr hq)
    rw [(WeakStepAssembly.slice_domains paperJointData f u2 (hg _ hl).1).2, paper_S]
    exact ((WeakStepPaper.regsAt_tiles w).2.2.1 u2 hq).symm
  have forward := forward_values f w u1 u2 hg hw hr κ hA
  rw [← hvec]
  refine ⟨0, ?_⟩
  intro x hx hxv
  have xdom : x ∈ altEvenTile AltRotStep.B w := by simpa [hd, w] using hx
  have xvdom : x + v ∈ altEvenTile AltRotStep.B w := by simpa [hd, w] using hxv
  have hgx := selected_edge_geometry u hw P Q hP hQ x xdom xvdom
  change (if phase w = 1 then
    SelectedEdge w u P Q v x 1 3 ∨ SelectedEdge w u P Q v x 4 0 ∨ SelectedEdge w u P Q v x 2 5
    else SelectedEdge w u P Q v x 3 1 ∨ SelectedEdge w u P Q v x 0 4 ∨ SelectedEdge w u P Q v x 5 2) at hgx
  change PhaseCentralAgreement w P Q κ at hc
  have e (i j : ℕ) (hi : i < 6) (hj : j < 6)
      (h : SelectedEdge w u P Q v x i j)
      (hij : keptField w P Q κ i x = keptField w P Q κ j (x + v)) :
      o.val (x + v) = o.val x := by
    obtain ⟨hiD, hjD, hiV, hjV⟩ := h
    rw [hv i hi x hiD (by simpa [hu2] using hiV),
      hv j hj (x + v) hjD (by simpa [hu2] using hjV)]
    exact hij.symm
  have hvalue : o.val (x + v) = o.val x := by
    by_cases ph : phase w = 1
    · have hc' := hc
      simp only [PhaseCentralAgreement, if_pos ph] at hc'
      have hcases : SelectedEdge w u P Q v x 1 3 ∨ SelectedEdge w u P Q v x 4 0 ∨ SelectedEdge w u P Q v x 2 5 := by
        simpa only [ph, if_true] using hgx
      rcases hcases with h | h | h
      · apply e 1 3 (by decide) (by decide) h
        simpa [keptField, AltCorrectedNodeEven.evenCopyIdx, (first_vector_data w).1, v, vP1, vQ1] using (hc' x).symm
      · exact e 4 0 (by decide) (by decide) h (forward.2 ph x h.1 h.2.1)
      · exact e 2 5 (by decide) (by decide) h
          (turn_edge w P Q κ ht 2 5 (by decide) (by decide) x h.1 h.2.1 (forward.2 ph))
    · have hc' := hc
      simp only [PhaseCentralAgreement, if_neg ph] at hc'
      have hcases : SelectedEdge w u P Q v x 3 1 ∨ SelectedEdge w u P Q v x 0 4 ∨ SelectedEdge w u P Q v x 5 2 := by
        simpa only [ph, if_false] using hgx
      rcases hcases with h | h | h
      · apply e 3 1 (by decide) (by decide) h
        simpa [keptField, AltCorrectedNodeEven.evenCopyIdx, (first_vector_data w).1, v, vP1, vQ1] using (hc' x).symm
      · exact e 0 4 (by decide) (by decide) h (forward.1 ph x h.1 h.2.1)
      · exact e 5 2 (by decide) (by decide) h
          (turn_edge w P Q κ ht 5 2 (by decide) (by decide) x h.1 h.2.1 (forward.1 ph))
  simp [hvalue, dotS]

end FLatticePaper.Tiles.WeakAltSelectedV1
