import FLatticePaper.Tiles.CorrectedChildColumns
import FLatticePaper.Tiles.StdHalfTurnCentre
import FLatticePaper.Tiles.TileHalfTurnL

/-! # The feet when the prefix before the threes is non-base

The stems and bridge are standard pieces of even tiles along the chain of threes.
Each tile embeds in the next at the same phase-dependent offset. -/

namespace FLatticePaper.Tiles.CorrectedLQNonbaseFeet

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps SurgicalWeak
open CorrectedChildColumns TileHalfTurnStd TileHalfTurnL

private abbrev run (w : Word) (k : ℕ) := w ++ List.replicate k Digit.three
private abbrev stepOff (w : Word) : Site := if W1Odd w then vP1 w else 0

private theorem snoc (w : Word) (k : ℕ) : run w (k + 1) = run w k ++ [Digit.three] := by
  simp [List.replicate_succ', List.append_assoc]

private theorem run_nonbase (w : Word) (hw : ¬ IsBase w) (k : ℕ) : ¬ IsBase (run w k) := by
  rintro (h | h | h)
  · exact hw (Or.inl (List.append_eq_nil_iff.mp h).1)
  · exact hw (Or.inr (Or.inl fun d hd => h d (List.mem_append_left _ hd)))
  · exact hw (Or.inr (Or.inr fun d hd => h d (List.mem_append_left _ hd)))

private theorem phase_run (w : Word) (k : ℕ) : W1Odd (run w k) = W1Odd w :=
  JointRot.W1Odd_append_replicate _ _ _ (by decide)

private theorem odd_register (w : Word) (k : ℕ) :
    (regsAt (run w k)).1 = (regsAt w).1 := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [snoc, WeakStepPaper.regsAt_snoc]
    exact ih

private theorem even_embed (w : Word) (hw : ¬ IsBase w) (k : ℕ) :
    shift (evenTile (run w k)) (stepOff w) ⊆ evenTile (run w (k+1)) := by
  have hE : (stateAt (run w (k+1))).tEven = evenTile (run w k) := by
    rw [snoc, tEven_snoc_three]
  have hA := (CorrectedHeadColumn.three_periods w (k+1)).1
  have ht := evenTile_eq_of_not_base (run_nonbase w hw (k+1))
  rw [← W1Odd, phase_run, hE] at ht
  rw [ht]
  change vP1 (run w (k+1)) = _ at hA
  cases h : W1Odd w
  · simp only [stepOff, h, Bool.false_eq_true, if_false, AltRotStep.shift_zero, evenChildB]
    intro z hz
    simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hz))))
  · have hOff : stepOff w = texV1Odd (parentsAt (run w (k+1))).odd := by
      simp only [stepOff, h, if_true]
      exact hA.symm
    rw [hOff]
    simp only [evenChildB]
    intro z hz
    simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hz))))

private theorem shift_subset {A B : Tile} (hs : A ⊆ B) (v : Site) :
    shift A v ⊆ shift B v :=
  fun _ hz => mem_shift.mpr (hs (mem_shift.mp hz))

private theorem even_embed_run (w : Word) (hw : ¬ IsBase w) {t k : ℕ} (ht : t ≤ k) :
    shift (evenTile (run w t)) ((↑(k-t) : ℤ) • stepOff w) ⊆ evenTile (run w k) := by
  induction ht with
  | refl => simp [AltRotStep.shift_zero]
  | @step k ht ih =>
    have h := (shift_subset ih (stepOff w)).trans (even_embed w hw k)
    rw [shift_shift] at h
    rw [show (k+1)-t = (k-t)+1 from Nat.succ_sub ht, Nat.cast_add, Nat.cast_one,
      add_smul, one_smul]
    exact h

private theorem stem_in (w p : Word) (hw : ¬ IsBase w) (hp : (regsAt w).1 = some p) (t : ℕ) :
    shift (oddTile p) (if W1Odd w then 0 else vQ1 (run w t)) ⊆ evenTile (run w t) := by
  have hreg : (regsAt (run w t)).1 = some p := (odd_register w t).trans hp
  have hP : (stateAt (run w t)).tOdd = oddTile p :=
    (WeakStepPaper.regsAt_tiles _).1 _ hreg
  rw [evenTile_eq_of_not_base (run_nonbase w hw _), ← W1Odd, phase_run, hP]
  cases h : W1Odd w <;>
    simp only [if_true, if_false, Bool.false_eq_true, AltRotStep.shift_zero, evenChildB, vQ1]
  all_goals
    intro z hz
    simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inr hz)))

private theorem bridge_in (w q : Word) (hw : ¬ IsBase w) (hq : (regsAt w).2 = some q) :
    shift (evenTile q) (stepOff w) ⊆ evenTile w := by
  have hQ := (WeakStepPaper.regsAt_tiles w).2.2.1 q hq
  rw [evenTile_eq_of_not_base hw, ← W1Odd, hQ]
  cases h : W1Odd w <;>
    simp only [stepOff, h, if_true, if_false, Bool.false_eq_true, AltRotStep.shift_zero, evenChildB, vP1]
  all_goals
    intro z hz
    simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hz))))

private theorem stem_pos (u w : Word) (k j : ℕ)
    (he : run w k = u) (hpre : stripTrailing Digit.three u = w) (hj : j ≤ k) :
    FLatticePaper.Tiles.ConnectedAltL.eStemPos u true j =
      (if W1Odd w then 0 else vQ1 (run w (k-j))) + ((j : ℤ) • stepOff w) := by
  have hphase : W1Odd u = W1Odd w := he ▸ phase_run w k
  have hVk : vQ1 u = vQ1 w + (k : ℤ) • vP1 w :=
    he ▸ (CorrectedHeadColumn.three_periods w k).2.2.1
  have hVj : vQ1 (run w (k-j)) = vQ1 w + ((k-j : ℕ) : ℤ) • vP1 w :=
    (CorrectedHeadColumn.three_periods w (k-j)).2.2.1
  unfold FLatticePaper.Tiles.ConnectedAltL.eStemPos
  simp only [hphase, hpre, evenLInitOff, if_true, q0Off, SurgicalDict.offsetQ0]
  cases h : W1Odd w <;> apply Prod.ext <;>
    simp [h, hVk, hVj, stepOff, altOff, SurgicalAlt.coeffOff, evenKCoeff, Nat.cast_sub hj] <;> ring

private theorem bridge_pos (u w : Word) (k : ℕ)
    (he : run w k = u) (hpre : stripTrailing Digit.three u = w)
    (hk : trailingCount Digit.three u = k) :
    eBridgePos u true = stepOff w + (k : ℤ) • stepOff w := by
  have hphase : W1Odd u = W1Odd w := he ▸ phase_run w k
  have hVk : vQ1 u = vQ1 w + (k : ℤ) • vP1 w :=
    he ▸ (CorrectedHeadColumn.three_periods w k).2.2.1
  unfold eBridgePos
  simp only [hphase, hpre, hk, evenLInitOff, if_true, q0Off, SurgicalDict.offsetQ0]
  cases h : W1Odd w <;> apply Prod.ext <;>
    simp [h, hVk, stepOff, altOff, SurgicalAlt.coeffOff, evenKCoeff] <;> ring

private theorem reflect_subset (u : Word) (A : Tile) (D x y : Site)
    (hD : SiteStrings.halfTurnCentre A = D) (hA : ∀ z ∈ A, SiteStrings.halfTurn A z ∈ A)
    (hoff : y = cEven (SiteInduction.curE u) - D - x)
    (hx : shift A x ⊆ evenTile u) : shift A y ⊆ evenTile u := by
  intro z hz
  have hC : SiteStrings.halfTurnCentre (evenTile u) = cEven (SiteInduction.curE u) :=
    StdHalfTurnCentre.stdCentre_even u
  have hm := hA _ (mem_shift.mp hz)
  change SiteStrings.halfTurnCentre A - (z-y) ∈ A at hm
  have he : SiteStrings.halfTurn (evenTile u) z - x = SiteStrings.halfTurnCentre A - (z-y) := by
    change SiteStrings.halfTurnCentre (evenTile u) - z - x = _
    rw [hC, hD, hoff]
    abel
  have ht := MarksIn.halfTurn_evenTile u _ (hx (mem_shift.mpr (he.symm ▸ hm)))
  simpa [SiteStrings.halfTurn, sub_sub_cancel] using ht

/-- The stems and bridge of either even correction lie in its standard tile if the prefix is non-base. -/
theorem evenFoot_subset (u : Word) (hn : ¬ IsBase (stripTrailing Digit.three u)) (plus : Bool) :
    evenFoot u plus ⊆ evenTile u := by
  let w := stripTrailing Digit.three u
  let k := trailingCount Digit.three u
  have he : run w k = u := JointRot.strip_append_replicate _ _
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := JointRot.regs_some w hn
  have hP := (JointRot.parents_of_regs w).1 p hp
  have hQ := (JointRot.parents_of_regs w).2 q hq
  have hdouble : (!w.isEmpty && w.all (fun d => decide (d = Digit.two))) = false := by
    cases h : (!w.isEmpty && w.all (fun d => decide (d = Digit.two)))
    · rfl
    · exfalso
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      exact hn (Or.inr (Or.inr h.2))
  intro z hz
  obtain ⟨piece, hm, hz⟩ := JointGlue.mem_pieceUnion.mp hz
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    have hj : j ≤ k := Nat.le_of_lt_succ (List.mem_range.mp hj)
    let off := FLatticePaper.Tiles.ConnectedAltL.eStemPos u
    have hpos : shift (oddTile p) (off true j) ⊆ evenTile u := by
      rw [show off true j = _ from stem_pos u w k j he rfl hj, ← shift_shift, ← he]
      have hd : k-(k-j) = j := by omega
      have h := even_embed_run w hn (show k-j ≤ k by omega)
      rw [hd] at h
      exact (shift_subset (stem_in w p hn hp (k-j)) _).trans h
    have hf (b : Bool) : (JointRot.eStem cellData (fun v => domOdo (oddTile v))
        (fun v => domOdo (evenTile v)) u b j).placed = shift (oddTile p) (off b j) := by
      change shift (regOdo cellData (fun v => domOdo (oddTile v))
        (fun v => domOdo (evenTile v)) (regsAt w).1 true).dom _ = _
      rw [hp]
      rfl
    rw [hf] at hz
    cases plus
    · have hD : SiteStrings.halfTurnCentre (oddTile p) = cOdd (parentsAt w).odd := by
        rw [StdHalfTurnCentre.stdCentre_odd p]
        change cOdd ((parentsAt p).current .odd) = _
        rw [hP]
      exact reflect_subset u _ _ _ _ hD (MarksIn.halfTurn_oddTile p) (eStem_rel u j) hpos hz
    · exact hpos hz
  · unfold JointRot.eMid at hm
    change piece ∈ (if (!w.isEmpty && w.all (fun d => decide (d = Digit.two))) && _ then [] else [_]) ++
      (if !w.isEmpty && w.all (fun d => decide (d = Digit.two)) then [_] else []) at hm
    simp only [hdouble, Bool.false_and, Bool.false_eq_true, if_false, List.append_nil, List.mem_singleton] at hm
    subst piece
    change z ∈ shift (regOdo cellData (fun v => domOdo (oddTile v))
      (fun v => domOdo (evenTile v)) (regsAt w).2 false).dom (eBridgePos u plus) at hz
    rw [hq] at hz
    change z ∈ shift (evenTile q) (eBridgePos u plus) at hz
    have hpos : shift (evenTile q) (eBridgePos u true) ⊆ evenTile u := by
      rw [bridge_pos u w k he rfl rfl, ← shift_shift, ← he]
      have h := even_embed_run w hn (Nat.zero_le k)
      rw [Nat.sub_zero, show run w 0 = w by simp [run]] at h
      exact (shift_subset (bridge_in w q hn hq) _).trans h
    cases plus
    · have hD : SiteStrings.halfTurnCentre (evenTile q) = cEven (parentsAt w).even := by
        rw [StdHalfTurnCentre.stdCentre_even q]
        change cEven ((parentsAt q).current .even) = _
        rw [hQ]
      exact reflect_subset u _ _ _ _ hD (MarksIn.halfTurn_evenTile q) (eBridge_rel u) hpos hz
    · exact hpos hz

end FLatticePaper.Tiles.CorrectedLQNonbaseFeet
