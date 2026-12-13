import FLatticePaper.Tiles.CorrectedLQContactBand
import FLatticePaper.Tiles.CorrectedLQHeadVertices
import FLatticePaper.Tiles.CorrectedLQOppTie
import FLatticePaper.Tiles.StdHalfTurnCentre

/-! # A last head meets its adjacent even copy

The placement of a canonical head vertex and the determinant bounds give the
contact in the positive correction. Half-turning the head and the even tile gives
the contact in the other sign. -/

namespace FLatticePaper.Tiles.CorrectedLQHeadContact

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily CorrectedLQ CorrectedLQFam LCorrecProps SurgicalWeak

private theorem reflect_even (u : Word) (y : Site) (hy : y ∈ evenTile u) :
    TileHalfTurnStd.cEven (SiteInduction.curE u) - y ∈ evenTile u := by
  have h := MarksIn.halfTurn_evenTile u y hy
  change SiteStrings.halfTurnCentre (evenTile u) - y ∈ evenTile u at h
  rw [StdHalfTurnCentre.stdCentre_even] at h
  exact h

private theorem last_head_eq (u v : Word) (s : Digit) (hs : s ≠ Digit.three)
    (hstrip : stripTrailing Digit.three u = v ++ [s]) (b : Bool) :
    lastHeadCells u b =
      shift (altOddT v) (FLatticePaper.Tiles.ConnectedAltL.eHeadPos u b (lastIdx u)) := by
  have hregs : (regsAt (v ++ [s])).1 = some v := by
    rw [WeakStepPaper.regsAt_snoc]
    cases s <;> first | rfl | exact (hs rfl).elim
  apply Finset.ext
  intro y
  rw [lastHeadCells, JointRot.mem_placed, mem_shift]
  change (y - FLatticePaper.Tiles.ConnectedAltL.eHeadPos u b (lastIdx u)) ∈
      (regOdo cellData (fun w => domOdo (altOddT w)) (fun w => domOdo (altEvenT w))
        (regsAt (stripTrailing Digit.three u)).1 true).dom ↔ _
  rw [hstrip, hregs]
  rfl

private theorem last_head_reflect (u v : Word) (s : Digit) (hs : s ≠ Digit.three)
    (hstrip : stripTrailing Digit.three u = v ++ [s]) (y : Site) (hy : y ∈ lastHeadCells u true) :
    TileHalfTurnStd.cEven (SiteInduction.curE u) - y ∈ lastHeadCells u false := by
  rw [last_head_eq u v s hs hstrip, mem_shift] at hy ⊢
  rw [TileHalfTurnL.eHead_rel u v s hs hstrip (lastIdx u)]
  have h := CorrectedLQHeadVertices.altOddT_reflect _ _ hy
  convert h using 1
  abel

private theorem odd_num (v : Word) (s : Digit) (k : ℕ) (hs : s ≠ Digit.three) :
    1 ≤ (parentsAt (v ++ [s] ++ List.replicate k Digit.three)).odd.num := by
  rw [JointRot.parents_append_threes, parentsAt_append_singleton]
  have h : 0 < ((parentsAt v).current .odd).num := ((parentsAt_valid v).current_interior .odd).1
  cases s
  · exact (by omega : 1 ≤ ((parentsAt v).current .odd).num)
  · exact (by omega : 1 ≤ ((parentsAt v).current .odd).num)
  · exact (hs rfl).elim

/-- The last head meets both the even tile and its adjacent alternate translate. -/
theorem last_head_contact (u : Word) (hdef : EvenLDefined u) (plus : Bool) :
    ∃ y ∈ lastHeadCells u plus, y ∈ evenTile u ∧
      y - adjAlt (u ++ [Digit.three]) plus ∈ evenTile u := by
  obtain ⟨v,s,k,hs,rfl⟩ := hdef
  let u := v ++ [s] ++ List.replicate k Digit.three
  let U := texV1Even (SiteInduction.curE u)
  let V := texV2 (SiteInduction.curE u)
  let B := vP2 u
  let C := TileHalfTurnStd.cEven (SiteInduction.curE u)
  let y := if W1Odd u then C else V-B
  have hdefC : C = U+V+(1,-1) := rfl
  have hY : y ∈ lastHeadCells u true := CorrectedLQHeadVertices.last_head_vertex v s k hs
  have hU : vQ1 (u ++ [Digit.three]) = U := by
    rw [vQ1, parentsAt_append_singleton]
    rfl
  have hB : vP2 (u ++ [Digit.three]) = B := by
    rw [vP2, parentsAt_append_singleton]
    rfl
  have adj : adjAlt (u ++ [Digit.three]) true = (if W1Odd u then U else -U)+B := by
    rw [adjAlt, hU, hB, ConnectedAltL.W1Odd_snoc_three]
    cases W1Odd u <;> rfl
  have ht := CorrectedLQContactBand.contact_points u (odd_num v s k hs)
  have hsitelaws : y ∈ evenTile u ∧ y-adjAlt (u ++ [Digit.three]) true ∈ evenTile u := by
    cases hphase : W1Odd u
    · have h := ht.2 hphase
      have hy : y = C-(U+B+(1,-1)) := by
        change (if W1Odd u then C else V-B) = _
        simp only [hphase, Bool.false_eq_true, if_false]
        rw [hdefC]
        abel
      have hx : y-adjAlt (u ++ [Digit.three]) true = C-((2 : ℤ) • B+(1,-1)) := by
        rw [hy, adj]
        simp only [hphase, Bool.false_eq_true, if_false]
        abel
      exact ⟨hy.symm ▸ reflect_even u _ h.2, hx.symm ▸ reflect_even u _ h.1⟩
    · have hy : y = C := by simp [y,hphase]
      have hx : y-adjAlt (u ++ [Digit.three]) true = C-(U+B) := by
        simp [hy,adj,hphase]
      have h0 := CommonExtWitness.zero_mem_evenTile u
      change (0 : Site) ∈ evenTile u at h0
      have h := reflect_even u 0 h0
      rw [sub_zero] at h
      exact ⟨hy.symm ▸ h, hx.symm ▸ reflect_even u _ (ht.1 hphase)⟩
  cases plus
  · refine ⟨C-y, last_head_reflect u v s hs (JointRot.strip_of_defined _ _ hs v k) y hY,
      reflect_even u y hsitelaws.1, ?_⟩
    have hx : C-y-adjAlt (u ++ [Digit.three]) false = C-(y-adjAlt (u ++ [Digit.three]) true) := by
      simp [adjAlt]
      abel
    rw [hx]
    exact reflect_even u _ hsitelaws.2
  · exact ⟨y,hY,hsitelaws⟩

/-- The short correction, its opposite correction, and the opposite Q copy have a common site. -/
theorem opp_tie : CorrectedLQOppAlt.OppTie := by
  intro u hu _ h3 plus
  obtain ⟨y, hh, _, hq⟩ := last_head_contact u hu (!plus)
  exact CorrectedLQOppTie.tie_of_last_head u h3 plus y hh hq

end FLatticePaper.Tiles.CorrectedLQHeadContact
