import FLatticePaper.Tiles.LOppAltZeroSigned
import FLatticePaper.Tiles.LSidesEven
import FLatticePaper.Tiles.AltParentSharedSites

/-! # The bridge of the alternate zero-run correction

The physical bridge and opposite offsets reduce to two explicit placements.
The determinant inequalities in these frames give a sufficient separation
criterion for the two standard even tiles. -/

namespace FLatticePaper.Tiles.LOppAltZeroBridge

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalAlt SurgicalDict
open CorrectedHeadColumn CorrectedCellsBands

/-- At an exit by one, the bridge is the positive first-row even copy in
the local L frame. -/
theorem bridge_local_offset (v : Word) :
    TileHalfTurnL.eBridgePos (v ++ [Digit.one]) true =
      q0Off (v ++ [Digit.one]) .q1Plus := by
  let u := v ++ [Digit.one]
  have hstrip : stripTrailing Digit.three u = u := by
    simp [u, JointRot.stripTrailing_snoc]
  have hcount : trailingCount Digit.three u = 0 := by
    simp [u, JointRot.trailingCount_snoc]
  change evenLInitOff u true + altOff (stripTrailing Digit.three u)
      ((trailingCount Digit.three u : ℤ) •
          (evenKCoeff (W1Odd u) true (decide ((stripTrailing Digit.three u).getLast? = some Digit.two))).1 +
        (evenKCoeff (W1Odd u) true (decide ((stripTrailing Digit.three u).getLast? = some Digit.two))).2.1) = _
  rw [hstrip, hcount]
  simp only [Nat.cast_zero, zero_smul, zero_add]
  simpa only [if_true] using
    (LSidesEven.bridge_off u true (decide (u.getLast? = some Digit.two)))

/-- The physical bridge offset, in the two phases. -/
theorem bridge_physical_offset (v : Word) :
    let u := v ++ [Digit.one]
    evenOff u true true + TileHalfTurnL.eBridgePos u true =
      if W1Odd u then vP1 u + vP1 u else 0 := by
  have hOff (u : Word) : evenOff u true true = if W1Odd u then vP1 u else 0 := by
    have hPhase := ConnectedAltL.W1Odd_snoc_three u
    have hAxis : vP1 (u ++ [Digit.three]) = vP1 u := by
      simp [vP1, parentsAt_append_singleton, Parents.step]
    cases h : W1Odd u <;>
      simp [evenOff, altQ0Coeff, hPhase, h, altOff, coeffOff, hAxis]
  dsimp only
  rw [bridge_local_offset v, hOff]
  cases h : W1Odd (v ++ [Digit.one]) <;>
    simp [q0Off, offsetQ0, h]

/-- The physical opposite standard offset, in the same two phases. -/
theorem opposite_physical_offset (u : Word) :
    CorrectedLQ.offQ (u ++ [Digit.three]) false =
      if W1Odd u then vP2 u else vP1 u + vP2 u := by
  have hw : W1Odd (u ++ [Digit.three]) = W1Odd u := ConnectedAltL.W1Odd_snoc_three u
  cases h : W1Odd u <;> apply Prod.ext
  all_goals simp [CorrectedLQ.offQ, altOff, coeffOff, altQ0Coeff, hw, h,
    vP1, vP2, vQ1, vQ2, parentsAt_append_singleton, Parents.step,
    Parents.current, Parents.combine, texV1Odd, texV1Even, texV2]

/-- The phase-dependent determinant inequalities suffice to exclude a
physical bridge--opposite intersection. -/
theorem disjoint_of_transverse_inequalities (v : Word)
    (hsep : let u := v ++ [Digit.one]
      if W1Odd u then
        ∀ b ∈ evenTile v, ∀ q ∈ evenTile u,
          CorrectedCellsBands.cross q (vP2 u) <
            CorrectedCellsBands.cross (vP1 u + vP1 u + b) (vP2 u)
      else
        ∀ b ∈ evenTile v, ∀ q ∈ evenTile u,
          CorrectedCellsBands.cross b (vP2 u) <
            CorrectedCellsBands.cross (vP1 u + q) (vP2 u)) :
    let u := v ++ [Digit.one]
    ∀ z : Site,
      z - (evenOff u true true + TileHalfTurnL.eBridgePos u true) ∈ evenTile v →
      z - CorrectedLQ.offQ (u ++ [Digit.three]) false ∈ evenTile u → False := by
  dsimp only at hsep ⊢
  let u := v ++ [Digit.one]
  change ∀ z : Site,
    z - (evenOff u true true + TileHalfTurnL.eBridgePos u true) ∈ evenTile v →
    z - CorrectedLQ.offQ (u ++ [Digit.three]) false ∈ evenTile u → False
  intro z hb hq
  have hB := bridge_physical_offset v
  have hQ := opposite_physical_offset u
  dsimp only [u] at hQ
  cases h : W1Odd (v ++ [Digit.one])
  · simp only [h, Bool.false_eq_true, if_false] at hB hQ hsep
    rw [hB] at hb
    rw [hQ] at hq
    have hi := hsep (z - 0) hb (z - (vP1 u + vP2 u)) hq
    have eq : vP1 u + (z - (vP1 u + vP2 u)) = z - vP2 u := by abel
    rw [eq] at hi
    simp only [sub_zero, CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub] at hi
    nlinarith
  · simp only [h, if_true] at hB hQ hsep
    rw [hB] at hb
    rw [hQ] at hq
    have hi := hsep (z - (vP1 u + vP1 u)) hb (z - vP2 u) hq
    have eq : vP1 u + vP1 u + (z - (vP1 u + vP1 u)) = z := by abel
    rw [eq] at hi
    simp only [CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub] at hi
    nlinarith

end FLatticePaper.Tiles.LOppAltZeroBridge
