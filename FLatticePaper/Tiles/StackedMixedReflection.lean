import FLatticePaper.Tiles.StackedHalfTurn
import FLatticePaper.Tiles.PairedGradeStrips

/-! # Half-turn transport of mixed site contacts -/

namespace FLatticePaper.Tiles.StackedMixedReflection

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles
open Standard SiteStrings

/-- A common child half-turn transports any parent-local relation preserved by both half-turns. -/
theorem reflected_pair_of_halfTurn (u v : Word) (C a b a' b' : Site) (R : Site → Site → Prop)
    (ha : C - a' = halfTurnCentre (oddTile u) + a)
    (hb : C - b' = halfTurnCentre (evenTile v) + b)
    (hturn : ∀ x y, R x y → R (halfTurn (oddTile u) x) (halfTurn (evenTile v) y))
    (hrep : ∀ z, z ∈ shift (oddTile u) a → z ∈ shift (evenTile v) b → R (z - a) (z - b))
    (z : Site) (hp : z ∈ shift (oddTile u) a') (hq : z ∈ shift (evenTile v) b') :
    R (z - a') (z - b') := by
  have hpTurn := MarksIn.halfTurn_oddTile u (z - a') (mem_shift.mp hp)
  have hqTurn := MarksIn.halfTurn_evenTile v (z - b') (mem_shift.mp hq)
  have ep : C - z - a = halfTurn (oddTile u) (z - a') := by
    change C - z - a = halfTurnCentre (oddTile u) - (z - a')
    calc
      C - z - a = (C - a') - z - a + a' := by abel
      _ = (halfTurnCentre (oddTile u) + a) - z - a + a' := by rw [ha]
      _ = halfTurnCentre (oddTile u) - (z - a') := by abel
  have eq : C - z - b = halfTurn (evenTile v) (z - b') := by
    change C - z - b = halfTurnCentre (evenTile v) - (z - b')
    calc
      C - z - b = (C - b') - z - b + b' := by abel
      _ = (halfTurnCentre (evenTile v) + b) - z - b + b' := by rw [hb]
      _ = halfTurnCentre (evenTile v) - (z - b') := by abel
  have hpRep : C - z ∈ shift (oddTile u) a := by
    apply mem_shift.mpr
    rw [ep]
    exact hpTurn
  have hqRep : C - z ∈ shift (evenTile v) b := by
    apply mem_shift.mpr
    rw [eq]
    exact hqTurn
  have hs := hrep (C - z) hpRep hqRep
  have ht := hturn _ _ hs
  have ep' : halfTurn (oddTile u) (C - z - a) = z - a' := by
    change halfTurnCentre (oddTile u) - (C - z - a) = z - a'
    calc
      halfTurnCentre (oddTile u) - (C - z - a) =
          (halfTurnCentre (oddTile u) + a) - (C - z) := by abel
      _ = (C - a') - (C - z) := by rw [← ha]
      _ = z - a' := by abel
  have eq' : halfTurn (evenTile v) (C - z - b) = z - b' := by
    change halfTurnCentre (evenTile v) - (C - z - b) = z - b'
    calc
      halfTurnCentre (evenTile v) - (C - z - b) =
          (halfTurnCentre (evenTile v) + b) - (C - z) := by abel
      _ = (C - b') - (C - z) := by rw [← hb]
      _ = z - b' := by abel
  simpa only [ep', eq'] using ht

/-- The existing paired-strand transport follows from the generic half-turn transport. -/
theorem reflected_pair (u v : Word) (C a b a' b' : Site)
    (ha : C - a' = halfTurnCentre (oddTile u) + a)
    (hb : C - b' = halfTurnCentre (evenTile v) + b)
    (hrep : ∀ z, z ∈ shift (oddTile u) a → z ∈ shift (evenTile v) b →
      StackedFormD.StackedAt u v (z - a) (z - b))
    (z : Site) (hp : z ∈ shift (oddTile u) a') (hq : z ∈ shift (evenTile v) b') :
    StackedFormD.StackedAt u v (z - a') (z - b') :=
  reflected_pair_of_halfTurn u v C a b a' b' (StackedFormD.StackedAt u v) ha hb
    (fun x y h => StackedHalfTurn.stackedAt_halfTurn u v x y h) hrep z hp hq

/-- The opposite-grade-strip relation is preserved across reflected copies. -/
theorem paired_reflected_pair (u v : Word) (C a b a' b' : Site)
    (ha : C - a' = halfTurnCentre (oddTile u) + a)
    (hb : C - b' = halfTurnCentre (evenTile v) + b)
    (hrep : ∀ z, z ∈ shift (oddTile u) a → z ∈ shift (evenTile v) b →
      PairedGradeStrips.Paired u v (z - a) (z - b))
    (z : Site) (hp : z ∈ shift (oddTile u) a') (hq : z ∈ shift (evenTile v) b') :
    PairedGradeStrips.Paired u v (z - a') (z - b') :=
  reflected_pair_of_halfTurn u v C a b a' b' (PairedGradeStrips.Paired u v) ha hb
    (fun _ _ h => PairedGradeStrips.paired_halfTurn h) hrep z hp hq

end FLatticePaper.Tiles.StackedMixedReflection
