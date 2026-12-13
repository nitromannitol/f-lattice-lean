import FLatticePaper.Tiles.StackedMixedReflection
import FLatticePaper.Tiles.FixedTransport

/-! # Reflection of specified mixed-contact sides -/

namespace FLatticePaper.Tiles.FixedReflection

open FLatticePaper.Farey FLatticePaper.Tiles
open Standard SiteStrings SiteInduction
open MixedCompatEdges MixedCompatGeneral MixedCompatWalks FixedNonbase FixedTransport PairedGradeStrips

/-- A common child half-turn transports a parent-local relation to its specified reflected relation. -/
theorem reflect_relation (u v : Word) (C a b a' b' : Site) (R S : Site → Site → Prop)
    (ha : C - a' = halfTurnCentre (oddTile u) + a)
    (hb : C - b' = halfTurnCentre (evenTile v) + b)
    (hturn : ∀ x y, R x y → S (halfTurn (oddTile u) x) (halfTurn (evenTile v) y))
    (hrep : ∀ z, z ∈ shift (oddTile u) a → z ∈ shift (evenTile v) b → R (z - a) (z - b))
    (z : Site) (hp : z ∈ shift (oddTile u) a') (hq : z ∈ shift (evenTile v) b') :
    S (z - a') (z - b') := by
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

/-- Every common site of the two copies lies on the specified opposite grade strips. -/
def OnGradeSites (u v : Word) (a b : Site) (s : Side) : Prop :=
  ∀ z : Site, z ∈ shiftS ((oddTile u : Finset Site) : Set Site) a →
    z ∈ shiftS ((evenTile v : Finset Site) : Set Site) b →
      OS u s (z - a) ∧ ES v (opposite s) (z - b)

private theorem side_halfTurn (A B : Site → Prop) (X Y : Site) (s : Side) (z : Site)
    (h : onSide A B X Y s z) :
    onSide A B X Y (opposite s) (D X Y - z) := by
  have hz : D X Y - (D X Y - z) = z := by abel
  cases s
  · change A (D X Y - (D X Y - z))
    rw [hz]
    exact h
  · exact h
  · change ∃ y, B y ∧ D X Y - (D X Y - z) = mulI y + (X - (0, 1))
    rw [hz]
    exact h
  · exact h

/-- A child half-turn transports a fixed grade-side witness through the actual four offsets. -/
theorem reflect_grade (u v : Word) (C a b a' b' : Site) (s : Side)
    (ha : C - a' = halfTurnCentre (oddTile u) + a)
    (hb : C - b' = halfTurnCentre (evenTile v) + b)
    (h : OnGradeSites u v a b s) : OnGradeSites u v a' b' (opposite s) := by
  intro z hp hq
  refine reflect_relation u v C a b a' b'
    (fun x y => OS u s x ∧ ES v (opposite s) y)
    (fun x y => OS u (opposite s) x ∧ ES v (opposite (opposite s)) y) ha hb ?_ ?_ z ?_ ?_
  · intro x y hxy
    rw [MixedStripStrands.halfTurn_odd, MixedStripStrands.halfTurn_even]
    exact ⟨side_halfTurn _ _ _ _ _ _ hxy.1, side_halfTurn _ _ _ _ _ _ hxy.2⟩
  · intro x hx hy
    exact h x (by simpa only [← coe_shift, Finset.mem_coe] using hx)
      (by simpa only [← coe_shift, Finset.mem_coe] using hy)
  · simpa only [← coe_shift, Finset.mem_coe] using hp
  · simpa only [← coe_shift, Finset.mem_coe] using hq

end FLatticePaper.Tiles.FixedReflection
