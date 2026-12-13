import FLatticePaper.Tiles.FixedNonbase
import FLatticePaper.Tiles.RotationOffsets
import FLatticePaper.Tiles.StackedStripRotation

/-! # Fixed mixed-pair transport through actual standard-copy rotations -/

namespace FLatticePaper.Tiles.FixedTransport

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteStrings SiteInduction SurgicalWeak
open ChildGlue ClosedPathAssembly ClosedPathCycle MixedOverlapStrings MixedCompatEdges MixedCompatWalks
open MixedCompatGeneral FixedNonbase RotationOffsets StackedStripRotation

/-- The two local sites belong to one specified pair of strands. -/
def StrandPair (u v : Word) (k l : Fin 4) (x y : Site) : Prop :=
  x ∈ oddStr u k ∧ y ∈ evenStr v l

/-- Transport one fixed strand pair through the actual normalized offset formulas.
The local strand-rotation law is an explicit input. -/
theorem rotate_one_pair (u v : Word) (child : Fraction) (a b a' b' : Site)
    (k l k' l' : Fin 4)
    (ha' : a' = mulI b + tF (fracEven v) - tF child)
    (hb' : b' = mulI a + tF (fracOdd u) - tF child)
    (hrotate : ∀ x y, StrandPair u v k l x y →
      StrandPair (swapW v) (swapW u) k' l'
        (mulI y - tF (fracEven v)) (mulI x - tF (fracOdd u)))
    (hsource : OnSites u v a b k l) : OnSites (swapW v) (swapW u) a' b' k' l' := by
  have h := RotationOffsets.pair_transport
    (fracOdd u) (fracEven v) child (oddTile u) (evenTile v)
    (oddTile (swapW v)) (evenTile (swapW u)) [a] [b] [a'] [b']
    (StrandPair u v k l) (StrandPair (swapW v) (swapW u) k' l')
    (rot_standard_tiles u).1 (rot_standard_tiles v).2
    (by
      intro c hc
      simp only [List.mem_singleton] at hc
      subst c
      exact ⟨b, by simp, ha'⟩)
    (by
      intro c hc
      simp only [List.mem_singleton] at hc
      subst c
      exact ⟨a, by simp, hb'⟩)
    hrotate
    (by
      intro c hc d hd z hp hq
      simp only [List.mem_singleton] at hc hd
      subst c
      subst d
      apply hsource z
      · simpa only [← coe_shift, Finset.mem_coe] using hp
      · simpa only [← coe_shift, Finset.mem_coe] using hq)
  intro z hp hq
  apply h a' (by simp) b' (by simp) z
  · simpa only [← coe_shift, Finset.mem_coe] using hp
  · simpa only [← coe_shift, Finset.mem_coe] using hq

/-- The even-child indexed pair turns to the corresponding actual odd-child indexed pair. -/
theorem even_pair_to_odd (w u v : Word) (hr : regsAt w = (some u, some v))
    (i : Fin 4) (j : Fin 2) (k l k' l' : Fin 4)
    (hrotate : ∀ x y, StrandPair u v k l x y →
      StrandPair (swapW v) (swapW u) k' l'
        (mulI y - tF (fracEven v)) (mulI x - tF (fracOdd u)))
    (hsource : OnSites u v ((evenP w).getD i 0) ((evenQ w).getD j 0) k l) :
    OnSites (swapW v) (swapW u)
      ((oddP (swapW w)).getD (evenQToOddP (phase w == 1) j) 0)
      ((oddQ (swapW w)).getD (evenPToOddQ (phase w == 1) i) 0) k' l' := by
  have hp := (WeakStepAssembly.regsAt_parents w).1 u (by rw [hr])
  have hq := (WeakStepAssembly.regsAt_parents w).2 v (by rw [hr])
  apply rotate_one_pair u v ((parentsAt w).current .even) _ _ _ _ k l k' l'
  · simpa only [hq] using evenQ_to_oddP w j
  · simpa only [hp] using evenP_to_oddQ w i
  · exact hrotate
  · exact hsource

/-- The odd-child indexed pair turns to the corresponding actual even-child indexed pair. -/
theorem odd_pair_to_even (w u v : Word) (hr : regsAt w = (some u, some v))
    (i : Fin 2) (j : Fin 4) (k l k' l' : Fin 4)
    (hrotate : ∀ x y, StrandPair u v k l x y →
      StrandPair (swapW v) (swapW u) k' l'
        (mulI y - tF (fracEven v)) (mulI x - tF (fracOdd u)))
    (hsource : OnSites u v ((oddP w).getD i 0) ((oddQ w).getD j 0) k l) :
    OnSites (swapW v) (swapW u)
      ((evenP (swapW w)).getD (oddQToEvenP (phase w == 1) j) 0)
      ((evenQ (swapW w)).getD (oddPToEvenQ (phase w == 1) i) 0) k' l' := by
  have hp := (WeakStepAssembly.regsAt_parents w).1 u (by rw [hr])
  have hq := (WeakStepAssembly.regsAt_parents w).2 v (by rw [hr])
  apply rotate_one_pair u v ((parentsAt w).current .odd) _ _ _ _ k l k' l'
  · simpa only [hq] using oddQ_to_evenP w j
  · simpa only [hp] using oddP_to_evenQ w i
  · exact hrotate
  · exact hsource

/-- The index of a named grade side in the strand order. -/
def sideIndex : Side → Fin 4
  | .hPlus => 0
  | .hMinus => 2
  | .vPlus => 3
  | .vMinus => 1

private theorem stringSide_sideIndex (s : Side) : stringSide (sideIndex s) = s := by
  cases s <;> rfl

/-- A fixed opposite-grade pair rotates to a fixed pair of actual strands. -/
theorem fixed_grade_rotate (u v : Word) (s : Side) (x y : Site)
    (hp : OS u s x) (hq : ES v (opposite s) y) :
    StrandPair (swapW v) (swapW u)
      (sideIndex (turnSide (opposite s))) (sideIndex (turnSide s))
      (turnSite (fracEven v) y) (turnSite (fracOdd u) x) := by
  have hp' := even_strip_rotate v (opposite s) y hq
  have hq' := odd_strip_rotate u s x hp
  exact ⟨StackedFormD.strand_odd StackedFormD.verticalStrands (swapW v) _ _
      (by simpa only [stringSide_sideIndex] using hp'),
    StackedFormD.strand_even StackedFormD.verticalStrands (swapW u) _ _
      (by simpa only [stringSide_sideIndex] using hq')⟩


/-- A fixed grade-side witness on a full placed intersection turns into one fixed strand pair. -/
theorem rotate_fixed_grade_pair (u v : Word) (child : Fraction) (a b a' b' : Site)
    (s : Side)
    (ha' : a' = mulI b + tF (fracEven v) - tF child)
    (hb' : b' = mulI a + tF (fracOdd u) - tF child)
    (hsource : ∀ z : Site,
      z ∈ shiftS ((oddTile u : Finset Site) : Set Site) a →
      z ∈ shiftS ((evenTile v : Finset Site) : Set Site) b →
        OS u s (z-a) ∧ ES v (opposite s) (z-b)) :
    OnSites (swapW v) (swapW u) a' b'
      (sideIndex (turnSide (opposite s))) (sideIndex (turnSide s)) := by
  have h := RotationOffsets.pair_transport
    (fracOdd u) (fracEven v) child (oddTile u) (evenTile v)
    (oddTile (swapW v)) (evenTile (swapW u)) [a] [b] [a'] [b']
    (fun x y => OS u s x ∧ ES v (opposite s) y)
    (StrandPair (swapW v) (swapW u)
      (sideIndex (turnSide (opposite s))) (sideIndex (turnSide s)))
    (rot_standard_tiles u).1 (rot_standard_tiles v).2
    (by
      intro c hc
      simp only [List.mem_singleton] at hc
      subst c
      exact ⟨b, by simp, ha'⟩)
    (by
      intro c hc
      simp only [List.mem_singleton] at hc
      subst c
      exact ⟨a, by simp, hb'⟩)
    (by
      intro x y hg
      exact fixed_grade_rotate u v s x y hg.1 hg.2)
    (by
      intro c hc d hd z hp hq
      simp only [List.mem_singleton] at hc hd
      subst c
      subst d
      apply hsource z
      · simpa only [← coe_shift, Finset.mem_coe] using hp
      · simpa only [← coe_shift, Finset.mem_coe] using hq)
  intro z hp hq
  apply h a' (by simp) b' (by simp) z
  · simpa only [← coe_shift, Finset.mem_coe] using hp
  · simpa only [← coe_shift, Finset.mem_coe] using hq


/-- Rotating a fixed grade-side witness yields one opposite pair on the entire target intersection. -/
theorem rotate_fixed_grade_sites (u v : Word) (child : Fraction) (a b a' b' : Site)
    (s : Side)
    (ha' : a' = mulI b + tF (fracEven v) - tF child)
    (hb' : b' = mulI a + tF (fracOdd u) - tF child)
    (hsource : ∀ z : Site,
      z ∈ shiftS ((oddTile u : Finset Site) : Set Site) a →
      z ∈ shiftS ((evenTile v : Finset Site) : Set Site) b →
        OS u s (z-a) ∧ ES v (opposite s) (z-b)) :
    FixedSites (swapW v) (swapW u) a' b' := by
  have h := rotate_fixed_grade_pair u v child a b a' b' s ha' hb' hsource
  cases s
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

end FLatticePaper.Tiles.FixedTransport
