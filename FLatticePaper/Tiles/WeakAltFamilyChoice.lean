import FLatticePaper.Tiles.JointFamilyPaper

/-! Choice of weak alternates in the joint family. -/

namespace FLatticePaper.Tiles.JointFamily

open FLatticePaper.Farey
open Standard (IsBase)

/-- A weak alternate that is retained by the tile step inherits both
lattice comparisons on that same odometer. -/
theorem lattice_on_uncorrected_weak_alternate (D : JointData) (f : Word → JSlice)
    (hf : IsJointFamily D f) (w : Word) :
    (¬ CorrectedAfterTwo w → AltLatticeOdd w (f w).waOdd) ∧
      (¬ CorrectedAfterThree w → AltLatticeEven w (f w).waEven) := by
  have hT := (hf w).1.2.2.1
  have hL := (hf w).2.2.2.2.2
  exact ⟨fun h => (hT.2.2.2.1 h).2 ▸ hL.1,
    fun h => (hT.2.2.1 h).2 ▸ hL.2⟩

/-- Replacing the weak alternate odometers leaves the standard, alternate
and L-corrected tile parent fields unchanged. -/
def withWeakAlternates (f : Word → JSlice) (o e : Word → PartialOdometer) (w : Word) : JSlice :=
  { f w with waOdd := o w, waEven := e w }

/-- At a corrected alternate child the tile decomposition can use any
weak alternate satisfying the separately verified weak-node predicates.
The base and uncorrected weak alternates are retained. -/
theorem tilePart_with_weak_alternates (D : JointData) (f : Word → JSlice)
    (hf : IsJointFamily D f) (o e : Word → PartialOdometer)
    (ho : ∀ w, ¬ CorrectedAfterTwo w → o w = (f w).waOdd)
    (he : ∀ w, ¬ CorrectedAfterThree w → e w = (f w).waEven) (w : Word) :
    let g := withWeakAlternates f o e
    TilePart D (below g w) w (g w).wOdd (g w).wEven (g w).waOdd (g w).waEven
      (g w).tOdd (g w).tEven (g w).aOdd (g w).aEven := by
  let g := withWeakAlternates f o e
  have preserved {α : Type} (get : JSlice → α)
      (hget : ∀ u, get (g u) = get (f u)) :
      (fun u => get (below g w u)) = fun u => get (below f w u) := by
    funext u
    by_cases hu : u.length < w.length <;> simp [below, hu, hget]
  change TilePart D (below g w) w (f w).wOdd (f w).wEven (o w) (e w)
    (f w).tOdd (f w).tEven (f w).aOdd (f w).aEven
  unfold TilePart
  rw [preserved JSlice.tOdd (fun _ => rfl), preserved JSlice.tEven (fun _ => rfl),
    preserved JSlice.aOdd (fun _ => rfl), preserved JSlice.aEven (fun _ => rfl),
    preserved JSlice.lOdd (fun _ => rfl), preserved JSlice.lEven (fun _ => rfl)]
  obtain ⟨hB, hP, h3, h2, hrest⟩ := (hf w).1.2.2.1
  refine ⟨?_, hP, ?_, ?_, hrest⟩
  · intro hw
    rw [ho w (fun hc => hc.1 hw), he w (fun hc => hc.1 hw)]
    exact hB hw
  · intro hw
    rw [he w hw]
    exact h3 hw
  · intro hw
    rw [ho w hw]
    exact h2 hw

end FLatticePaper.Tiles.JointFamily
