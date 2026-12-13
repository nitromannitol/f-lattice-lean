import FLatticePaper.Tiles.Even233TightBounds

/-! Reduction of full connectivity to bounded local attachment to the core. -/
namespace FLatticePaper.Tiles.Even233CoreAttachment
open FLatticePaper FLatticePaper.Tiles
open Even233TightReader Even233CoreConnectivity Even233TightBounds

/-- A local test skips core cells and absent cells. -/
def neighborCheck (c : GInt) : Bool :=
  if coreRead c then true else
  if cellRead c then
    coreRead (c + gOne) || coreRead (c - gOne) || coreRead (c + gI) || coreRead (c - gI)
  else true

/-- A passing local check attaches each actual candidate cell to the core. -/
theorem neighborCheck_sound (c : GInt) (hc : c ∈ tight) (h : neighborCheck c = true) :
    c ∈ core ∨ ∃ s ∈ core, CellAdj s c := by
  cases hh : coreRead c with
  | true => exact Or.inl ((core_iff c).mpr hh)
  | false =>
    have ht := (tight_iff c).mp hc
    simp only [neighborCheck,hh,Bool.false_eq_true,↓reduceIte,ht,Bool.or_eq_true,or_assoc] at h
    rcases h with h | h | h | h
    · exact Or.inr ⟨c + gOne, (core_iff _).mpr h, Or.inr (Or.inl (by abel))⟩
    · exact Or.inr ⟨c - gOne, (core_iff _).mpr h, Or.inl (by abel)⟩
    · exact Or.inr ⟨c + gI, (core_iff _).mpr h, Or.inr (Or.inr (Or.inr (by abel)))⟩
    · exact Or.inr ⟨c - gI, (core_iff _).mpr h, Or.inr (Or.inr (Or.inl (by abel)))⟩

/-- Check the bounding-box cells of a bounded block of rows. -/
def checkRows (start count : ℕ) : Bool :=
  (List.range count).all fun y => (List.range 29).all fun x =>
    neighborCheck (((x : ℤ) - 15), (((start + y : ℕ) : ℤ) - 2))

/-- A checked row block attaches all its actual candidate cells to the core. -/
theorem checkRows_sound (start count : ℕ) (hblock : checkRows start count = true)
    (c : GInt) (hc : c ∈ tight) (hlo : (start : ℤ) - 2 ≤ c.2)
    (hhi : c.2 < ((start + count : ℕ) : ℤ) - 2) :
    c ∈ core ∨ ∃ s ∈ core, CellAdj s c := by
  obtain ⟨u,v⟩ := c
  have hb := tight_bounds (u,v) hc
  let x : ℕ := (u + 15).toNat
  let y : ℕ := (v + 2 - (start : ℤ)).toNat
  have hx : x < 29 := by dsimp [x]; omega
  have hy : y < count := by dsimp [y]; simp only [Nat.cast_add] at hhi; omega
  have heq : ((x : ℤ) - 15, ((start + y : ℕ) : ℤ) - 2) = (u,v) := by
    simp only [Prod.mk.injEq,Nat.cast_add]
    constructor <;> dsimp [x,y] <;> omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp hblock y (List.mem_range.mpr hy)) x (List.mem_range.mpr hx)
  change neighborCheck ((x : ℤ) - 15, ((start + y : ℕ) : ℤ) - 2) = true at h
  rw [heq] at h
  exact neighborCheck_sound (u,v) hc h

end FLatticePaper.Tiles.Even233CoreAttachment
