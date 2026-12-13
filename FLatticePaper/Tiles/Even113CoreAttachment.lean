import FLatticePaper.Tiles.Even113CoreConnectivity
import FLatticePaper.Tiles.Even113TightTriple

/-! Reduction of candidate connectivity to local adjacency to the six-copy core. -/
namespace FLatticePaper.Tiles.Even113CoreAttachment
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause Even113TightReconstruction Even113PlacedMembership
open Even113ArithmeticReader Even113CoreReader Even113CoreConnectivity Even113TightTriple

/-- Cell reconstruction is monotone in its corner-site set. -/
theorem cellTile_mono {S R : Finset GInt} (h : S ⊆ R) : cellTileOf S ⊆ cellTileOf R := by
  intro c hc
  exact (SubCriteria.mem_cellTileOf_iff R c).mpr
    (Finset.Subset.trans ((SubCriteria.mem_cellTileOf_iff S c).mp hc) h)

/-- A shifted parent core lies in any reconstruction containing its shifted sites. -/
theorem shifted_core_subset (S R : Finset GInt) (v : GInt) (h : shift S v ⊆ R) :
    shift (cellTileOf S) v ⊆ cellTileOf R := by
  change (cellTileOf S).image (· + v) ⊆ cellTileOf R
  rw [← SeamSymm.cellTileOf_shift]
  exact cellTile_mono h

set_option maxRecDepth 8192 in
/-- The six connected cores lie in the actual tight candidate. -/
theorem core_subset : core ⊆ tight := by
  have hA : shift oddParent (17,7) ⊆ required := by
    intro z hz
    exact (Even113PlacedMembership.required_iff z).mpr (Or.inl (mem_shift.mp hz))
  have hB : shift oddParent (-30,24) ⊆ required := by
    intro z hz
    exact (Even113PlacedMembership.required_iff z).mpr (Or.inr (Or.inl (mem_shift.mp hz)))
  have hC : shift evenParent 0 ⊆ required := by
    intro z hz
    exact (Even113PlacedMembership.required_iff z).mpr (Or.inr (Or.inr (Or.inl (by simpa using (mem_shift.mp hz)))))
  have hD : shift evenParent (-20,0) ⊆ required := by
    intro z hz
    exact (Even113PlacedMembership.required_iff z).mpr (Or.inr (Or.inr (Or.inr (Or.inl (mem_shift.mp hz)))))
  have hE : shift evenParent (7,11) ⊆ required := by
    intro z hz
    exact (Even113PlacedMembership.required_iff z).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_shift.mp hz))))))
  have hF : shift evenParent (-13,11) ⊆ required := by
    intro z hz
    exact (Even113PlacedMembership.required_iff z).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_shift.mp hz))))))
  change core ⊆ cellTileOf required
  simp only [core,Finset.union_subset_iff]
  exact ⟨⟨⟨⟨⟨shifted_core_subset _ _ _ hA,shifted_core_subset _ _ _ hB⟩,
    shifted_core_subset _ _ _ hC⟩,shifted_core_subset _ _ _ hD⟩,
    shifted_core_subset _ _ _ hE⟩,shifted_core_subset _ _ _ hF⟩

/-- A local test skips core cells, the previously checked gap, and absent cells. -/
def neighborCheck (c : GInt) : Bool :=
  if coreRead c then true else
  if c = (-10,0) then true else
  if cellRead c then
    coreRead (c + gOne) || coreRead (c - gOne) || coreRead (c + gI) || coreRead (c - gI)
  else true

/-- A passing local check attaches each actual candidate cell to the core. -/
theorem neighborCheck_sound (c : GInt) (hc : c ∈ tight) (h : neighborCheck c = true) :
    c ∈ core ∨ ∃ s ∈ core, CellAdj s c := by
  cases hh : coreRead c with
  | true => exact Or.inl ((core_iff c).mpr hh)
  | false =>
    have hgap : c ≠ (-10,0) := by
      intro he
      subst c
      exact row_zero_gap.2.1 hc
    have ht := (tight_iff c).mp hc
    simp only [neighborCheck,hh,Bool.false_eq_true,↓reduceIte,hgap,ht,Bool.or_eq_true,or_assoc] at h
    rcases h with h | h | h | h
    · exact Or.inr ⟨c + gOne, (core_iff _).mpr h, Or.inr (Or.inl (by abel))⟩
    · exact Or.inr ⟨c - gOne, (core_iff _).mpr h, Or.inl (by abel)⟩
    · exact Or.inr ⟨c + gI, (core_iff _).mpr h, Or.inr (Or.inr (Or.inr (by abel)))⟩
    · exact Or.inr ⟨c - gI, (core_iff _).mpr h, Or.inr (Or.inr (Or.inl (by abel)))⟩

/-- Check the bounding-box cells of a bounded block of rows. -/
def checkRows (start count : ℕ) : Bool :=
  (List.range count).all fun y => (List.range 59).all fun x =>
    neighborCheck (((x : ℤ) - 32), (((start + y : ℕ) : ℤ)))

/-- A checked row block attaches all its actual candidate cells to the core. -/
theorem checkRows_sound (start count : ℕ) (hblock : checkRows start count = true)
    (c : GInt) (hc : c ∈ tight) (hlo : (start : ℤ) ≤ c.2)
    (hhi : c.2 < ((start + count : ℕ) : ℤ)) :
    c ∈ core ∨ ∃ s ∈ core, CellAdj s c := by
  obtain ⟨u,v⟩ := c
  have hb := tight_bounds (u,v) hc
  let x : ℕ := (u + 32).toNat
  let y : ℕ := (v - (start : ℤ)).toNat
  have hx : x < 59 := by dsimp [x]; omega
  have hy : y < count := by dsimp [y]; simp only [Nat.cast_add] at hhi; omega
  have heq : ((x : ℤ) - 32, ((start + y : ℕ) : ℤ)) = (u,v) := by
    simp only [Prod.mk.injEq,Nat.cast_add]
    constructor <;> dsimp [x,y] <;> omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp hblock y (List.mem_range.mpr hy)) x (List.mem_range.mpr hx)
  change neighborCheck ((x : ℤ) - 32, ((start + y : ℕ) : ℤ)) = true at h
  rw [heq] at h
  exact neighborCheck_sound (u,v) hc h

end FLatticePaper.Tiles.Even113CoreAttachment
