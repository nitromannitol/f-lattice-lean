import FLatticePaper.Tiles.FixedNonbase

/-! # Exact intersections for a fixed pair of mixed strands -/

namespace FLatticePaper.Tiles.FixedInterfaceExact

open FLatticePaper.Farey FLatticePaper.Construction
open Standard StandardClause SiteInduction ChildGlue MixedOverlapStrings MixedCompatWalks FixedNonbase

/-- The directed edges of the first tile whose reversals occur on the second tile. -/
def sharedEdges (X Y : CellTile) : Set (Site × Site) :=
  {e | e ∈ X.boundaryEdges ∧ (e.2, e.1) ∈ Y.boundaryEdges}

/-- The directed boundary edges with both endpoints in the given strand. -/
def endpointEdges (X : CellTile) (S : Set Site) : Set (Site × Site) :=
  {e | e ∈ X.boundaryEdges ∧ e.1 ∈ S ∧ e.2 ∈ S}

/-- All common sites are exactly the intersection of the two placed strands. -/
theorem sites_eq {u v : Word} {a b : Site} {k l : Fin 4} (h : OnSites u v a b k l) :
    shiftS (tOddSet u) a ∩ shiftS (tEvenSet v) b =
      shiftS (oddStr u k) a ∩ shiftS (evenStr v l) b := by
  apply Set.Subset.antisymm _ (easy_odd u v k l a b)
  rintro z ⟨hp, hq⟩
  obtain ⟨hpk, hql⟩ := h z hp hq
  exact ⟨(AltItem5.mem_shiftS_iff' _ _ _).mpr hpk,
    (AltItem5.mem_shiftS_iff' _ _ _).mpr hql⟩

/-- The actual common directed edges equal the reverse-edge matching on the two strand endpoint sets. -/
theorem edges_eq {u v : Word} {a b : Site} {k l : Fin 4} (h : OnSites u v a b k l) :
    sharedEdges (shift (cellTileOf (oddTile u)) a) (shift (cellTileOf (evenTile v)) b) =
      endpointEdges (shift (cellTileOf (oddTile u)) a) (shiftS (oddStr u k) a) ∩
        (fun e : Site × Site => (e.2, e.1)) ⁻¹'
          endpointEdges (shift (cellTileOf (evenTile v)) b) (shiftS (evenStr v l) b) := by
  let X : CellTile := shift (cellTileOf (oddTile u)) a
  let Y : CellTile := shift (cellTileOf (evenTile v)) b
  ext e
  change (e ∈ X.boundaryEdges ∧ (e.2, e.1) ∈ Y.boundaryEdges) ↔
    (e ∈ X.boundaryEdges ∧ e.1 ∈ shiftS (oddStr u k) a ∧ e.2 ∈ shiftS (oddStr u k) a) ∧
      ((e.2, e.1) ∈ Y.boundaryEdges ∧ e.2 ∈ shiftS (evenStr v l) b ∧
        e.1 ∈ shiftS (evenStr v l) b)
  constructor
  · rintro ⟨he, hr⟩
    have endpoints (z : Site) (hz : z = e.1 ∨ z = e.2) :
        z ∈ shiftS (oddStr u k) a ∧ z ∈ shiftS (evenStr v l) b := by
      have hv : z ∈ AltItem5.sharedVerts X Y := ⟨e, he, hr, hz⟩
      have hm := AltItem5.sharedVerts_mem (oddTile u) (evenTile v) a b z hv
      rw [← Finset.mem_coe, ← Finset.mem_coe, coe_shift, coe_shift] at hm
      obtain ⟨hpk, hql⟩ := h z hm.1 hm.2
      exact ⟨(AltItem5.mem_shiftS_iff' _ _ _).mpr hpk,
        (AltItem5.mem_shiftS_iff' _ _ _).mpr hql⟩
    have h1 := endpoints e.1 (Or.inl rfl)
    have h2 := endpoints e.2 (Or.inr rfl)
    exact ⟨⟨he, h1.1, h2.1⟩, ⟨hr, h2.2, h1.2⟩⟩
  · rintro ⟨⟨he, _, _⟩, ⟨hr, _, _⟩⟩
    exact ⟨he, hr⟩

/-- A single opposite pair gives both exact intersections for the placed copies. -/
theorem of_fixed {u v : Word} {a b : Site} (h : FixedSites u v a b) :
    ∃ k l : Fin 4, opposite (stringSide k) = stringSide l ∧
      shiftS (tOddSet u) a ∩ shiftS (tEvenSet v) b =
        shiftS (oddStr u k) a ∩ shiftS (evenStr v l) b ∧
      sharedEdges (shift (cellTileOf (oddTile u)) a) (shift (cellTileOf (evenTile v)) b) =
        endpointEdges (shift (cellTileOf (oddTile u)) a) (shiftS (oddStr u k) a) ∩
          (fun e : Site × Site => (e.2, e.1)) ⁻¹'
            endpointEdges (shift (cellTileOf (evenTile v)) b) (shiftS (evenStr v l) b) := by
  have hp : ∃ k l : Fin 4, opposite (stringSide k) = stringSide l ∧ OnSites u v a b k l := by
    rcases h with h | h | h | h
    · exact ⟨0, 2, rfl, h⟩
    · exact ⟨2, 0, rfl, h⟩
    · exact ⟨1, 3, rfl, h⟩
    · exact ⟨3, 1, rfl, h⟩
  obtain ⟨k, l, hl, hk⟩ := hp
  exact ⟨k, l, hl, sites_eq hk, edges_eq hk⟩

end FLatticePaper.Tiles.FixedInterfaceExact
