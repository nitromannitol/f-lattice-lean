import FLatticePaper.Tiles.LiteralOneOne.SolPlacedCanonicalRight
import FLatticePaper.Tiles.SeamSymm
import FLatticePaper.Tiles.FourWalks
import FLatticePaper.Tiles.WalkDecomp

namespace FLatticePaper.Tiles.Terra1PlacedCanonicalLeft

open FLatticePaper FLatticePaper.Farey FLatticePaper.Tiles
open Standard StandardClause StandardBoundary BoundaryWalks FourWalks

/-- Half-turn symmetry of a cell boundary after an arbitrary placement. -/
theorem placed_half_boundary (T : CellTile) (a S : GInt)
    (hsym : ∀ e ∈ T.boundaryEdges, halfE S e ∈ T.boundaryEdges)
    {x y : GInt} (he : (x,y) ∈ CellTile.boundaryEdges (shift T a)) :
    (a+a+S-x, a+a+S-y) ∈ CellTile.boundaryEdges (shift T a) := by
  have hi : (x,y) ∈ T.boundaryEdges.image (transE a) := by
    simpa only [shift, boundaryEdges_translate] using he
  obtain ⟨⟨p,q⟩, hpq, heq⟩ := Finset.mem_image.mp hi
  have hp : p+a=x := by simpa [transE] using congrArg Prod.fst heq
  have hq : q+a=y := by simpa [transE] using congrArg Prod.snd heq
  rw [← hp, ← hq]
  change (a+a+S-(p+a), a+a+S-(q+a)) ∈ CellTile.boundaryEdges (T.image (·+a))
  rw [boundaryEdges_translate]
  refine Finset.mem_image.mpr ⟨halfE S (p,q), hsym _ hpq, ?_⟩
  apply Prod.ext <;> simp only [transE, halfE] <;> abel

/-- The fourth standard boundary block has left anchor placement plus right sum. -/
theorem placed_left_boundary (T : CellTile) (a : GInt) (b r : F2Word)
    (hword : IsBoundaryWordAt T 0 (boundaryWordOf b r)) :
    ∀ e ∈ edgesFrom (a + F2Word.sum r) (r.map Unit4.neg),
      e ∈ CellTile.boundaryEdges (shift T a) := by
  have hfrom := ((isBoundaryWordAt_iff T 0 (boundaryWordOf b r)).mp hword).2
  have hplaced : IsBoundaryFrom (shift T a) a (boundaryWordOf b r) := by
    simpa only [shift, zero_add] using isBoundaryFrom_translate T 0 a (boundaryWordOf b r) hfrom
  intro e he
  rw [← hplaced.2.2, List.mem_toFinset]
  have hword' : boundaryWordOf b r = b ++ (r ++ (b.map Unit4.neg ++ r.map Unit4.neg)) := by
    simp [boundaryWordOf, WalkDecomp.hat_rev_eq, List.append_assoc]
  rw [hword', edgesFrom_append, List.mem_append, edgesFrom_append, List.mem_append,
    edgesFrom_append, List.mem_append]
  have hanchor : a + F2Word.sum b + F2Word.sum r + F2Word.sum (b.map Unit4.neg) =
      a + F2Word.sum r := by
    rw [FourWalks.F2Word_sum_map_neg]
    abel
  rw [hanchor]
  exact Or.inr (Or.inr (Or.inr he))

/-- Transport right-path edge containment through the exact placed half-turn. -/
theorem placed_left_of_right (T : CellTile) (a : GInt) (b r : F2Word)
    (hsym : ∀ e ∈ T.boundaryEdges, halfE (F2Word.sum b + F2Word.sum r) e ∈ T.boundaryEdges)
    (hright : ∀ {x y : GInt}, (x,y) ∈ CellTile.boundaryEdges (shift T a) →
      x ∈ F2Word.walk (a + F2Word.sum b) r →
      y ∈ F2Word.walk (a + F2Word.sum b) r →
      (x,y) ∈ edgesFrom (a + F2Word.sum b) r)
    {x y : GInt} (he : (x,y) ∈ CellTile.boundaryEdges (shift T a))
    (hx : x ∈ F2Word.walk (a + F2Word.sum r) (r.map Unit4.neg))
    (hy : y ∈ F2Word.walk (a + F2Word.sum r) (r.map Unit4.neg)) :
    (x,y) ∈ edgesFrom (a + F2Word.sum r) (r.map Unit4.neg) := by
  let R := a + F2Word.sum b
  let L := a + F2Word.sum r
  let S := F2Word.sum b + F2Word.sum r
  let Z := a+a+S
  change x ∈ F2Word.walk L (r.map Unit4.neg) at hx
  change y ∈ F2Word.walk L (r.map Unit4.neg) at hy
  rw [WalkDecomp.walk_neg, List.mem_map] at hx hy
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  have hzp : Z - (L-p) = R+p := by dsimp [Z,S,L,R]; abel
  have hzq : Z - (L-q) = R+q := by dsimp [Z,S,L,R]; abel
  have hphysical : (R+p,R+q) ∈ CellTile.boundaryEdges (shift T a) := by
    have hh := placed_half_boundary T a S hsym he
    change (Z-(L-p), Z-(L-q)) ∈ CellTile.boundaryEdges (shift T a) at hh
    rwa [hzp, hzq] at hh
  have hpRight : R+p ∈ F2Word.walk R r := by
    rw [WalkDecomp.walk_translate, List.mem_map]
    exact ⟨p, hp, rfl⟩
  have hqRight : R+q ∈ F2Word.walk R r := by
    rw [WalkDecomp.walk_translate, List.mem_map]
    exact ⟨q, hq, rfl⟩
  have hr : (R+p,R+q) ∈ edgesFrom R r := hright hphysical hpRight hqRight
  have hanchor : Z-R = L := by dsimp [Z,S,L,R]; abel
  have hmap : edgesFrom L (r.map Unit4.neg) = (edgesFrom R r).map (halfE Z) := by
    rw [← hanchor]
    exact edgesFrom_neg_half Z r R
  change (L-p,L-q) ∈ edgesFrom L (r.map Unit4.neg)
  rw [hmap, List.mem_map]
  refine ⟨(R+p,R+q), hr, ?_⟩
  apply Prod.ext <;> simp only [halfE]
  · rw [← hzp]
    dsimp [Z,S,L,R]
    abel
  · rw [← hzq]
    dsimp [Z,S,L,R]
    abel

/-- The actual placed odd left path contains any boundary edge whose endpoints lie on it. -/
theorem odd_left_edge (u : Word) (a : GInt) {x y : GInt}
    (he : (x,y) ∈ CellTile.boundaryEdges (shift (cellTileOf (oddTile u)) a))
    (hx : x ∈ F2Word.walk (a + F2Word.sum (oddRight u)) ((oddRight u).map Unit4.neg))
    (hy : y ∈ F2Word.walk (a + F2Word.sum (oddRight u)) ((oddRight u).map Unit4.neg)) :
    (x,y) ∈ edgesFrom (a + F2Word.sum (oddRight u)) ((oddRight u).map Unit4.neg) := by
  apply placed_left_of_right _ a (oddBottom u) (oddRight u) (SeamSymm.symm_odd u)
  · intro x y he' hx' hy'
    exact SolPlacedCanonicalRight.odd_right_edge u a he' hx' hy'
  · exact he
  · exact hx
  · exact hy

/-- The actual placed even left path contains any boundary edge whose endpoints lie on it. -/
theorem even_left_edge (v : Word) (a : GInt) {x y : GInt}
    (he : (x,y) ∈ CellTile.boundaryEdges (shift (cellTileOf (evenTile v)) a))
    (hx : x ∈ F2Word.walk (a + F2Word.sum (evenRight v)) ((evenRight v).map Unit4.neg))
    (hy : y ∈ F2Word.walk (a + F2Word.sum (evenRight v)) ((evenRight v).map Unit4.neg)) :
    (x,y) ∈ edgesFrom (a + F2Word.sum (evenRight v)) ((evenRight v).map Unit4.neg) := by
  apply placed_left_of_right _ a (evenBottom v) (evenRight v) (SeamSymm.symm_even v)
  · intro x y he' hx' hy'
    exact SolPlacedCanonicalRight.even_right_edge v a he' hx' hy'
  · exact he
  · exact hx
  · exact hy

#print axioms placed_half_boundary
#print axioms placed_left_boundary
#print axioms placed_left_of_right
#print axioms odd_left_edge
#print axioms even_left_edge

end FLatticePaper.Tiles.Terra1PlacedCanonicalLeft
