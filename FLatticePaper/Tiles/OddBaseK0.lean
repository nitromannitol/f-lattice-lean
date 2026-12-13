import FLatticePaper.Tiles.OddBaseSB
import FLatticePaper.Tiles.OddBaseSH1
import FLatticePaper.Tiles.OddBaseSHH
import FLatticePaper.Tiles.JointGlue

/-! # The base case `k = 0` of the odd L-decomposition, plus sign, elongated: the four pieces agree

The pieces at `3^P` are the stem `S0` (the even base tile of `3^(P-1)`, offset `0`), the bridge `B` (the zero tile at
`(-2P, 2P+1)`, affine `(1, -(2P+1))`), and the heads `H0`, `H1` (the alternate even tile of `3^(P-1)` at `(2P, 2)` and
`(4P+1, 3)`, affine `(0, -1)`). With the constants `κ = (0, 2P²+3P, 1, 1)`, the pairwise identities of `OddBaseSB`,
`OddBaseSH1` and `OddBaseSHH` give `PiecesAgree`: the overlapping pairs are `S0-B`, `S0-H0`, `S0-H1`, `H0-H1`, and `B` is
disjoint from both heads. The exceptional set of `H0` enters only through the hypothesis of `S0-H0`. -/

namespace FLatticePaper.Tiles.OddBaseK0

open FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointGlue
open FLatticePaper.Tiles.OddBaseSB FLatticePaper.Tiles.OddBaseSH1 FLatticePaper.Tiles.OddBaseSHH
open FLatticePaper.Tiles.TripleValues FLatticePaper.Tiles.Standard FLatticePaper.Construction

/-- The constants of the four pieces (the stem, the bridge, the two heads). -/
def kap0 (P : ℤ) : ℕ → ℤ := fun i => if i = 0 then 0 else if i = 1 then 2 * P ^ 2 + 3 * P else 1

theorem kap0_0 (P : ℤ) : kap0 P 0 = 0 := by simp [kap0]

theorem kap0_1 (P : ℤ) : kap0 P 1 = 2 * P ^ 2 + 3 * P := by simp [kap0]

theorem kap0_2 (P : ℤ) : kap0 P 2 = 1 := by simp [kap0]

theorem kap0_3 (P : ℤ) : kap0 P 3 = 1 := by simp [kap0]

/-- A point is placed by a piece iff its translate by the offset is in the odometer domain. -/
theorem mem_placed_iff (p : Piece) (x : Site) : x ∈ p.placed ↔ x - p.off ∈ p.odo.dom := by
  unfold Piece.placed
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨x - p.off, h, by simp⟩

/-- The value of a piece at a point. -/
theorem pieceVal_eq (p : Piece) (x : Site) : pieceVal p x = p.odo.val (x - p.off) + dotS p.aff x := rfl

/-- The stem `S0` and the bridge `B`: the stair value is the zero value plus the affine term plus `2P²+3P`. -/
theorem agree01 (P : ℤ) (hP : 1 ≤ P) (p0 p1 : Piece)
    (hd0 : ∀ y, y ∈ p0.odo.dom ↔ y ∈ (stairF (2 * P + 1) : Finset (ℤ × ℤ)))
    (hv0 : ∀ y ∈ p0.odo.dom, p0.odo.val y = paperStairValue (2 * P + 1) y)
    (ho0 : p0.off = (0, 0)) (ha0 : p0.aff = (0, 0))
    (hd1 : ∀ y, y ∈ p1.odo.dom ↔ y ∈ (zeroTile : Finset (ℤ × ℤ)))
    (hv1 : ∀ y ∈ p1.odo.dom, p1.odo.val y = FLatticePaper.Tiles.zeroOdometer y)
    (ho1 : p1.off = (-(2 * P), 2 * P + 1)) (ha1 : p1.aff = (1, -(2 * P + 1))) (x : Site)
    (hx0 : x ∈ p0.placed) (hx1 : x ∈ p1.placed) :
    pieceVal p0 x + kap0 P 0 = pieceVal p1 x + kap0 P 1 := by
  obtain ⟨x1, x2⟩ := x
  have m0 := (mem_placed_iff p0 (x1, x2)).1 hx0
  have m1 := (mem_placed_iff p1 (x1, x2)).1 hx1
  have e0 : ((x1, x2) : Site) - ((0 : ℤ), (0 : ℤ)) = (x1, x2) := by simp
  rw [ho0] at m0
  rw [e0] at m0
  rw [ho1] at m1
  have hm0 := (hd0 _).1 m0
  have hm1 := (hd1 _).1 m1
  have hv0' := hv0 _ m0
  have hv1' := hv1 _ m1
  have h := sb_agree P x1 x2 hP ⟨hm0, hm1⟩
  rw [pieceVal_eq, pieceVal_eq, ho0, ha0, ho1, ha1, e0, hv0']
  rw [hv1']
  simp only [dotS]
  rw [kap0_0, kap0_1]
  linear_combination h

/-- The stem `S0` and the first head `H0`: the stair value is the head value minus `x₂` plus `1` off the exceptional set. -/
theorem agree02 (P : ℤ) (p0 p2 : Piece)
    (hd0 : ∀ y, y ∈ p0.odo.dom ↔ y ∈ (stairF (2 * P + 1) : Finset (ℤ × ℤ)))
    (hv0 : ∀ y ∈ p0.odo.dom, p0.odo.val y = paperStairValue (2 * P + 1) y)
    (ho0 : p0.off = (0, 0)) (ha0 : p0.aff = (0, 0))
    (hd2 : ∀ y, y ∈ p2.odo.dom ↔ y ∈ paperStairAltTile (2 * P + 1))
    (hv2 : ∀ y ∈ p2.odo.dom, p2.odo.val y = paperStairAltValue (2 * P + 1) y)
    (ho2 : p2.off = (2 * P, 2)) (ha2 : p2.aff = (0, -1))
    (he2 : ∀ x : Site, x ∈ p2.exc ↔ (x - (2 * P, 2) ∈ paperStairAltA (2 * P + 1) ∧ x ∈ (stairF (2 * P + 1) : Finset (ℤ × ℤ))))
    (x : Site) (hx0 : x ∈ p0.placed) (hx2 : x ∈ p2.placed) (hxe : x ∉ p2.exc) :
    pieceVal p0 x + kap0 P 0 = pieceVal p2 x + kap0 P 2 := by
  obtain ⟨x1, x2⟩ := x
  have m0 := (mem_placed_iff p0 (x1, x2)).1 hx0
  have m2 := (mem_placed_iff p2 (x1, x2)).1 hx2
  have e0 : ((x1, x2) : Site) - ((0 : ℤ), (0 : ℤ)) = (x1, x2) := by simp
  rw [ho0] at m0
  rw [e0] at m0
  rw [ho2] at m2
  have hm0 := (hd0 _).1 m0
  have hm2 := (hd2 _).1 m2
  have hv0' := hv0 _ m0
  have hn : (x1 - 2 * P, x2 - 2) ∉ paperStairAltA (2 * P + 1) := by
    intro h
    exact hxe ((he2 (x1, x2)).2 ⟨h, hm0⟩)
  have h := sh0_agree P x1 x2 hm0 hm2 hn
  rw [pieceVal_eq, pieceVal_eq, ho0, ha0, ho2, ha2, e0, hv0']
  have hv2' := hv2 _ m2
  rw [hv2']
  simp only [dotS]
  rw [kap0_0, kap0_2]
  linear_combination h

/-- The stem `S0` and the second head `H1`: they meet at the single point `(2P+1, 2)`. -/
theorem agree03 (P : ℤ) (hP : 1 ≤ P) (p0 p3 : Piece)
    (hd0 : ∀ y, y ∈ p0.odo.dom ↔ y ∈ (stairF (2 * P + 1) : Finset (ℤ × ℤ)))
    (hv0 : ∀ y ∈ p0.odo.dom, p0.odo.val y = paperStairValue (2 * P + 1) y)
    (ho0 : p0.off = (0, 0)) (ha0 : p0.aff = (0, 0))
    (hd3 : ∀ y, y ∈ p3.odo.dom ↔ y ∈ paperStairAltTile (2 * P + 1))
    (hv3 : ∀ y ∈ p3.odo.dom, p3.odo.val y = paperStairAltValue (2 * P + 1) y)
    (ho3 : p3.off = (4 * P + 1, 3)) (ha3 : p3.aff = (0, -1))
    (x : Site) (hx0 : x ∈ p0.placed) (hx3 : x ∈ p3.placed) :
    pieceVal p0 x + kap0 P 0 = pieceVal p3 x + kap0 P 3 := by
  obtain ⟨x1, x2⟩ := x
  have m0 := (mem_placed_iff p0 (x1, x2)).1 hx0
  have m3 := (mem_placed_iff p3 (x1, x2)).1 hx3
  have e0 : ((x1, x2) : Site) - ((0 : ℤ), (0 : ℤ)) = (x1, x2) := by simp
  rw [ho0] at m0
  rw [e0] at m0
  rw [ho3] at m3
  have hm0 := (hd0 _).1 m0
  have hm3 := (hd3 _).1 m3
  obtain ⟨rfl, rfl⟩ := sh1_overlap P x1 x2 hm0 hm3
  have h := sh1_agree P hP
  rw [pieceVal_eq, pieceVal_eq, ho0, ha0, ho3, ha3, e0, hv0 _ ((hd0 _).2 hm0)]
  rw [hv3 _ ((hd3 _).2 hm3)]
  simp only [dotS]
  rw [kap0_0, kap0_3]
  norm_num at h ⊢
  linear_combination h

/-- The two heads `H0` and `H1`: the alternate values agree, the constants of the heads being equal. -/
theorem agree23 (P : ℤ) (p2 p3 : Piece)
    (hd2 : ∀ y, y ∈ p2.odo.dom ↔ y ∈ paperStairAltTile (2 * P + 1))
    (hv2 : ∀ y ∈ p2.odo.dom, p2.odo.val y = paperStairAltValue (2 * P + 1) y)
    (ho2 : p2.off = (2 * P, 2)) (ha2 : p2.aff = (0, -1))
    (hd3 : ∀ y, y ∈ p3.odo.dom ↔ y ∈ paperStairAltTile (2 * P + 1))
    (hv3 : ∀ y ∈ p3.odo.dom, p3.odo.val y = paperStairAltValue (2 * P + 1) y)
    (ho3 : p3.off = (4 * P + 1, 3)) (ha3 : p3.aff = (0, -1))
    (x : Site) (hx2 : x ∈ p2.placed) (hx3 : x ∈ p3.placed) :
    pieceVal p2 x + kap0 P 2 = pieceVal p3 x + kap0 P 3 := by
  obtain ⟨x1, x2⟩ := x
  have m2 := (mem_placed_iff p2 (x1, x2)).1 hx2
  have m3 := (mem_placed_iff p3 (x1, x2)).1 hx3
  rw [ho2] at m2
  rw [ho3] at m3
  have hm2 := (hd2 _).1 m2
  have hm3 := (hd3 _).1 m3
  have h := sh01_agree P x1 x2 hm2 hm3
  simp only [paperStairAltTile, paperStairAltA, paperStairAltB, paperStairAltC, paperStairAltD,
    Set.mem_union, Set.mem_setOf_eq] at hm2 hm3
  rw [pieceVal_eq, pieceVal_eq, ho2, ha2, ho3, ha3, hv2 _ ((hd2 _).2 hm2), hv3 _ ((hd3 _).2 hm3)]
  simp only [dotS]
  rw [kap0_2, kap0_3]
  linear_combination h

/-- The bridge `B` and the first head `H0` have no common point. -/
theorem disjoint12 (P : ℤ) (hP : 1 ≤ P) (p1 p2 : Piece)
    (hd1 : ∀ y, y ∈ p1.odo.dom ↔ y ∈ (zeroTile : Finset (ℤ × ℤ)))
    (ho1 : p1.off = (-(2 * P), 2 * P + 1))
    (hd2 : ∀ y, y ∈ p2.odo.dom ↔ y ∈ paperStairAltTile (2 * P + 1))
    (ho2 : p2.off = (2 * P, 2)) (x : Site) (hx1 : x ∈ p1.placed) (hx2 : x ∈ p2.placed) : False := by
  obtain ⟨x1, x2⟩ := x
  have m1 := (mem_placed_iff p1 (x1, x2)).1 hx1
  have m2 := (mem_placed_iff p2 (x1, x2)).1 hx2
  rw [ho1] at m1
  rw [ho2] at m2
  have h1 := (hd1 _).1 m1
  have h2 := (hd2 _).1 m2
  rw [zeroTile_iff] at h1
  simp only [paperStairAltTile, paperStairAltA, paperStairAltB, paperStairAltC, paperStairAltD,
    Set.mem_union, Set.mem_setOf_eq] at h2
  simp only [Prod.mk_sub_mk] at h1 h2
  omega

/-- The bridge `B` and the second head `H1` have no common point. -/
theorem disjoint13 (P : ℤ) (hP : 1 ≤ P) (p1 p3 : Piece)
    (hd1 : ∀ y, y ∈ p1.odo.dom ↔ y ∈ (zeroTile : Finset (ℤ × ℤ)))
    (ho1 : p1.off = (-(2 * P), 2 * P + 1))
    (hd3 : ∀ y, y ∈ p3.odo.dom ↔ y ∈ paperStairAltTile (2 * P + 1))
    (ho3 : p3.off = (4 * P + 1, 3)) (x : Site) (hx1 : x ∈ p1.placed) (hx3 : x ∈ p3.placed) : False := by
  obtain ⟨x1, x2⟩ := x
  have m1 := (mem_placed_iff p1 (x1, x2)).1 hx1
  have m3 := (mem_placed_iff p3 (x1, x2)).1 hx3
  rw [ho1] at m1
  rw [ho3] at m3
  have h1 := (hd1 _).1 m1
  have h3 := (hd3 _).1 m3
  rw [zeroTile_iff] at h1
  simp only [paperStairAltTile, paperStairAltA, paperStairAltB, paperStairAltC, paperStairAltD,
    Set.mem_union, Set.mem_setOf_eq] at h3
  simp only [Prod.mk_sub_mk] at h1 h3
  omega

/-- The four pieces of the base case `k = 0` (plus, elongated) agree with the constants `kap0`. -/
theorem piecesAgree_four (P : ℤ) (hP : 1 ≤ P) (p0 p1 p2 p3 : Piece)
    (hd0 : ∀ y, y ∈ p0.odo.dom ↔ y ∈ (stairF (2 * P + 1) : Finset (ℤ × ℤ)))
    (hv0 : ∀ y ∈ p0.odo.dom, p0.odo.val y = paperStairValue (2 * P + 1) y)
    (ho0 : p0.off = (0, 0)) (ha0 : p0.aff = (0, 0))
    (hd1 : ∀ y, y ∈ p1.odo.dom ↔ y ∈ (zeroTile : Finset (ℤ × ℤ)))
    (hv1 : ∀ y ∈ p1.odo.dom, p1.odo.val y = FLatticePaper.Tiles.zeroOdometer y)
    (ho1 : p1.off = (-(2 * P), 2 * P + 1)) (ha1 : p1.aff = (1, -(2 * P + 1)))
    (hd2 : ∀ y, y ∈ p2.odo.dom ↔ y ∈ paperStairAltTile (2 * P + 1))
    (hv2 : ∀ y ∈ p2.odo.dom, p2.odo.val y = paperStairAltValue (2 * P + 1) y)
    (ho2 : p2.off = (2 * P, 2)) (ha2 : p2.aff = (0, -1))
    (he2 : ∀ x : Site, x ∈ p2.exc ↔ (x - (2 * P, 2) ∈ paperStairAltA (2 * P + 1) ∧ x ∈ (stairF (2 * P + 1) : Finset (ℤ × ℤ))))
    (hd3 : ∀ y, y ∈ p3.odo.dom ↔ y ∈ paperStairAltTile (2 * P + 1))
    (hv3 : ∀ y ∈ p3.odo.dom, p3.odo.val y = paperStairAltValue (2 * P + 1) y)
    (ho3 : p3.off = (4 * P + 1, 3)) (ha3 : p3.aff = (0, -1)) :
    PiecesAgree [p0, p1, p2, p3] (kap0 P) := by
  intro i j p q hp hq x hxp hxq hxep hxeq
  rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;> simp at hp hq <;> subst hp <;> subst hq
  all_goals first
    | rfl
    | exact agree01 P hP _ _ hd0 hv0 ho0 ha0 hd1 hv1 ho1 ha1 x hxp hxq
    | exact (agree01 P hP _ _ hd0 hv0 ho0 ha0 hd1 hv1 ho1 ha1 x hxq hxp).symm
    | exact agree02 P _ _ hd0 hv0 ho0 ha0 hd2 hv2 ho2 ha2 he2 x hxp hxq hxeq
    | exact (agree02 P _ _ hd0 hv0 ho0 ha0 hd2 hv2 ho2 ha2 he2 x hxq hxp hxep).symm
    | exact agree03 P hP _ _ hd0 hv0 ho0 ha0 hd3 hv3 ho3 ha3 x hxp hxq
    | exact (agree03 P hP _ _ hd0 hv0 ho0 ha0 hd3 hv3 ho3 ha3 x hxq hxp).symm
    | exact agree23 P _ _ hd2 hv2 ho2 ha2 hd3 hv3 ho3 ha3 x hxp hxq
    | exact (agree23 P _ _ hd2 hv2 ho2 ha2 hd3 hv3 ho3 ha3 x hxq hxp).symm
    | exact (disjoint12 P hP _ _ hd1 ho1 hd2 ho2 x hxp hxq).elim
    | exact (disjoint12 P hP _ _ hd1 ho1 hd2 ho2 x hxq hxp).elim
    | exact (disjoint13 P hP _ _ hd1 ho1 hd3 ho3 x hxp hxq).elim
    | exact (disjoint13 P hP _ _ hd1 ho1 hd3 ho3 x hxq hxp).elim

end FLatticePaper.Tiles.OddBaseK0
