import FLatticePaper.Construction.NearOneBaseCases
import FLatticePaper.Tiles.StandardTiles
import FLatticePaper.Tiles.ZeroOneOdometers
import FLatticePaper.Tiles.PartialBoundary

/-! # Pairwise identities of the even plus base pieces (`w = 2^P`, `P = n+1`, `d = 2n+3`)

The pieces of `evenLPieces` at `w = 2^P` with the plus sign and the elongated heads are, on their placed sites
(`x` in the piece's placed set):

* `S0`: value `paperNearStairValue d (x1-1, x2)`, placed set `{x | (x1-1, x2) ∈ nstairF d}`;
* `B`: value `oneOdometer x`, placed set `{0,1}²` (the tile `oneTile`);
* `E`: value `zOneD (x1-1, x2-1)` (the enlarged tile, `zTileOdo oneD`), placed set `{x | (x1-1,x2-1) ∈ oneD-tile}`;
* `H0`: value `paperNearStairAltValue d (x1, x2-1) + x1 - x2`, placed set `{x | (x1,x2-1) ∈ tile}`, exceptional on
  `(x1,x2-1) ∈ A`;
* `H1`: value `paperNearStairAltValue d (x1+1, x2-2n-4) + (n+2) x1 - (n+3) x2`, placed set `{x | (x1+1, x2-2n-4) ∈ tile}`.

The pairwise constants are `0` for `S0-B, S0-E, S0-H0, B-E, E-H0`, and `(n+2)(n+3)` for `S0-H1` and `H0-H1`. -/

namespace FLatticePaper.Tiles.EvenPlusPairs

open FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.Standard

/-- The zero-one odometer of the enlarged tile `oneD`, as in `zTileOdo`. -/
def zOneD (y : ℤ × ℤ) : ℤ := if y = ((-1 : ℤ), (1 : ℤ)) then -2 else if y = ((0 : ℤ), (1 : ℤ)) then -1 else 0

/-- The membership of the stair tile `nstairF (2n+3)`, explicitly. -/
theorem mem_nstairF_explicit (n a b : ℤ) (hn : 0 ≤ n) :
    (a, b) ∈ nstairF (2 * n + 3) ↔
      ((0 ≤ a ∧ a ≤ 2 * n + 4 ∧ 1 ≤ b ∧ b ≤ 4 * n + 5 ∧ -1 ≤ b - a ∧ b - a ≤ 2 * n + 3) ∨
        (a = 0 ∧ b = 2 * n + 4) ∨ (a = 2 * n + 4 ∧ b = 2 * n + 2)) := by
  simp only [nstairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨-, h⟩
    omega
  · intro h
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> omega

/-- The value `paperNearStairValue` at `(a, b)` with the quadratic term explicit. -/
theorem nsv_eq (d a b : ℤ) :
    paperNearStairValue d (a, b) =
      -((b - a) ^ 2 / 4) + min (d - b) 0 + (if (a = 0 ∧ b = d + 1) ∨ (a = d + 1 ∧ b = d - 1) then 1 else 0) := by
  unfold paperNearStairValue
  simp only [Prod.mk.injEq]

/-- The indicator of `A ∪ B` at `(a, b)`. -/
theorem ind_AB (d a b : ℤ) :
    (paperNearStairAltA d ∪ paperNearStairAltB d).indicator (fun _ => (1 : ℤ)) (a, b) =
      if (-1 ≤ a ∧ a ≤ 0 ∧ b = 2 * d) ∨ (d ≤ a ∧ a ≤ d + 1 ∧ b = d - 2) ∨ (b - a = d - 1 ∧ 0 < a ∧ a < d) then 1 else 0 := by
  classical
  rw [Set.indicator_apply]
  simp only [paperNearStairAltA, paperNearStairAltB, Set.mem_union, Set.mem_setOf_eq]
  split_ifs with h1 h2 <;> first | rfl | (exfalso; tauto)

/-- The value `paperNearStairAltValue` at `(a, b)` with the indicator explicit. -/
theorem nsav_eq (d a b : ℤ) :
    paperNearStairAltValue d (a, b) =
      -((b - a) ^ 2 / 4) + min (d - b - 1) 0 + min ((2 * d - 1) - b) 0 + max ((b - a) - d + 1) 0 +
        (if (-1 ≤ a ∧ a ≤ 0 ∧ b = 2 * d) ∨ (d ≤ a ∧ a ≤ d + 1 ∧ b = d - 2) ∨
          (b - a = d - 1 ∧ 0 < a ∧ a < d) then 1 else 0) := by
  unfold paperNearStairAltValue
  dsimp only
  rw [ind_AB]

/-- The quadratic difference of the stair and the alternate head at the shift of `S0-H1`. -/
theorem quad_SH1 (n u : ℤ) :
    (u - 2 * n - 5) ^ 2 / 4 - (u + 1) ^ 2 / 4 = -(n + 3) * u + (n + 2) * (n + 3) := by
  have e : (u - 2 * n - 5) ^ 2 = (u + 1) ^ 2 + 4 * (-(n + 3) * u + (n + 2) * (n + 3)) := by ring
  rw [e, Int.add_mul_ediv_left _ _ (by norm_num)]
  ring

/-- The quadratic difference of the stair value at `S0` and of the alternate head at `H0`: `(u+1)^2/4 - (u-1)^2/4 = u`. -/
theorem quad_SH0 (u : ℤ) : (u + 1) ^ 2 / 4 - (u - 1) ^ 2 / 4 = u := by
  have e : (u + 1) ^ 2 = (u - 1) ^ 2 + 4 * u := by ring
  rw [e, Int.add_mul_ediv_left _ _ (by norm_num)]
  ring

/-- The explicit membership of the alternate tile `paperNearStairAltTile d`. -/
theorem mem_altTile_explicit (d a b : ℤ) :
    (a, b) ∈ paperNearStairAltTile d ↔
      ((-1 ≤ a ∧ a ≤ 0 ∧ b = 2 * d) ∨ (d ≤ a ∧ a ≤ d + 1 ∧ b = d - 2) ∨ (b - a = d - 1 ∧ 0 < a ∧ a < d) ∨
        (a = -1 ∧ d + 1 ≤ b ∧ b ≤ 2 * d) ∨ (a = d + 1 ∧ d - 2 ≤ b ∧ b ≤ 2 * d - 3) ∨
        (0 ≤ a ∧ a ≤ d ∧ 1 ≤ b ∧ b ≤ 3 * d - 3 ∧ -1 ≤ b - a ∧ b - a ≤ 2 * d - 1)) := by
  simp only [paperNearStairAltTile, paperNearStairAltA, paperNearStairAltB, paperNearStairAltC,
    paperNearStairAltD, Set.mem_union, Set.mem_setOf_eq, or_assoc]

/-- `S0-B`: the stair value and the one odometer agree on the shared sites `(0,0),(0,1),(1,0),(1,1)`. -/
theorem pair_SB (n x1 x2 : ℤ) (hn : 0 ≤ n) (hS : (x1 - 1, x2) ∈ nstairF (2 * n + 3))
    (hB : (x1 = 0 ∧ x2 = 0) ∨ (x1 = 0 ∧ x2 = 1) ∨ (x1 = 1 ∧ x2 = 0) ∨ (x1 = 1 ∧ x2 = 1)) :
    paperNearStairValue (2 * n + 3) (x1 - 1, x2) = oneOdometer (x1, x2) := by
  rw [mem_nstairF_explicit n _ _ hn] at hS
  rw [nsv_eq]
  unfold oneOdometer
  rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num at hS ⊢ <;>
    split_ifs <;> omega

/-- The enlarged-tile sites `(x1,x2)` with `(x1-1,x2-1)` in `tileShape oneD`. -/
theorem enl_sites (x1 x2 : ℤ) (hE : (x1 - 1, x2 - 1) ∈ ([(0, 0), (0, 1), (1, 0), (1, 1), (-1, 1), (1, -1)] : List (ℤ × ℤ))) :
    (x1 = 1 ∧ x2 = 1) ∨ (x1 = 1 ∧ x2 = 2) ∨ (x1 = 2 ∧ x2 = 1) ∨ (x1 = 2 ∧ x2 = 2) ∨
      (x1 = 0 ∧ x2 = 2) ∨ (x1 = 2 ∧ x2 = 0) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hE
  omega

/-- `S0-E`: the stair value and the enlarged odometer agree on the shared sites. -/
theorem pair_SE (n x1 x2 : ℤ) (hn : 0 ≤ n) (hS : (x1 - 1, x2) ∈ nstairF (2 * n + 3))
    (hE : (x1 = 1 ∧ x2 = 1) ∨ (x1 = 1 ∧ x2 = 2) ∨ (x1 = 2 ∧ x2 = 1) ∨ (x1 = 2 ∧ x2 = 2) ∨
      (x1 = 0 ∧ x2 = 2) ∨ (x1 = 2 ∧ x2 = 0)) :
    paperNearStairValue (2 * n + 3) (x1 - 1, x2) = zOneD (x1 - 1, x2 - 1) := by
  rw [mem_nstairF_explicit n _ _ hn] at hS
  rw [nsv_eq]
  unfold zOneD
  rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num at hS ⊢ <;> split_ifs <;> omega

/-- `B-E`: the one odometer and the enlarged odometer agree on the shared site `(1,1)`. -/
theorem pair_BE (x1 x2 : ℤ)
    (hB : (x1 = 0 ∧ x2 = 0) ∨ (x1 = 0 ∧ x2 = 1) ∨ (x1 = 1 ∧ x2 = 0) ∨ (x1 = 1 ∧ x2 = 1))
    (hE : (x1 = 1 ∧ x2 = 1) ∨ (x1 = 1 ∧ x2 = 2) ∨ (x1 = 2 ∧ x2 = 1) ∨ (x1 = 2 ∧ x2 = 2) ∨
      (x1 = 0 ∧ x2 = 2) ∨ (x1 = 2 ∧ x2 = 0)) :
    oneOdometer (x1, x2) = zOneD (x1 - 1, x2 - 1) := by
  unfold oneOdometer zOneD
  rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hE with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp_all

/-- `E-H0`: the enlarged odometer and the alternate head agree on the shared sites (not in the exceptional set). -/
theorem pair_EH0 (n x1 x2 : ℤ)
    (hE : (x1 = 1 ∧ x2 = 1) ∨ (x1 = 1 ∧ x2 = 2) ∨ (x1 = 2 ∧ x2 = 1) ∨ (x1 = 2 ∧ x2 = 2) ∨
      (x1 = 0 ∧ x2 = 2) ∨ (x1 = 2 ∧ x2 = 0))
    (hH : (x1, x2 - 1) ∈ paperNearStairAltTile (2 * n + 3))
    (hnA : ¬ (x1, x2 - 1) ∈ paperNearStairAltA (2 * n + 3)) :
    zOneD (x1 - 1, x2 - 1) = paperNearStairAltValue (2 * n + 3) (x1, x2 - 1) + (x1 - x2) := by
  rw [mem_altTile_explicit] at hH
  simp only [paperNearStairAltA, Set.mem_union, Set.mem_setOf_eq, not_or] at hnA
  rw [nsav_eq]
  unfold zOneD
  rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num at hH hnA ⊢ <;> split_ifs <;> omega

/-- The quadratic difference of `H0` and `H1`: `(u-2n-5)^2/4 - (u-1)^2/4 = -(n+2) u + (n+2)(n+3)`. -/
theorem quad_H0H1 (n u : ℤ) :
    (u - 2 * n - 5) ^ 2 / 4 - (u - 1) ^ 2 / 4 = -(n + 2) * u + (n + 2) * (n + 3) := by
  have e : (u - 2 * n - 5) ^ 2 = (u - 1) ^ 2 + 4 * (-(n + 2) * u + (n + 2) * (n + 3)) := by ring
  rw [e, Int.add_mul_ediv_left _ _ (by norm_num)]
  ring

set_option maxHeartbeats 400000 in
/-- `S0-H0`: the stair value and the alternate head agree (with no constant) on the non-exceptional shared sites. -/
theorem pair_SH0 (n x1 x2 : ℤ) (hn : 0 ≤ n) (hS : (x1 - 1, x2) ∈ nstairF (2 * n + 3))
    (hH : (x1, x2 - 1) ∈ paperNearStairAltTile (2 * n + 3))
    (hnA : ¬ (x1, x2 - 1) ∈ paperNearStairAltA (2 * n + 3)) :
    paperNearStairValue (2 * n + 3) (x1 - 1, x2) =
      paperNearStairAltValue (2 * n + 3) (x1, x2 - 1) + (x1 - x2) := by
  rw [mem_nstairF_explicit n _ _ hn] at hS
  rw [mem_altTile_explicit] at hH
  simp only [paperNearStairAltA, Set.mem_union, Set.mem_setOf_eq, not_or] at hnA
  rw [nsv_eq, nsav_eq]
  have e1 : x2 - (x1 - 1) = (x2 - x1) + 1 := by ring
  have e2 : x2 - 1 - x1 = (x2 - x1) - 1 := by ring
  rw [e1, e2]
  have q := quad_SH0 (x2 - x1)
  generalize (x2 - x1 + 1) ^ 2 / 4 = Q1 at q ⊢
  generalize (x2 - x1 - 1) ^ 2 / 4 = Q2 at q ⊢
  rcases hS with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hH with ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ |
      ⟨h7, h8, h9, h10, h11, h12⟩ <;>
    simp only [min_def, max_def] <;> split_ifs <;> first | (exfalso; omega) | omega

set_option maxHeartbeats 400000 in
/-- The shared site of `S0-H1` is `(2n+3, 4n+5)`, where both values are `-n^2-5n-4` up to the constant `(n+2)(n+3)`. -/
theorem pair_SH1 (n x1 x2 : ℤ) (hn : 0 ≤ n) (hS : (x1 - 1, x2) ∈ nstairF (2 * n + 3))
    (hH : (x1 + 1, x2 - 2 * n - 4) ∈ paperNearStairAltTile (2 * n + 3)) :
    paperNearStairValue (2 * n + 3) (x1 - 1, x2) =
      paperNearStairAltValue (2 * n + 3) (x1 + 1, x2 - 2 * n - 4) + ((n + 2) * x1 - (n + 3) * x2) + (n + 2) * (n + 3) := by
  rw [mem_nstairF_explicit n _ _ hn] at hS
  rw [mem_altTile_explicit] at hH
  have hx1 : x1 = 2 * n + 3 := by
    rcases hS with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hH with ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ |
        ⟨h7, h8, h9, h10, h11, h12⟩ <;> omega
  have hx2 : x2 = 4 * n + 5 := by
    rcases hS with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hH with ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ |
        ⟨h7, h8, h9, h10, h11, h12⟩ <;> omega
  subst hx1 hx2
  rw [nsv_eq, nsav_eq]
  have q1 : (4 * n + 5 - (2 * n + 3 - 1)) ^ 2 / 4 = n ^ 2 + 3 * n + 2 := by
    have e : (4 * n + 5 - (2 * n + 3 - 1)) ^ 2 = 4 * (n ^ 2 + 3 * n + 2) + 1 := by ring
    rw [e]; omega
  have q2 : (4 * n + 5 - 2 * n - 4 - (2 * n + 3 + 1)) ^ 2 / 4 = 2 := by
    have e : (4 * n + 5 - 2 * n - 4 - (2 * n + 3 + 1)) ^ 2 = 9 := by ring
    rw [e]; norm_num
  rw [q1, q2]
  simp only [min_def, max_def]
  split_ifs <;> first | (exfalso; omega) | linarith

set_option maxHeartbeats 400000 in
set_option maxHeartbeats 400000 in
theorem pair_H0H1_c1_h1 (n x1 x2 : ℤ) (_hn : 0 ≤ n) (hH0 : (-1 ≤ x1 ∧ x1 ≤ 0 ∧ x2 - 1 = 2 * (2 * n + 3)))
    (hH1 : (-1 ≤ x1 + 1 ∧ x1 + 1 ≤ 0 ∧ x2 - 2 * n - 4 = 2 * (2 * n + 3))) :
    paperNearStairAltValue (2 * n + 3) (x1, x2 - 1) + (x1 - x2) =
      paperNearStairAltValue (2 * n + 3) (x1 + 1, x2 - 2 * n - 4) + ((n + 2) * x1 - (n + 3) * x2) + (n + 2) * (n + 3) := by
  rw [nsav_eq, nsav_eq]
  have e2 : x2 - 1 - x1 = (x2 - x1) - 1 := by ring
  have e3 : x2 - 2 * n - 4 - (x1 + 1) = (x2 - x1) - 2 * n - 5 := by ring
  rw [e2, e3]
  have q := quad_H0H1 n (x2 - x1)
  generalize (x2 - x1 - 2 * n - 5) ^ 2 / 4 = Q3 at q ⊢
  generalize (x2 - x1 - 1) ^ 2 / 4 = Q2 at q ⊢
  simp only [min_def, max_def]
  split_ifs <;>
    (exfalso; omega)

set_option maxHeartbeats 400000 in
theorem pair_H0H1_c1_h2 (n x1 x2 : ℤ) (_hn : 0 ≤ n) (hH0 : (-1 ≤ x1 ∧ x1 ≤ 0 ∧ x2 - 1 = 2 * (2 * n + 3)))
    (hH1 : (2 * n + 3 ≤ x1 + 1 ∧ x1 + 1 ≤ 2 * n + 3 + 1 ∧ x2 - 2 * n - 4 = 2 * n + 3 - 2)) :
    paperNearStairAltValue (2 * n + 3) (x1, x2 - 1) + (x1 - x2) =
      paperNearStairAltValue (2 * n + 3) (x1 + 1, x2 - 2 * n - 4) + ((n + 2) * x1 - (n + 3) * x2) + (n + 2) * (n + 3) := by
  rw [nsav_eq, nsav_eq]
  have e2 : x2 - 1 - x1 = (x2 - x1) - 1 := by ring
  have e3 : x2 - 2 * n - 4 - (x1 + 1) = (x2 - x1) - 2 * n - 5 := by ring
  rw [e2, e3]
  have q := quad_H0H1 n (x2 - x1)
  generalize (x2 - x1 - 2 * n - 5) ^ 2 / 4 = Q3 at q ⊢
  generalize (x2 - x1 - 1) ^ 2 / 4 = Q2 at q ⊢
  simp only [min_def, max_def]
  split_ifs <;>
    (exfalso; omega)

set_option maxHeartbeats 400000 in
theorem pair_H0H1_c1_h3 (n x1 x2 : ℤ) (_hn : 0 ≤ n) (hH0 : (-1 ≤ x1 ∧ x1 ≤ 0 ∧ x2 - 1 = 2 * (2 * n + 3)))
    (hH1 : (x2 - 2 * n - 4 - (x1 + 1) = 2 * n + 3 - 1 ∧ 0 < x1 + 1 ∧ x1 + 1 < 2 * n + 3)) :
    paperNearStairAltValue (2 * n + 3) (x1, x2 - 1) + (x1 - x2) =
      paperNearStairAltValue (2 * n + 3) (x1 + 1, x2 - 2 * n - 4) + ((n + 2) * x1 - (n + 3) * x2) + (n + 2) * (n + 3) := by
  rw [nsav_eq, nsav_eq]
  have e2 : x2 - 1 - x1 = (x2 - x1) - 1 := by ring
  have e3 : x2 - 2 * n - 4 - (x1 + 1) = (x2 - x1) - 2 * n - 5 := by ring
  rw [e2, e3]
  have q := quad_H0H1 n (x2 - x1)
  generalize (x2 - x1 - 2 * n - 5) ^ 2 / 4 = Q3 at q ⊢
  generalize (x2 - x1 - 1) ^ 2 / 4 = Q2 at q ⊢
  simp only [min_def, max_def]
  split_ifs <;>
    first
      | (exfalso; omega)
      | linarith

set_option maxHeartbeats 400000 in
theorem pair_H0H1_c1_h4 (n x1 x2 : ℤ) (_hn : 0 ≤ n) (hH0 : (-1 ≤ x1 ∧ x1 ≤ 0 ∧ x2 - 1 = 2 * (2 * n + 3)))
    (hH1 : (x1 + 1 = -1 ∧ 2 * n + 3 + 1 ≤ x2 - 2 * n - 4 ∧ x2 - 2 * n - 4 ≤ 2 * (2 * n + 3))) :
    paperNearStairAltValue (2 * n + 3) (x1, x2 - 1) + (x1 - x2) =
      paperNearStairAltValue (2 * n + 3) (x1 + 1, x2 - 2 * n - 4) + ((n + 2) * x1 - (n + 3) * x2) + (n + 2) * (n + 3) := by
  rw [nsav_eq, nsav_eq]
  have e2 : x2 - 1 - x1 = (x2 - x1) - 1 := by ring
  have e3 : x2 - 2 * n - 4 - (x1 + 1) = (x2 - x1) - 2 * n - 5 := by ring
  rw [e2, e3]
  have q := quad_H0H1 n (x2 - x1)
  generalize (x2 - x1 - 2 * n - 5) ^ 2 / 4 = Q3 at q ⊢
  generalize (x2 - x1 - 1) ^ 2 / 4 = Q2 at q ⊢
  simp only [min_def, max_def]
  split_ifs <;>
    (exfalso; omega)

set_option maxHeartbeats 400000 in
theorem pair_H0H1_c1_h5 (n x1 x2 : ℤ) (_hn : 0 ≤ n) (hH0 : (-1 ≤ x1 ∧ x1 ≤ 0 ∧ x2 - 1 = 2 * (2 * n + 3)))
    (hH1 : (x1 + 1 = 2 * n + 3 + 1 ∧ 2 * n + 3 - 2 ≤ x2 - 2 * n - 4 ∧ x2 - 2 * n - 4 ≤ 2 * (2 * n + 3) - 3)) :
    paperNearStairAltValue (2 * n + 3) (x1, x2 - 1) + (x1 - x2) =
      paperNearStairAltValue (2 * n + 3) (x1 + 1, x2 - 2 * n - 4) + ((n + 2) * x1 - (n + 3) * x2) + (n + 2) * (n + 3) := by
  rw [nsav_eq, nsav_eq]
  have e2 : x2 - 1 - x1 = (x2 - x1) - 1 := by ring
  have e3 : x2 - 2 * n - 4 - (x1 + 1) = (x2 - x1) - 2 * n - 5 := by ring
  rw [e2, e3]
  have q := quad_H0H1 n (x2 - x1)
  generalize (x2 - x1 - 2 * n - 5) ^ 2 / 4 = Q3 at q ⊢
  generalize (x2 - x1 - 1) ^ 2 / 4 = Q2 at q ⊢
  simp only [min_def, max_def]
  split_ifs <;>
    (exfalso; omega)

set_option maxHeartbeats 400000 in
theorem pair_H0H1_c1_h6 (n x1 x2 : ℤ) (_hn : 0 ≤ n) (hH0 : (-1 ≤ x1 ∧ x1 ≤ 0 ∧ x2 - 1 = 2 * (2 * n + 3)))
    (hH1 : (0 ≤ x1 + 1 ∧ x1 + 1 ≤ 2 * n + 3 ∧ 1 ≤ x2 - 2 * n - 4 ∧ x2 - 2 * n - 4 ≤ 3 * (2 * n + 3) - 3 ∧ -1 ≤ x2 - 2 * n - 4 - (x1 + 1) ∧ x2 - 2 * n - 4 - (x1 + 1) ≤ 2 * (2 * n + 3) - 1)) :
    paperNearStairAltValue (2 * n + 3) (x1, x2 - 1) + (x1 - x2) =
      paperNearStairAltValue (2 * n + 3) (x1 + 1, x2 - 2 * n - 4) + ((n + 2) * x1 - (n + 3) * x2) + (n + 2) * (n + 3) := by
  rw [nsav_eq, nsav_eq]
  have e2 : x2 - 1 - x1 = (x2 - x1) - 1 := by ring
  have e3 : x2 - 2 * n - 4 - (x1 + 1) = (x2 - x1) - 2 * n - 5 := by ring
  rw [e2, e3]
  have q := quad_H0H1 n (x2 - x1)
  generalize (x2 - x1 - 2 * n - 5) ^ 2 / 4 = Q3 at q ⊢
  generalize (x2 - x1 - 1) ^ 2 / 4 = Q2 at q ⊢
  simp only [min_def, max_def]
  split_ifs <;>
    first
      | (exfalso; omega)
      | linarith

set_option maxHeartbeats 400000 in
/-- `H0-H1`, the case 1 of `H0`, split by the case of `H1`. -/
theorem pair_H0H1_c1 (n x1 x2 : ℤ) (hn : 0 ≤ n) (hH0 : (-1 ≤ x1 ∧ x1 ≤ 0 ∧ x2 - 1 = 2 * (2 * n + 3)))
    (hH1 : (x1 + 1, x2 - 2 * n - 4) ∈ paperNearStairAltTile (2 * n + 3)) :
    paperNearStairAltValue (2 * n + 3) (x1, x2 - 1) + (x1 - x2) =
      paperNearStairAltValue (2 * n + 3) (x1 + 1, x2 - 2 * n - 4) + ((n + 2) * x1 - (n + 3) * x2) + (n + 2) * (n + 3) := by
  rw [mem_altTile_explicit] at hH1
  rcases hH1 with h | h | h | h | h | h
  · exact pair_H0H1_c1_h1 n x1 x2 hn hH0 h
  · exact pair_H0H1_c1_h2 n x1 x2 hn hH0 h
  · exact pair_H0H1_c1_h3 n x1 x2 hn hH0 h
  · exact pair_H0H1_c1_h4 n x1 x2 hn hH0 h
  · exact pair_H0H1_c1_h5 n x1 x2 hn hH0 h
  · exact pair_H0H1_c1_h6 n x1 x2 hn hH0 h

set_option maxHeartbeats 400000 in
theorem pair_H0H1_c6_h1 (n x1 x2 : ℤ) (_hn : 0 ≤ n) (hH0 : (0 ≤ x1 ∧ x1 ≤ 2 * n + 3 ∧ 1 ≤ x2 - 1 ∧ x2 - 1 ≤ 3 * (2 * n + 3) - 3 ∧ -1 ≤ x2 - 1 - x1 ∧ x2 - 1 - x1 ≤ 2 * (2 * n + 3) - 1))
    (hH1 : (-1 ≤ x1 + 1 ∧ x1 + 1 ≤ 0 ∧ x2 - 2 * n - 4 = 2 * (2 * n + 3))) :
    paperNearStairAltValue (2 * n + 3) (x1, x2 - 1) + (x1 - x2) =
      paperNearStairAltValue (2 * n + 3) (x1 + 1, x2 - 2 * n - 4) + ((n + 2) * x1 - (n + 3) * x2) + (n + 2) * (n + 3) := by
  rw [nsav_eq, nsav_eq]
  have e2 : x2 - 1 - x1 = (x2 - x1) - 1 := by ring
  have e3 : x2 - 2 * n - 4 - (x1 + 1) = (x2 - x1) - 2 * n - 5 := by ring
  rw [e2, e3]
  have q := quad_H0H1 n (x2 - x1)
  generalize (x2 - x1 - 2 * n - 5) ^ 2 / 4 = Q3 at q ⊢
  generalize (x2 - x1 - 1) ^ 2 / 4 = Q2 at q ⊢
  simp only [min_def, max_def]
  split_ifs <;>
    (exfalso; omega)

set_option maxHeartbeats 400000 in
theorem pair_H0H1_c6_h2 (n x1 x2 : ℤ) (_hn : 0 ≤ n) (hH0 : (0 ≤ x1 ∧ x1 ≤ 2 * n + 3 ∧ 1 ≤ x2 - 1 ∧ x2 - 1 ≤ 3 * (2 * n + 3) - 3 ∧ -1 ≤ x2 - 1 - x1 ∧ x2 - 1 - x1 ≤ 2 * (2 * n + 3) - 1))
    (hH1 : (2 * n + 3 ≤ x1 + 1 ∧ x1 + 1 ≤ 2 * n + 3 + 1 ∧ x2 - 2 * n - 4 = 2 * n + 3 - 2)) :
    paperNearStairAltValue (2 * n + 3) (x1, x2 - 1) + (x1 - x2) =
      paperNearStairAltValue (2 * n + 3) (x1 + 1, x2 - 2 * n - 4) + ((n + 2) * x1 - (n + 3) * x2) + (n + 2) * (n + 3) := by
  rw [nsav_eq, nsav_eq]
  have e2 : x2 - 1 - x1 = (x2 - x1) - 1 := by ring
  have e3 : x2 - 2 * n - 4 - (x1 + 1) = (x2 - x1) - 2 * n - 5 := by ring
  rw [e2, e3]
  have q := quad_H0H1 n (x2 - x1)
  generalize (x2 - x1 - 2 * n - 5) ^ 2 / 4 = Q3 at q ⊢
  generalize (x2 - x1 - 1) ^ 2 / 4 = Q2 at q ⊢
  simp only [min_def, max_def]
  split_ifs <;>
    first
      | (exfalso; omega)
      | linarith
      | (have h : x2 - x1 = 2 * n + 3 := (by omega); linarith)
      | (have h : x2 - x1 = 2 * n + 2 := (by omega); linarith)

set_option maxHeartbeats 400000 in
theorem pair_H0H1_c6_h3 (n x1 x2 : ℤ) (_hn : 0 ≤ n) (hH0 : (0 ≤ x1 ∧ x1 ≤ 2 * n + 3 ∧ 1 ≤ x2 - 1 ∧ x2 - 1 ≤ 3 * (2 * n + 3) - 3 ∧ -1 ≤ x2 - 1 - x1 ∧ x2 - 1 - x1 ≤ 2 * (2 * n + 3) - 1))
    (hH1 : (x2 - 2 * n - 4 - (x1 + 1) = 2 * n + 3 - 1 ∧ 0 < x1 + 1 ∧ x1 + 1 < 2 * n + 3)) :
    paperNearStairAltValue (2 * n + 3) (x1, x2 - 1) + (x1 - x2) =
      paperNearStairAltValue (2 * n + 3) (x1 + 1, x2 - 2 * n - 4) + ((n + 2) * x1 - (n + 3) * x2) + (n + 2) * (n + 3) := by
  rw [nsav_eq, nsav_eq]
  have e2 : x2 - 1 - x1 = (x2 - x1) - 1 := by ring
  have e3 : x2 - 2 * n - 4 - (x1 + 1) = (x2 - x1) - 2 * n - 5 := by ring
  rw [e2, e3]
  have q := quad_H0H1 n (x2 - x1)
  generalize (x2 - x1 - 2 * n - 5) ^ 2 / 4 = Q3 at q ⊢
  generalize (x2 - x1 - 1) ^ 2 / 4 = Q2 at q ⊢
  simp only [min_def, max_def]
  split_ifs <;>
    (exfalso; omega)

set_option maxHeartbeats 400000 in
theorem pair_H0H1_c6_h4 (n x1 x2 : ℤ) (_hn : 0 ≤ n) (hH0 : (0 ≤ x1 ∧ x1 ≤ 2 * n + 3 ∧ 1 ≤ x2 - 1 ∧ x2 - 1 ≤ 3 * (2 * n + 3) - 3 ∧ -1 ≤ x2 - 1 - x1 ∧ x2 - 1 - x1 ≤ 2 * (2 * n + 3) - 1))
    (hH1 : (x1 + 1 = -1 ∧ 2 * n + 3 + 1 ≤ x2 - 2 * n - 4 ∧ x2 - 2 * n - 4 ≤ 2 * (2 * n + 3))) :
    paperNearStairAltValue (2 * n + 3) (x1, x2 - 1) + (x1 - x2) =
      paperNearStairAltValue (2 * n + 3) (x1 + 1, x2 - 2 * n - 4) + ((n + 2) * x1 - (n + 3) * x2) + (n + 2) * (n + 3) := by
  rw [nsav_eq, nsav_eq]
  have e2 : x2 - 1 - x1 = (x2 - x1) - 1 := by ring
  have e3 : x2 - 2 * n - 4 - (x1 + 1) = (x2 - x1) - 2 * n - 5 := by ring
  rw [e2, e3]
  have q := quad_H0H1 n (x2 - x1)
  generalize (x2 - x1 - 2 * n - 5) ^ 2 / 4 = Q3 at q ⊢
  generalize (x2 - x1 - 1) ^ 2 / 4 = Q2 at q ⊢
  simp only [min_def, max_def]
  split_ifs <;>
    (exfalso; omega)

set_option maxHeartbeats 400000 in
theorem pair_H0H1_c6_h5 (n x1 x2 : ℤ) (_hn : 0 ≤ n) (hH0 : (0 ≤ x1 ∧ x1 ≤ 2 * n + 3 ∧ 1 ≤ x2 - 1 ∧ x2 - 1 ≤ 3 * (2 * n + 3) - 3 ∧ -1 ≤ x2 - 1 - x1 ∧ x2 - 1 - x1 ≤ 2 * (2 * n + 3) - 1))
    (hH1 : (x1 + 1 = 2 * n + 3 + 1 ∧ 2 * n + 3 - 2 ≤ x2 - 2 * n - 4 ∧ x2 - 2 * n - 4 ≤ 2 * (2 * n + 3) - 3)) :
    paperNearStairAltValue (2 * n + 3) (x1, x2 - 1) + (x1 - x2) =
      paperNearStairAltValue (2 * n + 3) (x1 + 1, x2 - 2 * n - 4) + ((n + 2) * x1 - (n + 3) * x2) + (n + 2) * (n + 3) := by
  rw [nsav_eq, nsav_eq]
  have e2 : x2 - 1 - x1 = (x2 - x1) - 1 := by ring
  have e3 : x2 - 2 * n - 4 - (x1 + 1) = (x2 - x1) - 2 * n - 5 := by ring
  rw [e2, e3]
  have q := quad_H0H1 n (x2 - x1)
  generalize (x2 - x1 - 2 * n - 5) ^ 2 / 4 = Q3 at q ⊢
  generalize (x2 - x1 - 1) ^ 2 / 4 = Q2 at q ⊢
  simp only [min_def, max_def]
  split_ifs <;>
    first
      | (exfalso; omega)
      | linarith

set_option maxHeartbeats 400000 in
theorem pair_H0H1_c6_h6 (n x1 x2 : ℤ) (_hn : 0 ≤ n) (hH0 : (0 ≤ x1 ∧ x1 ≤ 2 * n + 3 ∧ 1 ≤ x2 - 1 ∧ x2 - 1 ≤ 3 * (2 * n + 3) - 3 ∧ -1 ≤ x2 - 1 - x1 ∧ x2 - 1 - x1 ≤ 2 * (2 * n + 3) - 1))
    (hH1 : (0 ≤ x1 + 1 ∧ x1 + 1 ≤ 2 * n + 3 ∧ 1 ≤ x2 - 2 * n - 4 ∧ x2 - 2 * n - 4 ≤ 3 * (2 * n + 3) - 3 ∧ -1 ≤ x2 - 2 * n - 4 - (x1 + 1) ∧ x2 - 2 * n - 4 - (x1 + 1) ≤ 2 * (2 * n + 3) - 1)) :
    paperNearStairAltValue (2 * n + 3) (x1, x2 - 1) + (x1 - x2) =
      paperNearStairAltValue (2 * n + 3) (x1 + 1, x2 - 2 * n - 4) + ((n + 2) * x1 - (n + 3) * x2) + (n + 2) * (n + 3) := by
  rw [nsav_eq, nsav_eq]
  have e2 : x2 - 1 - x1 = (x2 - x1) - 1 := by ring
  have e3 : x2 - 2 * n - 4 - (x1 + 1) = (x2 - x1) - 2 * n - 5 := by ring
  rw [e2, e3]
  have q := quad_H0H1 n (x2 - x1)
  generalize (x2 - x1 - 2 * n - 5) ^ 2 / 4 = Q3 at q ⊢
  generalize (x2 - x1 - 1) ^ 2 / 4 = Q2 at q ⊢
  simp only [min_def, max_def]
  split_ifs <;>
    first
      | (exfalso; omega)
      | linarith

set_option maxHeartbeats 400000 in
/-- `H0-H1`, the case 6 of `H0`, split by the case of `H1`. -/
theorem pair_H0H1_c6 (n x1 x2 : ℤ) (hn : 0 ≤ n) (hH0 : (0 ≤ x1 ∧ x1 ≤ 2 * n + 3 ∧ 1 ≤ x2 - 1 ∧ x2 - 1 ≤ 3 * (2 * n + 3) - 3 ∧ -1 ≤ x2 - 1 - x1 ∧ x2 - 1 - x1 ≤ 2 * (2 * n + 3) - 1))
    (hH1 : (x1 + 1, x2 - 2 * n - 4) ∈ paperNearStairAltTile (2 * n + 3)) :
    paperNearStairAltValue (2 * n + 3) (x1, x2 - 1) + (x1 - x2) =
      paperNearStairAltValue (2 * n + 3) (x1 + 1, x2 - 2 * n - 4) + ((n + 2) * x1 - (n + 3) * x2) + (n + 2) * (n + 3) := by
  rw [mem_altTile_explicit] at hH1
  rcases hH1 with h | h | h | h | h | h
  · exact pair_H0H1_c6_h1 n x1 x2 hn hH0 h
  · exact pair_H0H1_c6_h2 n x1 x2 hn hH0 h
  · exact pair_H0H1_c6_h3 n x1 x2 hn hH0 h
  · exact pair_H0H1_c6_h4 n x1 x2 hn hH0 h
  · exact pair_H0H1_c6_h5 n x1 x2 hn hH0 h
  · exact pair_H0H1_c6_h6 n x1 x2 hn hH0 h

set_option maxHeartbeats 400000 in
theorem pair_H0H1_c2 (n x1 x2 : ℤ) (_hn : 0 ≤ n) (hH0 : (2 * n + 3 ≤ x1 ∧ x1 ≤ 2 * n + 3 + 1 ∧ x2 - 1 = 2 * n + 3 - 2))
    (hH1 : (x1 + 1, x2 - 2 * n - 4) ∈ paperNearStairAltTile (2 * n + 3)) :
    paperNearStairAltValue (2 * n + 3) (x1, x2 - 1) + (x1 - x2) =
      paperNearStairAltValue (2 * n + 3) (x1 + 1, x2 - 2 * n - 4) + ((n + 2) * x1 - (n + 3) * x2) + (n + 2) * (n + 3) := by
  rw [mem_altTile_explicit] at hH1
  rw [nsav_eq, nsav_eq]
  have e2 : x2 - 1 - x1 = (x2 - x1) - 1 := by ring
  have e3 : x2 - 2 * n - 4 - (x1 + 1) = (x2 - x1) - 2 * n - 5 := by ring
  rw [e2, e3]
  have q := quad_H0H1 n (x2 - x1)
  generalize (x2 - x1 - 2 * n - 5) ^ 2 / 4 = Q3 at q ⊢
  generalize (x2 - x1 - 1) ^ 2 / 4 = Q2 at q ⊢
  rcases hH1 with ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ |
      ⟨h7, h8, h9, h10, h11, h12⟩ <;>
  simp only [min_def, max_def] <;>
  split_ifs <;>
    (exfalso; omega)

set_option maxHeartbeats 400000 in
theorem pair_H0H1_c3 (n x1 x2 : ℤ) (_hn : 0 ≤ n) (hH0 : (x2 - 1 - x1 = 2 * n + 3 - 1 ∧ 0 < x1 ∧ x1 < 2 * n + 3))
    (hH1 : (x1 + 1, x2 - 2 * n - 4) ∈ paperNearStairAltTile (2 * n + 3)) :
    paperNearStairAltValue (2 * n + 3) (x1, x2 - 1) + (x1 - x2) =
      paperNearStairAltValue (2 * n + 3) (x1 + 1, x2 - 2 * n - 4) + ((n + 2) * x1 - (n + 3) * x2) + (n + 2) * (n + 3) := by
  rw [mem_altTile_explicit] at hH1
  rw [nsav_eq, nsav_eq]
  have e2 : x2 - 1 - x1 = (x2 - x1) - 1 := by ring
  have e3 : x2 - 2 * n - 4 - (x1 + 1) = (x2 - x1) - 2 * n - 5 := by ring
  rw [e2, e3]
  have q := quad_H0H1 n (x2 - x1)
  generalize (x2 - x1 - 2 * n - 5) ^ 2 / 4 = Q3 at q ⊢
  generalize (x2 - x1 - 1) ^ 2 / 4 = Q2 at q ⊢
  rcases hH1 with ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ |
      ⟨h7, h8, h9, h10, h11, h12⟩ <;>
  simp only [min_def, max_def] <;>
  split_ifs <;>
    first
      | (exfalso; omega)
      | linarith

set_option maxHeartbeats 400000 in
theorem pair_H0H1_c4 (n x1 x2 : ℤ) (_hn : 0 ≤ n) (hH0 : (x1 = -1 ∧ 2 * n + 3 + 1 ≤ x2 - 1 ∧ x2 - 1 ≤ 2 * (2 * n + 3)))
    (hH1 : (x1 + 1, x2 - 2 * n - 4) ∈ paperNearStairAltTile (2 * n + 3)) :
    paperNearStairAltValue (2 * n + 3) (x1, x2 - 1) + (x1 - x2) =
      paperNearStairAltValue (2 * n + 3) (x1 + 1, x2 - 2 * n - 4) + ((n + 2) * x1 - (n + 3) * x2) + (n + 2) * (n + 3) := by
  rw [mem_altTile_explicit] at hH1
  rw [nsav_eq, nsav_eq]
  have e2 : x2 - 1 - x1 = (x2 - x1) - 1 := by ring
  have e3 : x2 - 2 * n - 4 - (x1 + 1) = (x2 - x1) - 2 * n - 5 := by ring
  rw [e2, e3]
  have q := quad_H0H1 n (x2 - x1)
  generalize (x2 - x1 - 2 * n - 5) ^ 2 / 4 = Q3 at q ⊢
  generalize (x2 - x1 - 1) ^ 2 / 4 = Q2 at q ⊢
  rcases hH1 with ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ |
      ⟨h7, h8, h9, h10, h11, h12⟩ <;>
  simp only [min_def, max_def] <;>
  split_ifs <;>
    first
      | (exfalso; omega)
      | linarith

set_option maxHeartbeats 400000 in
theorem pair_H0H1_c5 (n x1 x2 : ℤ) (_hn : 0 ≤ n) (hH0 : (x1 = 2 * n + 3 + 1 ∧ 2 * n + 3 - 2 ≤ x2 - 1 ∧ x2 - 1 ≤ 2 * (2 * n + 3) - 3))
    (hH1 : (x1 + 1, x2 - 2 * n - 4) ∈ paperNearStairAltTile (2 * n + 3)) :
    paperNearStairAltValue (2 * n + 3) (x1, x2 - 1) + (x1 - x2) =
      paperNearStairAltValue (2 * n + 3) (x1 + 1, x2 - 2 * n - 4) + ((n + 2) * x1 - (n + 3) * x2) + (n + 2) * (n + 3) := by
  rw [mem_altTile_explicit] at hH1
  rw [nsav_eq, nsav_eq]
  have e2 : x2 - 1 - x1 = (x2 - x1) - 1 := by ring
  have e3 : x2 - 2 * n - 4 - (x1 + 1) = (x2 - x1) - 2 * n - 5 := by ring
  rw [e2, e3]
  have q := quad_H0H1 n (x2 - x1)
  generalize (x2 - x1 - 2 * n - 5) ^ 2 / 4 = Q3 at q ⊢
  generalize (x2 - x1 - 1) ^ 2 / 4 = Q2 at q ⊢
  rcases hH1 with ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ |
      ⟨h7, h8, h9, h10, h11, h12⟩ <;>
  simp only [min_def, max_def] <;>
  split_ifs <;>
    (exfalso; omega)

/-- `H0-H1`: the two alternate heads agree up to `(n+2)(n+3)` on their shared sites. -/
theorem pair_H0H1 (n x1 x2 : ℤ) (hn : 0 ≤ n) (hH0 : (x1, x2 - 1) ∈ paperNearStairAltTile (2 * n + 3))
    (hH1 : (x1 + 1, x2 - 2 * n - 4) ∈ paperNearStairAltTile (2 * n + 3)) :
    paperNearStairAltValue (2 * n + 3) (x1, x2 - 1) + (x1 - x2) =
      paperNearStairAltValue (2 * n + 3) (x1 + 1, x2 - 2 * n - 4) + ((n + 2) * x1 - (n + 3) * x2) + (n + 2) * (n + 3) := by
  rw [mem_altTile_explicit] at hH0
  rcases hH0 with h | h | h | h | h | h
  · exact pair_H0H1_c1 n x1 x2 hn h hH1
  · exact pair_H0H1_c2 n x1 x2 hn h hH1
  · exact pair_H0H1_c3 n x1 x2 hn h hH1
  · exact pair_H0H1_c4 n x1 x2 hn h hH1
  · exact pair_H0H1_c5 n x1 x2 hn h hH1
  · exact pair_H0H1_c6 n x1 x2 hn h hH1

end FLatticePaper.Tiles.EvenPlusPairs
