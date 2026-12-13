import FLatticePaper.Tiles.LStepDouble
import FLatticePaper.Tiles.EvenPlusBase
import FLatticePaper.Tiles.SwapBaseTiles
import FLatticePaper.Tiles.ConnectedL

/-! # The minus even L-corrections at `2^(n+1)` (`k = 0`) and at `2^(n+1) 3^k`

At `w = 2^(n+1)` the minus even L-correction has no bridge: its pieces are the stem `T(2^n)` at `(-1, 2n+5)`, the enlarged tile
`T^d_{1/1}` at `(2n+3, 6n+9)` and the head `T̂(2^n)` at `(1,3)` (`k0_short`), and for the elongated one a second head at
`(2, -2n)` (`k0_elong`); the odometers are the base odometers of `2^n` (`lemma:basecase_2k_odd_std`, `lemma:basecase_2k_odd_alt`).
The stem and the first head agree with the constant `-(n^2+5n+7)` on their overlap outside the exceptional set of the head
(`pair_SH0`): the quadratic parts differ by `-(n+2)u + (n+2)(n+3)` (`EvenPlusPairs.quad_H0H1`), and the rest is a case check
(`core_SH0`). The enlarged tile meets the stem in `(2n+3, 6n+9)` and the head in `(2n+4, 6n+8)` (`pair_SE`, `pair_EH0`). The second
head is a lattice translate of the first (`LStepDouble.head_pair`); it meets the stem in `(1, 2n+5)`, a point of the first head
outside its exceptional set, and misses the enlarged tile. With `LStepDouble.prefix_agree` this gives the minus corrections at
`2^(n+1) 3^k` for every `k` (`minus_prefix_agree`). -/

namespace FLatticePaper.Tiles.LStepBaseMinus

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.Standard (nstairF nstairN IsBase)
open FLatticePaper.Tiles.SurgicalWeak (PaperBaseCond)
open FLatticePaper.Tiles.JointGlue (pieceVal PiecesAgree)
open FLatticePaper.Tiles.JointInduction (GoodBelow)
open FLatticePaper.Tiles.LSidesEvenK (wk)
open FLatticePaper.Tiles.LStepDouble
open FLatticePaper.Tiles.EvenPlusPairs (zOneD nsv_eq nsav_eq mem_nstairF_explicit mem_altTile_explicit quad_H0H1)
open FLatticePaper.Tiles.EvenPlusBase (placed_iff pbc_two_stem pal_two_head mem_nstairN_iff zTileOdo_oneD)

/-! ### The vectors and offsets at `2^(n+1)` -/

theorem vP1_two (n : ℕ) : vP1 (List.replicate (n + 1) Digit.two) = (2 * (n : ℤ) + 4, 2 * (n : ℤ) + 2) := by
  rw [vP1, BaseTileProps.parents_two]
  ext <;> simp [texV1Odd] <;> ring

theorem vP2_two (n : ℕ) : vP2 (List.replicate (n + 1) Digit.two) = (-1, 2 * (n : ℤ) + 3) := by
  rw [vP2, BaseTileProps.parents_two]
  ext; all_goals simp [texV2]; all_goals ring

theorem vQ1_two (n : ℕ) : vQ1 (List.replicate (n + 1) Digit.two) = (1, 1) := by
  rw [vQ1, BaseTileProps.parents_two]
  rfl

theorem vQ2_two (n : ℕ) : vQ2 (List.replicate (n + 1) Digit.two) = (0, 2) := by
  rw [vQ2, BaseTileProps.parents_two]
  ext <;> simp [texV2]

theorem aP2_two (n : ℕ) : aP2 (List.replicate (n + 1) Digit.two) = ((n : ℤ) + 1, -((n : ℤ) + 2)) := by
  rw [aP2, BaseTileProps.parents_two]
  ext; all_goals simp [offsetA]; all_goals ring

theorem off0 (n : ℕ) : evenLInitOff (List.replicate (n + 1) Digit.two) false = (-1, 2 * (n : ℤ) + 5) := by
  ext; all_goals simp [evenLInitOff, q0Off, SurgicalDict.offsetQ0, w1_two, vQ2_two, vP2_two]; all_goals ring

theorem aff0 (n : ℕ) : evenLInitAff (List.replicate (n + 1) Digit.two) false = ((n : ℤ) + 2, -((n : ℤ) + 3)) := by
  ext <;> simp [evenLInitAff, q0Aff, w1_two, BaseTileProps.parents_two, pairAffine, offsetA, aP2_two] <;> ring

theorem offB (n : ℕ) : altOff (List.replicate (n + 1) Digit.two) (cBf false 0) = (2 * (n : ℤ) + 3, 4 * (n : ℤ) + 3) := by
  ext <;> simp [altOff, SurgicalAlt.coeffOff, cBf, evenKCoeff, vP1_two, vP2_two, vQ1_two, vQ2_two] <;> ring

theorem affB (n : ℕ) : altAff (List.replicate (n + 1) Digit.two) (cBf false 0) = ((n : ℤ), -((n : ℤ) + 1)) := by
  ext <;> simp [altAff, SurgicalAlt.coeffAffine, cBf, evenKCoeff, BaseTileProps.parents_two]

theorem offH0 (n : ℕ) : altOff (List.replicate (n + 1) Digit.two) (hcf false 0 0) = (2, -2 * (n : ℤ) - 2) := by
  ext; all_goals simp [altOff, SurgicalAlt.coeffOff, hcf, cBf, evenKCoeff, vP1_two, vP2_two, vQ1_two, vQ2_two]; all_goals ring

theorem affH0 (n : ℕ) : altAff (List.replicate (n + 1) Digit.two) (hcf false 0 0) = (-((n : ℤ) + 1), (n : ℤ) + 2) := by
  ext; all_goals simp [altAff, SurgicalAlt.coeffAffine, hcf, cBf, evenKCoeff, BaseTileProps.parents_two]; all_goals ring

theorem offH1 (n : ℕ) : altOff (List.replicate (n + 1) Digit.two) (hcf false 0 1) = (3, -4 * (n : ℤ) - 5) := by
  ext; all_goals simp [altOff, SurgicalAlt.coeffOff, hcf, cBf, evenKCoeff, vP1_two, vP2_two, vQ1_two, vQ2_two]; all_goals ring

theorem affH1 (n : ℕ) :
    altAff (List.replicate (n + 1) Digit.two) (hcf false 0 1) = (-2 * (n : ℤ) - 2, 2 * (n : ℤ) + 4) := by
  ext <;> simp [altAff, SurgicalAlt.coeffAffine, hcf, cBf, evenKCoeff, BaseTileProps.parents_two] <;> ring

/-! ### The pieces at `k = 0` -/

/-- The stem. -/
def mS (R : PartialOdometer) (n : ℕ) : Piece := stdPiece R (-1, 2 * (n : ℤ) + 5) ((n : ℤ) + 2, -((n : ℤ) + 3))

/-- The enlarged tile. -/
def mE (n : ℕ) : Piece := stdPiece enlOdo (2 * (n : ℤ) + 3, 6 * (n : ℤ) + 9) (2 * (n : ℤ) + 2, -(2 * (n : ℤ) + 4))

/-- The first head, exempt at the points of `A` in the stem. -/
def mH0 (R H : PartialOdometer) (n : ℕ) : Piece :=
  { odo := H, off := (1, 3), aff := (1, -1),
    exc := {x | x - ((1 : ℤ), (3 : ℤ)) + ((0 : ℤ), (1 : ℤ)) ∈ paperNearStairAltA (2 * (n : ℤ) + 3) ∧
      x ∈ R.dom.image (· + ((-1 : ℤ), 2 * (n : ℤ) + 5))} }

/-- The second head. -/
def mH1 (H : PartialOdometer) (n : ℕ) : Piece := stdPiece H (2, -2 * (n : ℤ)) (-(n : ℤ), (n : ℤ) + 1)

theorem shape_k0_short (R B H : PartialOdometer) (P : Word) (o0 a0 : Site) :
    shapeL R B H P 0 o0 a0 false false =
      [stemF R P o0 a0 false 0, stdPiece enlOdo (o0 + altOff P (cBf false 0) + ((1 : ℤ), (1 : ℤ))) (a0 + altAff P (cBf false 0)),
        headF R H P 0 o0 a0 false 0] := rfl

theorem shape_k0_elong (R B H : PartialOdometer) (P : Word) (o0 a0 : Site) :
    shapeL R B H P 0 o0 a0 false true =
      [stemF R P o0 a0 false 0, stdPiece enlOdo (o0 + altOff P (cBf false 0) + ((1 : ℤ), (1 : ℤ))) (a0 + altAff P (cBf false 0)),
        headF R H P 0 o0 a0 false 0, headF R H P 0 o0 a0 false 1] := rfl

theorem eS (R : PartialOdometer) (n : ℕ) :
    stemF R (List.replicate (n + 1) Digit.two) (evenLInitOff (List.replicate (n + 1) Digit.two) false)
      (evenLInitAff (List.replicate (n + 1) Digit.two) false) false 0 = mS R n := by
  unfold stemF mS
  exact std_eq _ _ _ _ _ (by rw [off0]; ext <;> simp [altOff, SurgicalAlt.coeffOff])
    (by rw [aff0]; ext <;> simp [altAff, SurgicalAlt.coeffAffine])

theorem eE (n : ℕ) :
    stdPiece enlOdo (evenLInitOff (List.replicate (n + 1) Digit.two) false +
        altOff (List.replicate (n + 1) Digit.two) (cBf false 0) + ((1 : ℤ), (1 : ℤ)))
      (evenLInitAff (List.replicate (n + 1) Digit.two) false + altAff (List.replicate (n + 1) Digit.two) (cBf false 0)) =
      mE n := by
  unfold mE
  exact std_eq _ _ _ _ _ (by rw [off0, offB]; ext; all_goals simp; all_goals ring) (by rw [aff0, affB]; ext <;> simp <;> ring)

theorem eH0 (R H : PartialOdometer) (n : ℕ) :
    headF R H (List.replicate (n + 1) Digit.two) 0 (evenLInitOff (List.replicate (n + 1) Digit.two) false)
      (evenLInitAff (List.replicate (n + 1) Digit.two) false) false 0 = mH0 R H n := by
  have e1 : evenLInitOff (List.replicate (n + 1) Digit.two) false + altOff (List.replicate (n + 1) Digit.two) (hcf false 0 0) =
      ((1 : ℤ), (3 : ℤ)) := by
    rw [off0, offH0]; ext; all_goals simp; all_goals ring
  have e2 : evenLInitOff (List.replicate (n + 1) Digit.two) false +
      altOff (List.replicate (n + 1) Digit.two) (((0 : ℕ) : ℤ) • (evenKCoeff false false true).1) =
      ((-1 : ℤ), 2 * (n : ℤ) + 5) := by
    rw [off0]; ext <;> simp [altOff, SurgicalAlt.coeffOff]
  have e3 : 2 * ((List.replicate (n + 1) Digit.two).length : ℤ) + 1 = 2 * (n : ℤ) + 3 := by
    simp only [List.length_replicate]; push_cast; ring
  refine piece_ext rfl ?_ ?_ ?_
  · exact e1
  · show evenLInitAff (List.replicate (n + 1) Digit.two) false + altAff (List.replicate (n + 1) Digit.two) (hcf false 0 0) =
      ((1 : ℤ), (-1 : ℤ))
    rw [aff0, affH0]; ext; all_goals simp; all_goals ring
  · show {x | x - (evenLInitOff (List.replicate (n + 1) Digit.two) false +
          altOff (List.replicate (n + 1) Digit.two) (hcf false 0 0)) + ((0 : ℤ), (1 : ℤ)) ∈
          paperNearStairAltA (2 * ((List.replicate (n + 1) Digit.two).length : ℤ) + 1) ∧
        x ∈ R.dom.image (· + (evenLInitOff (List.replicate (n + 1) Digit.two) false +
          altOff (List.replicate (n + 1) Digit.two) (((0 : ℕ) : ℤ) • (evenKCoeff false false true).1)))} =
      {x | x - ((1 : ℤ), (3 : ℤ)) + ((0 : ℤ), (1 : ℤ)) ∈ paperNearStairAltA (2 * (n : ℤ) + 3) ∧
        x ∈ R.dom.image (· + ((-1 : ℤ), 2 * (n : ℤ) + 5))}
    rw [e1, e2, e3]

theorem eH1 (R H : PartialOdometer) (n : ℕ) :
    headF R H (List.replicate (n + 1) Digit.two) 0 (evenLInitOff (List.replicate (n + 1) Digit.two) false)
      (evenLInitAff (List.replicate (n + 1) Digit.two) false) false 1 = mH1 H n := by
  refine piece_ext rfl ?_ ?_ ?_
  · show evenLInitOff (List.replicate (n + 1) Digit.two) false + altOff (List.replicate (n + 1) Digit.two) (hcf false 0 1) =
      ((2 : ℤ), -2 * (n : ℤ))
    rw [off0, offH1]; ext; all_goals simp; all_goals ring
  · show evenLInitAff (List.replicate (n + 1) Digit.two) false + altAff (List.replicate (n + 1) Digit.two) (hcf false 0 1) =
      (-(n : ℤ), (n : ℤ) + 1)
    rw [aff0, affH1]; ext <;> simp <;> ring
  · rfl

/-! ### Their sites and values -/

theorem mS_placed (R E : PartialOdometer) (n : ℕ) (hO : PaperBaseCond (List.replicate n Digit.two) R E) (x : Site) :
    x ∈ (mS R n).placed ↔ (x.1 + 1, x.2 - 2 * (n : ℤ) - 4) ∈ nstairF (2 * (n : ℤ) + 3) := by
  obtain ⟨hOd, -⟩ := pbc_two_stem n _ _ hO
  rw [placed_iff]
  show x - ((-1 : ℤ), 2 * (n : ℤ) + 5) ∈ R.dom ↔ _
  rw [hOd, mem_nstairN_iff]
  have e : x - ((-1 : ℤ), 2 * (n : ℤ) + 5) + ((0 : ℤ), (1 : ℤ)) = (x.1 + 1, x.2 - 2 * (n : ℤ) - 4) := by
    ext <;> (simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]; ring)
  rw [e]

theorem mS_val (R E : PartialOdometer) (n : ℕ) (hO : PaperBaseCond (List.replicate n Digit.two) R E) (x : Site)
    (hx : x ∈ (mS R n).placed) :
    pieceVal (mS R n) x = paperNearStairValue (2 * (n : ℤ) + 3) (x.1 + 1, x.2 - 2 * (n : ℤ) - 4) +
      (((n : ℤ) + 2) * x.1 - ((n : ℤ) + 3) * x.2) := by
  obtain ⟨-, hOv⟩ := pbc_two_stem n _ _ hO
  rw [placed_iff] at hx
  have hm : x - ((-1 : ℤ), 2 * (n : ℤ) + 5) ∈ R.dom := hx
  have h1 := hOv _ hm
  show R.val (x - ((-1 : ℤ), 2 * (n : ℤ) + 5)) + dotS ((n : ℤ) + 2, -((n : ℤ) + 3)) x = _
  rw [h1]
  have e : x - ((-1 : ℤ), 2 * (n : ℤ) + 5) + ((0 : ℤ), (1 : ℤ)) = (x.1 + 1, x.2 - 2 * (n : ℤ) - 4) := by
    ext <;> (simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]; ring)
  rw [e]
  simp only [dotS]
  ring

theorem mE_sites (n : ℕ) (x : Site) (h : x ∈ (mE n).placed) :
    (x.1 = 2 * (n : ℤ) + 3 ∧ x.2 = 6 * (n : ℤ) + 9) ∨ (x.1 = 2 * (n : ℤ) + 3 ∧ x.2 = 6 * (n : ℤ) + 10) ∨
      (x.1 = 2 * (n : ℤ) + 4 ∧ x.2 = 6 * (n : ℤ) + 9) ∨ (x.1 = 2 * (n : ℤ) + 4 ∧ x.2 = 6 * (n : ℤ) + 10) ∨
      (x.1 = 2 * (n : ℤ) + 2 ∧ x.2 = 6 * (n : ℤ) + 10) ∨ (x.1 = 2 * (n : ℤ) + 4 ∧ x.2 = 6 * (n : ℤ) + 8) := by
  rw [placed_iff] at h
  have h' : x - (2 * (n : ℤ) + 3, 6 * (n : ℤ) + 9) ∈ tileShape ZTile.oneD := List.mem_toFinset.1 h
  have e : x - (2 * (n : ℤ) + 3, 6 * (n : ℤ) + 9) = (x.1 - 2 * (n : ℤ) - 3, x.2 - 6 * (n : ℤ) - 9) := by
    ext <;> simp <;> ring
  rw [e] at h'
  have h2 : (x.1 - 2 * (n : ℤ) - 3, x.2 - 6 * (n : ℤ) - 9) ∈
      ([(0, 0), (0, 1), (1, 0), (1, 1), (-1, 1), (1, -1)] : List (ℤ × ℤ)) := by simpa [tileShape] using h'
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h2
  omega

theorem mE_val (n : ℕ) (x : Site) :
    pieceVal (mE n) x = zOneD (x.1 - 2 * (n : ℤ) - 3, x.2 - 6 * (n : ℤ) - 9) +
      ((2 * (n : ℤ) + 2) * x.1 - (2 * (n : ℤ) + 4) * x.2) := by
  have e : x - (2 * (n : ℤ) + 3, 6 * (n : ℤ) + 9) = (x.1 - 2 * (n : ℤ) - 3, x.2 - 6 * (n : ℤ) - 9) := by
    ext <;> simp <;> ring
  show zTileOdo ZTile.oneD (x - (2 * (n : ℤ) + 3, 6 * (n : ℤ) + 9)) + dotS (2 * (n : ℤ) + 2, -(2 * (n : ℤ) + 4)) x = _
  rw [e, zTileOdo_oneD]
  simp only [dotS]
  ring

theorem mH0_placed (R H Ea : PartialOdometer) (n : ℕ)
    (hA : SurgicalAlt.PaperAltBaseCond (List.replicate n Digit.two) H Ea) (x : Site) :
    x ∈ (mH0 R H n).placed ↔ (x.1 - 1, x.2 - 2) ∈ paperNearStairAltTile (2 * (n : ℤ) + 3) := by
  have hd := (pal_two_head n _ _ hA).1
  rw [placed_iff]
  show x - ((1 : ℤ), (3 : ℤ)) ∈ H.dom ↔ _
  rw [hd]
  have e : x - ((1 : ℤ), (3 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = (x.1 - 1, x.2 - 2) := by
    ext <;> (simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]; ring)
  rw [e]

theorem mH0_val (R H Ea : PartialOdometer) (n : ℕ)
    (hA : SurgicalAlt.PaperAltBaseCond (List.replicate n Digit.two) H Ea) (x : Site) (hx : x ∈ (mH0 R H n).placed) :
    pieceVal (mH0 R H n) x = paperNearStairAltValue (2 * (n : ℤ) + 3) (x.1 - 1, x.2 - 2) + (x.1 - x.2) := by
  have hv := (pal_two_head n _ _ hA).2
  rw [placed_iff] at hx
  have hm : x - ((1 : ℤ), (3 : ℤ)) ∈ H.dom := hx
  have h1 := hv _ hm
  show H.val (x - ((1 : ℤ), (3 : ℤ))) + dotS (1, -1) x = _
  rw [h1]
  have e : x - ((1 : ℤ), (3 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = (x.1 - 1, x.2 - 2) := by ext; all_goals simp; all_goals ring
  rw [e]
  simp only [dotS]
  ring

theorem mH0_exc (R H : PartialOdometer) (n : ℕ) (x : Site) :
    x ∈ (mH0 R H n).exc ↔ (x.1 - 1, x.2 - 2) ∈ paperNearStairAltA (2 * (n : ℤ) + 3) ∧ x ∈ (mS R n).placed := by
  have e : x - ((1 : ℤ), (3 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = (x.1 - 1, x.2 - 2) := by ext; all_goals simp; all_goals ring
  show (x - ((1 : ℤ), (3 : ℤ)) + ((0 : ℤ), (1 : ℤ)) ∈ paperNearStairAltA (2 * (n : ℤ) + 3) ∧
    x ∈ R.dom.image (· + ((-1 : ℤ), 2 * (n : ℤ) + 5))) ↔ _
  rw [e]
  rfl

theorem mH1_placed (H Ea : PartialOdometer) (n : ℕ)
    (hA : SurgicalAlt.PaperAltBaseCond (List.replicate n Digit.two) H Ea) (x : Site) :
    x ∈ (mH1 H n).placed ↔ (x.1 - 2, x.2 + 2 * (n : ℤ) + 1) ∈ paperNearStairAltTile (2 * (n : ℤ) + 3) := by
  have hd := (pal_two_head n _ _ hA).1
  rw [placed_iff]
  show x - ((2 : ℤ), -2 * (n : ℤ)) ∈ H.dom ↔ _
  rw [hd]
  have e : x - ((2 : ℤ), -2 * (n : ℤ)) + ((0 : ℤ), (1 : ℤ)) = (x.1 - 2, x.2 + 2 * (n : ℤ) + 1) := by
    ext <;> simp
  rw [e]

/-! ### The pairs -/

/-- `S0-E`: the shared site is `(2n+3, 6n+9)`. -/
theorem pair_SE (n x1 x2 : ℤ) (hn : 0 ≤ n) (hS : (x1 + 1, x2 - 2 * n - 4) ∈ nstairF (2 * n + 3))
    (hE : (x1 = 2 * n + 3 ∧ x2 = 6 * n + 9) ∨ (x1 = 2 * n + 3 ∧ x2 = 6 * n + 10) ∨ (x1 = 2 * n + 4 ∧ x2 = 6 * n + 9) ∨
      (x1 = 2 * n + 4 ∧ x2 = 6 * n + 10) ∨ (x1 = 2 * n + 2 ∧ x2 = 6 * n + 10) ∨ (x1 = 2 * n + 4 ∧ x2 = 6 * n + 8)) :
    paperNearStairValue (2 * n + 3) (x1 + 1, x2 - 2 * n - 4) + ((n + 2) * x1 - (n + 3) * x2) =
      zOneD (x1 - 2 * n - 3, x2 - 6 * n - 9) + ((2 * n + 2) * x1 - (2 * n + 4) * x2) + (3 * n ^ 2 + 9 * n + 7) := by
  rw [mem_nstairF_explicit n _ _ hn] at hS
  obtain ⟨rfl, rfl⟩ : x1 = 2 * n + 3 ∧ x2 = 6 * n + 9 := by
    rcases hS with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hE with ⟨h7, h8⟩ | ⟨h7, h8⟩ | ⟨h7, h8⟩ | ⟨h7, h8⟩ | ⟨h7, h8⟩ | ⟨h7, h8⟩ <;> omega
  rw [nsv_eq]
  have q : (6 * n + 9 - 2 * n - 4 - (2 * n + 3 + 1)) ^ 2 / 4 = n ^ 2 + n := by
    have e : (6 * n + 9 - 2 * n - 4 - (2 * n + 3 + 1)) ^ 2 = 4 * (n ^ 2 + n) + 1 := by ring
    rw [e]; omega
  rw [q]
  simp only [zOneD, Prod.mk.injEq, min_def]
  split_ifs <;> first | (exfalso; omega) | linarith

set_option maxHeartbeats 400000 in
/-- The case check behind `S0-H0`, with the quadratic parts as variables. -/
theorem core_SH0 (n x1 x2 : ℤ) (hn : 0 ≤ n) (hS : (x1 + 1, x2 - 2 * n - 4) ∈ nstairF (2 * n + 3))
    (hH : (x1 - 1, x2 - 2) ∈ paperNearStairAltTile (2 * n + 3))
    (hnA : ¬ (x1 - 1, x2 - 2) ∈ paperNearStairAltA (2 * n + 3)) :
    paperNearStairValue (2 * n + 3) (x1 + 1, x2 - 2 * n - 4) + (x2 - 2 * n - 4 - (x1 + 1)) ^ 2 / 4 + 1 =
      paperNearStairAltValue (2 * n + 3) (x1 - 1, x2 - 2) + (x2 - 2 - (x1 - 1)) ^ 2 / 4 + x1 := by
  rw [mem_nstairF_explicit n _ _ hn] at hS
  rw [mem_altTile_explicit] at hH
  simp only [paperNearStairAltA, Set.mem_union, Set.mem_setOf_eq, not_or] at hnA
  rw [nsv_eq, nsav_eq]
  generalize (x2 - 2 * n - 4 - (x1 + 1)) ^ 2 / 4 = Q1
  generalize (x2 - 2 - (x1 - 1)) ^ 2 / 4 = Q2
  rcases hS with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hH with ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ |
      ⟨h7, h8, h9, h10, h11, h12⟩ <;>
    simp only [min_def, max_def] <;> split_ifs <;> first | (exfalso; omega) | omega

/-- `S0-H0`: the stem and the first head agree with the constant `-(n^2+5n+7)` outside the exceptional set. -/
theorem pair_SH0 (n x1 x2 : ℤ) (hn : 0 ≤ n) (hS : (x1 + 1, x2 - 2 * n - 4) ∈ nstairF (2 * n + 3))
    (hH : (x1 - 1, x2 - 2) ∈ paperNearStairAltTile (2 * n + 3))
    (hnA : ¬ (x1 - 1, x2 - 2) ∈ paperNearStairAltA (2 * n + 3)) :
    paperNearStairValue (2 * n + 3) (x1 + 1, x2 - 2 * n - 4) + ((n + 2) * x1 - (n + 3) * x2) =
      paperNearStairAltValue (2 * n + 3) (x1 - 1, x2 - 2) + (x1 - x2) + -(n ^ 2 + 5 * n + 7) := by
  have hc := core_SH0 n x1 x2 hn hS hH hnA
  have q := quad_H0H1 n (x2 - x1)
  rw [show x2 - x1 - 2 * n - 5 = x2 - 2 * n - 4 - (x1 + 1) by ring, show x2 - x1 - 1 = x2 - 2 - (x1 - 1) by ring] at q
  linear_combination hc - q

/-- `E-H0`: the shared site is `(2n+4, 6n+8)`. -/
theorem pair_EH0 (n x1 x2 : ℤ) (hn : 0 ≤ n)
    (hE : (x1 = 2 * n + 3 ∧ x2 = 6 * n + 9) ∨ (x1 = 2 * n + 3 ∧ x2 = 6 * n + 10) ∨ (x1 = 2 * n + 4 ∧ x2 = 6 * n + 9) ∨
      (x1 = 2 * n + 4 ∧ x2 = 6 * n + 10) ∨ (x1 = 2 * n + 2 ∧ x2 = 6 * n + 10) ∨ (x1 = 2 * n + 4 ∧ x2 = 6 * n + 8))
    (hH : (x1 - 1, x2 - 2) ∈ paperNearStairAltTile (2 * n + 3)) :
    zOneD (x1 - 2 * n - 3, x2 - 6 * n - 9) + ((2 * n + 2) * x1 - (2 * n + 4) * x2) =
      paperNearStairAltValue (2 * n + 3) (x1 - 1, x2 - 2) + (x1 - x2) + -(4 * n ^ 2 + 14 * n + 14) := by
  rw [mem_altTile_explicit] at hH
  obtain ⟨rfl, rfl⟩ : x1 = 2 * n + 4 ∧ x2 = 6 * n + 8 := by
    rcases hE with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hH with ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ |
        ⟨h7, h8, h9, h10, h11, h12⟩ <;> omega
  rw [nsav_eq]
  have q : (6 * n + 8 - 2 - (2 * n + 4 - 1)) ^ 2 / 4 = 4 * n ^ 2 + 6 * n + 2 := by
    have e : (6 * n + 8 - 2 - (2 * n + 4 - 1)) ^ 2 = 4 * (4 * n ^ 2 + 6 * n + 2) + 1 := by ring
    rw [e]; omega
  rw [q]
  simp only [zOneD, Prod.mk.injEq, min_def, max_def]
  split_ifs <;> first | (exfalso; omega) | linarith

/-- The stem meets the second head only in `(1, 2n+5)`. -/
theorem site_SH1 (n x1 x2 : ℤ) (hn : 0 ≤ n) (hS : (x1 + 1, x2 - 2 * n - 4) ∈ nstairF (2 * n + 3))
    (hH : (x1 - 2, x2 + 2 * n + 1) ∈ paperNearStairAltTile (2 * n + 3)) : x1 = 1 ∧ x2 = 2 * n + 5 := by
  rw [mem_nstairF_explicit n _ _ hn] at hS
  rw [mem_altTile_explicit] at hH
  rcases hS with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hH with ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ |
      ⟨h7, h8, h9, h10, h11, h12⟩ <;> omega

/-- The enlarged tile misses the second head. -/
theorem not_EH1 (n x1 x2 : ℤ) (hn : 0 ≤ n)
    (hE : (x1 = 2 * n + 3 ∧ x2 = 6 * n + 9) ∨ (x1 = 2 * n + 3 ∧ x2 = 6 * n + 10) ∨ (x1 = 2 * n + 4 ∧ x2 = 6 * n + 9) ∨
      (x1 = 2 * n + 4 ∧ x2 = 6 * n + 10) ∨ (x1 = 2 * n + 2 ∧ x2 = 6 * n + 10) ∨ (x1 = 2 * n + 4 ∧ x2 = 6 * n + 8))
    (hH : (x1 - 2, x2 + 2 * n + 1) ∈ paperNearStairAltTile (2 * n + 3)) : False := by
  rw [mem_altTile_explicit] at hH
  rcases hE with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hH with ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ | ⟨h7, h8, h9⟩ |
      ⟨h7, h8, h9, h10, h11, h12⟩ <;> omega

/-- `(1, 2n+5)` is a point of the first head outside `A`. -/
theorem site_H0 (n : ℤ) (hn : 0 ≤ n) :
    ((1 : ℤ) - 1, 2 * n + 5 - 2) ∈ paperNearStairAltTile (2 * n + 3) ∧
      ¬ ((1 : ℤ) - 1, 2 * n + 5 - 2) ∈ paperNearStairAltA (2 * n + 3) := by
  rw [mem_altTile_explicit]
  simp only [paperNearStairAltA, Set.mem_union, Set.mem_setOf_eq, not_or]
  omega

/-! ### The agreement at `k = 0` -/

theorem get3 (A B C : Piece) (i : ℕ) (p : Piece) (h : [A, B, C][i]? = some p) :
    (i = 0 ∧ A = p) ∨ (i = 1 ∧ B = p) ∨ (i = 2 ∧ C = p) := by
  rcases i with _ | _ | _ | i
  · exact Or.inl ⟨rfl, Option.some.inj h⟩
  · exact Or.inr (Or.inl ⟨rfl, Option.some.inj h⟩)
  · exact Or.inr (Or.inr ⟨rfl, Option.some.inj h⟩)
  · simp at h

theorem get4 (A B C D : Piece) (i : ℕ) (p : Piece) (h : [A, B, C, D][i]? = some p) :
    (i = 0 ∧ A = p) ∨ (i = 1 ∧ B = p) ∨ (i = 2 ∧ C = p) ∨ (i = 3 ∧ D = p) := by
  rcases i with _ | _ | _ | _ | i
  · exact Or.inl ⟨rfl, Option.some.inj h⟩
  · exact Or.inr (Or.inl ⟨rfl, Option.some.inj h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, Option.some.inj h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, Option.some.inj h⟩))
  · simp at h

/-- Three pieces agree from their three pairs. -/
theorem agree3 (A B C : Piece) (k0 k1 k2 : ℤ)
    (h01 : ∀ x ∈ A.placed, x ∈ B.placed → x ∉ A.exc → x ∉ B.exc → pieceVal A x + k0 = pieceVal B x + k1)
    (h02 : ∀ x ∈ A.placed, x ∈ C.placed → x ∉ A.exc → x ∉ C.exc → pieceVal A x + k0 = pieceVal C x + k2)
    (h12 : ∀ x ∈ B.placed, x ∈ C.placed → x ∉ B.exc → x ∉ C.exc → pieceVal B x + k1 = pieceVal C x + k2) :
    PiecesAgree [A, B, C] (fun i => [k0, k1, k2].getD i 0) := by
  intro i j p q hp hq x hxp hxq hpe hqe
  rcases get3 A B C i p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases get3 A B C j q hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact h01 x hxp hxq hpe hqe
  · exact h02 x hxp hxq hpe hqe
  · exact (h01 x hxq hxp hqe hpe).symm
  · rfl
  · exact h12 x hxp hxq hpe hqe
  · exact (h02 x hxq hxp hqe hpe).symm
  · exact (h12 x hxq hxp hqe hpe).symm
  · rfl

/-- Four pieces agree from their six pairs. -/
theorem agree4 (A B C D : Piece) (k0 k1 k2 k3 : ℤ)
    (h01 : ∀ x ∈ A.placed, x ∈ B.placed → x ∉ A.exc → x ∉ B.exc → pieceVal A x + k0 = pieceVal B x + k1)
    (h02 : ∀ x ∈ A.placed, x ∈ C.placed → x ∉ A.exc → x ∉ C.exc → pieceVal A x + k0 = pieceVal C x + k2)
    (h03 : ∀ x ∈ A.placed, x ∈ D.placed → x ∉ A.exc → x ∉ D.exc → pieceVal A x + k0 = pieceVal D x + k3)
    (h12 : ∀ x ∈ B.placed, x ∈ C.placed → x ∉ B.exc → x ∉ C.exc → pieceVal B x + k1 = pieceVal C x + k2)
    (h13 : ∀ x ∈ B.placed, x ∈ D.placed → x ∉ B.exc → x ∉ D.exc → pieceVal B x + k1 = pieceVal D x + k3)
    (h23 : ∀ x ∈ C.placed, x ∈ D.placed → x ∉ C.exc → x ∉ D.exc → pieceVal C x + k2 = pieceVal D x + k3) :
    PiecesAgree [A, B, C, D] (fun i => [k0, k1, k2, k3].getD i 0) := by
  intro i j p q hp hq x hxp hxq hpe hqe
  rcases get4 A B C D i p hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases get4 A B C D j q hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact h01 x hxp hxq hpe hqe
  · exact h02 x hxp hxq hpe hqe
  · exact h03 x hxp hxq hpe hqe
  · exact (h01 x hxq hxp hqe hpe).symm
  · rfl
  · exact h12 x hxp hxq hpe hqe
  · exact h13 x hxp hxq hpe hqe
  · exact (h02 x hxq hxp hqe hpe).symm
  · exact (h12 x hxq hxp hqe hpe).symm
  · rfl
  · exact h23 x hxp hxq hpe hqe
  · exact (h03 x hxq hxp hqe hpe).symm
  · exact (h13 x hxq hxp hqe hpe).symm
  · exact (h23 x hxq hxp hqe hpe).symm
  · rfl

/-- The three pairs of the short correction. -/
theorem pairs_short (R E H Ea : PartialOdometer) (n : ℕ) (hO : PaperBaseCond (List.replicate n Digit.two) R E)
    (hA : SurgicalAlt.PaperAltBaseCond (List.replicate n Digit.two) H Ea) :
    (∀ x ∈ (mS R n).placed, x ∈ (mE n).placed → x ∉ (mS R n).exc → x ∉ (mE n).exc →
        pieceVal (mS R n) x + 0 = pieceVal (mE n) x + (3 * (n : ℤ) ^ 2 + 9 * n + 7)) ∧
      (∀ x ∈ (mS R n).placed, x ∈ (mH0 R H n).placed → x ∉ (mS R n).exc → x ∉ (mH0 R H n).exc →
        pieceVal (mS R n) x + 0 = pieceVal (mH0 R H n) x + -((n : ℤ) ^ 2 + 5 * n + 7)) ∧
      (∀ x ∈ (mE n).placed, x ∈ (mH0 R H n).placed → x ∉ (mE n).exc → x ∉ (mH0 R H n).exc →
        pieceVal (mE n) x + (3 * (n : ℤ) ^ 2 + 9 * n + 7) = pieceVal (mH0 R H n) x + -((n : ℤ) ^ 2 + 5 * n + 7)) := by
  have hn : (0 : ℤ) ≤ n := by positivity
  refine ⟨fun x h1 h2 _ _ => ?_, fun x h1 h2 _ h4 => ?_, fun x h1 h2 _ _ => ?_⟩
  · rw [mS_val R E n hO x h1, mE_val n x]
    have := pair_SE n x.1 x.2 hn ((mS_placed R E n hO x).1 h1) (mE_sites n x h2)
    linarith
  · have hnA : ¬ (x.1 - 1, x.2 - 2) ∈ paperNearStairAltA (2 * (n : ℤ) + 3) := fun hA' =>
      h4 ((mH0_exc R H n x).2 ⟨hA', h1⟩)
    rw [mS_val R E n hO x h1, mH0_val R H Ea n hA x h2]
    have := pair_SH0 n x.1 x.2 hn ((mS_placed R E n hO x).1 h1) ((mH0_placed R H Ea n hA x).1 h2) hnA
    linarith
  · rw [mE_val n x, mH0_val R H Ea n hA x h2]
    have := pair_EH0 n x.1 x.2 hn (mE_sites n x h1) ((mH0_placed R H Ea n hA x).1 h2)
    linarith

/-- **The short minus pieces at `2^(n+1)` agree.** -/
theorem k0_short_agree (R E H Ea : PartialOdometer) (n : ℕ) (hO : PaperBaseCond (List.replicate n Digit.two) R E)
    (hA : SurgicalAlt.PaperAltBaseCond (List.replicate n Digit.two) H Ea) :
    PiecesAgree [mS R n, mE n, mH0 R H n]
      (fun i => [0, 3 * (n : ℤ) ^ 2 + 9 * n + 7, -((n : ℤ) ^ 2 + 5 * n + 7)].getD i 0) := by
  obtain ⟨h01, h02, h12⟩ := pairs_short R E H Ea n hO hA
  exact agree3 _ _ _ _ _ _ h01 h02 h12

/-- **The elongated minus pieces at `2^(n+1)` agree**, the second head being a lattice translate of the first. -/
theorem k0_elong_agree (R E H Ea : PartialOdometer) (n : ℕ) (hO : PaperBaseCond (List.replicate n Digit.two) R E)
    (hA : SurgicalAlt.PaperAltBaseCond (List.replicate n Digit.two) H Ea) (c : ℤ)
    (hc : ∀ y ∈ (mH1 H n).placed, y ∈ (mH0 R H n).placed → pieceVal (mH1 H n) y = pieceVal (mH0 R H n) y + c) :
    ∃ κ : ℕ → ℤ, PiecesAgree [mS R n, mE n, mH0 R H n, mH1 H n] κ := by
  have hn : (0 : ℤ) ≤ n := by positivity
  obtain ⟨h01, h02, h12⟩ := pairs_short R E H Ea n hO hA
  refine ⟨_, agree4 _ _ _ _ 0 _ _ (-((n : ℤ) ^ 2 + 5 * n + 7) - c) h01 h02 (fun x h1 h2 h3 _ => ?_) h12
    (fun x h1 h2 _ _ => ?_) (fun x h1 h2 _ _ => ?_)⟩
  · -- the stem and the second head meet in a point of the first head outside its exceptional set
    obtain ⟨e1, e2⟩ := site_SH1 n x.1 x.2 hn ((mS_placed R E n hO x).1 h1) ((mH1_placed H Ea n hA x).1 h2)
    obtain ⟨s1, s2⟩ := site_H0 n hn
    have hx : x = (1, 2 * (n : ℤ) + 5) := Prod.ext e1 e2
    have m0 : x ∈ (mH0 R H n).placed := by
      rw [mH0_placed R H Ea n hA, hx]; exact s1
    have m0e : x ∉ (mH0 R H n).exc := fun h => s2 (by rw [hx] at h; exact ((mH0_exc R H n _).1 h).1)
    have a := h02 x h1 m0 h3 m0e
    have b := hc x h2 m0
    linarith
  · exact (not_EH1 n x.1 x.2 hn (mE_sites n x h1) ((mH1_placed H Ea n hA x).1 h2)).elim
  · have b := hc x h2 h1
    linarith

/-! ### Over the family -/

theorem wk0 (P : Word) : wk P 0 = P := List.append_nil P

/-- **The minus even L-corrections at `2^(n+1)` agree** (`k = 0`), over the family below `2^(n+1)`. -/
theorem evenPs_two_minus (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (elong : Bool) (f : Word → JSlice) (n : ℕ)
    (hG : GoodBelow D f (List.replicate (n + 1) Digit.two).length) :
    ∃ κ : ℕ → ℤ, PiecesAgree (LStepAssembly.evenPs D f (List.replicate (n + 1) Digit.two) false elong) κ := by
  have hu : (List.replicate n Digit.two).length < (List.replicate (n + 1) Digit.two).length := by simp
  have hb : IsBase (List.replicate n Digit.two) := Or.inr (Or.inr fun d hd => List.eq_of_mem_replicate hd)
  have hO := SwapBaseTiles.base_tiles_paper D hS f _ hG _ hu hb
  have hA' := ConnectedL.base_alt_cond D hA f _ (hG _ hu).1 hb
  have e := evenPs_double D f n 0 false elong
  rw [wk0] at e
  rw [e]
  cases elong
  · rw [shape_k0_short, eS, eE, eH0]
    exact ⟨_, k0_short_agree _ _ _ _ n hO hA'⟩
  · -- the second head is a lattice translate of the first
    have hp : (parentsAt (List.replicate (n + 1) Digit.two)).odd = StandardClause.fracOdd (List.replicate n Digit.two) :=
      (WeakStepAssembly.regsAt_parents _).1 _ (regs1 n)
    have hal : LatticeSelfCompatible (f (List.replicate n Digit.two)).aOdd (vP2 (List.replicate (n + 1) Digit.two))
        (aP2 (List.replicate (n + 1) Digit.two)) := by
      simp only [vP2, aP2, hp]; exact (hG _ hu).2.2.2.2.2.1.2
    obtain ⟨c, hc⟩ := head_pair (f (List.replicate n Digit.two)).tOdd (f (List.replicate n Digit.two)).aOdd
      (List.replicate (n + 1) Digit.two) 0 (evenLInitOff (List.replicate (n + 1) Digit.two) false)
      (evenLInitAff (List.replicate (n + 1) Digit.two) false) false (head_compat _ _ false hal) 0
    have hc' : ∀ y ∈ (mH1 (f (List.replicate n Digit.two)).aOdd n).placed,
        y ∈ (mH0 (f (List.replicate n Digit.two)).tOdd (f (List.replicate n Digit.two)).aOdd n).placed →
        pieceVal (mH1 (f (List.replicate n Digit.two)).aOdd n) y =
          pieceVal (mH0 (f (List.replicate n Digit.two)).tOdd (f (List.replicate n Digit.two)).aOdd n) y + c := by
      rw [← eH0 (f (List.replicate n Digit.two)).tOdd (f (List.replicate n Digit.two)).aOdd n,
        ← eH1 (f (List.replicate n Digit.two)).tOdd (f (List.replicate n Digit.two)).aOdd n]
      exact hc
    rw [shape_k0_elong, eS, eE, eH0, eH1]
    exact k0_elong_agree _ _ _ _ n hO hA' c hc'

/-- **The minus even L-corrections at `2^(t+1) 3^k` agree for every `k`**, given the separations of the new pieces. -/
theorem minus_prefix_agree (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (hsep : BaseStepSepInput D) (elong : Bool) (f : Word → JSlice)
    (t k : ℕ) (hg : GoodBelow D f (wk (List.replicate (t + 1) Digit.two) k).length) :
    ∃ κ : ℕ → ℤ, PiecesAgree (LStepAssembly.evenPs D f (wk (List.replicate (t + 1) Digit.two) k) false elong) κ :=
  prefix_agree D hS hA hsep false elong (fun f t hG => evenPs_two_minus D hS hA elong f t hG) f t k hg

end FLatticePaper.Tiles.LStepBaseMinus
