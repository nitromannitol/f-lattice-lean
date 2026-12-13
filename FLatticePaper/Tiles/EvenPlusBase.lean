import FLatticePaper.Tiles.EvenPlusPairs
import FLatticePaper.Tiles.JointFamily
import FLatticePaper.Tiles.SwapVacuousV27
import FLatticePaper.Tiles.JointGlue

/-! # The even plus base pieces at `w = 2^(n+1)`: the piece list -/

namespace FLatticePaper.Tiles.EvenPlusBase

open FLatticePaper.Farey
open FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.Standard
open FLatticePaper.Construction
open FLatticePaper.Tiles.JointGlue

theorem evenPieces_base_plus_elong (S : FLatticePaper.Tiles.SurgicalWeak.WeakData)
    (pOdd pEven aOdd aEven : Word → PartialOdometer) (n : ℕ) :
    evenLPieces S pOdd pEven aOdd aEven (List.replicate (n + 1) Digit.two) true true =
      [stdPiece (pOdd (List.replicate n Digit.two)) (1, 1) (0, 0),
       stdPiece S.oneO (0, 0) (0, 0),
       stdPiece enlOdo (1, 1) (0, 0),
       { odo := aOdd (List.replicate n Digit.two), off := (0, 2), aff := (1, -1),
         exc := {x | x - (0, 2) + (0, 1) ∈ paperNearStairAltA (2 * (n : ℤ) + 3) ∧
           x ∈ (pOdd (List.replicate n Digit.two)).dom.image (· + (1, 1))} },
       { odo := aOdd (List.replicate n Digit.two), off := (-1, 2 * (n : ℤ) + 5),
         aff := ((n : ℤ) + 2, -((n : ℤ) + 3)) }] := by
  have hstrip : stripTrailing Digit.three (List.replicate (n + 1) Digit.two) = List.replicate (n + 1) Digit.two := by
    simp [stripTrailing, trailingCount]
  have hk : trailingCount Digit.three (List.replicate (n + 1) Digit.two) = 0 := by
    simp [trailingCount]
  have hW : W1Odd (List.replicate (n + 1) Digit.two) = false := by
    simp [W1Odd, phase, List.count_replicate]
  have hr1 : (SurgicalWeak.regsAt (List.replicate (n + 1) Digit.two)).1 = some (List.replicate n Digit.two) := by
    have := FLatticePaper.Tiles.SwapVacuousV27.regsAt_rep_two_fst [] n
    simpa using this
  have hr2 : (SurgicalWeak.regsAt (List.replicate (n + 1) Digit.two)).2 = none := by
    have h := FLatticePaper.Tiles.SwapVacuousV27.regsAt_rep_two_snd [] (n + 1)
    rw [List.nil_append] at h
    rw [h]
    rfl
  have hlast : decide ((List.replicate (n + 1) Digit.two).getLast? = some Digit.two) = true := by
    rw [List.replicate_succ']
    simp
  unfold evenLPieces
  simp only [hstrip, hk, hW, hr1, hr2, hlast]
  simp [evenKCoeff, altOff, altAff, evenLInitOff, evenLInitAff, q0Off, q0Aff,
    FLatticePaper.Tiles.SurgicalDict.offsetQ0, pairAffine, offsetA,
    vP1, vP2, vQ1, vQ2, FLatticePaper.Tiles.BaseTileProps.parents_two,
    FLatticePaper.Tiles.SurgicalAlt.coeffOff, FLatticePaper.Tiles.SurgicalAlt.coeffAffine, texV1Odd, texV2,
    texV1Even, hW, List.range_succ]
  simp only [FLatticePaper.Tiles.SurgicalWeak.regOdo]
  have e : 2 * ((n : ℤ) + 1) + 1 = 2 * (n : ℤ) + 3 := by ring
  simp only [e]
  constructorm* _ ∧ _ <;> first | trivial | rfl | ring

/-- A point of a piece's placed set is one whose shifted point lies in the domain. -/
theorem placed_iff (p : Piece) (x : Site) : x ∈ p.placed ↔ x - p.off ∈ p.odo.dom := by
  unfold Piece.placed
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨x - p.off, h, by simp⟩

/-- The stem odometer of `2^n` (`n ≥ 0`): its domain and values, from the base condition. -/
theorem pbc_two_stem (n : ℕ) (O E : PartialOdometer)
    (h : SurgicalWeak.PaperBaseCond (List.replicate n Digit.two) O E) :
    O.dom = nstairN (2 * (n : ℤ) + 3) ∧
      ∀ x ∈ O.dom, O.val x = paperNearStairValue (2 * (n : ℤ) + 3) (x + (0, 1)) := by
  unfold SurgicalWeak.PaperBaseCond at h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨hOd, hOv, -, -⟩ := h.1 (by simp)
    have e : (2 * ((0 : ℕ) : ℤ) + 3) = 3 := by norm_num
    rw [e]
    exact ⟨hOd, hOv⟩
  · obtain ⟨hOd, hOv, -, -⟩ := h.2.2 n hn rfl
    exact ⟨hOd, hOv⟩

/-- The alternate head odometer of `2^n`: its domain and values, from the alternate base condition. -/
theorem pal_two_head (n : ℕ) (H E : PartialOdometer)
    (h : FLatticePaper.Tiles.SurgicalAlt.PaperAltBaseCond (List.replicate n Digit.two) H E) :
    (∀ x : GInt, x ∈ H.dom ↔ x + ((0 : ℤ), (1 : ℤ)) ∈ paperNearStairAltTile (2 * (n : ℤ) + 3)) ∧
      ∀ x ∈ H.dom, H.val x = paperNearStairAltValue (2 * (n : ℤ) + 3) (x + ((0 : ℤ), (1 : ℤ))) := by
  unfold FLatticePaper.Tiles.SurgicalAlt.PaperAltBaseCond at h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨hd, hv, -, -⟩ := h.1 (by simp)
    have e : (2 * ((0 : ℕ) : ℤ) + 3) = 3 := by norm_num
    rw [e]
    exact ⟨hd, hv⟩
  · obtain ⟨hd, hv, -, -⟩ := h.2.2 n hn rfl
    exact ⟨hd, hv⟩


/-- The stair tile membership of `nstairN`. -/
theorem mem_nstairN_iff (d : ℤ) (y : GInt) : y ∈ nstairN d ↔ y + ((0 : ℤ), (1 : ℤ)) ∈ nstairF d := by
  unfold nstairN shift
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have e : a + ((0 : ℤ), (-1 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = a := by ext <;> simp
    rw [e]
    exact ha
  · intro h
    exact ⟨y + ((0 : ℤ), (1 : ℤ)), h, by ext <;> simp⟩

/-- The enlarged odometer's value is `zOneD`. -/
theorem zTileOdo_oneD (y : GInt) :
    zTileOdo ZTile.oneD y = FLatticePaper.Tiles.EvenPlusPairs.zOneD y := by
  unfold zTileOdo FLatticePaper.Tiles.EvenPlusPairs.zOneD oneOdometer
  by_cases h1 : y = ((-1 : ℤ), (1 : ℤ))
  · subst h1; simp
  · by_cases h2 : y = ((0 : ℤ), (1 : ℤ))
    · subst h2; simp
    · simp [h1, h2]

/-- The stem piece `(1,1), (0,0)` over the base odometer of `2^n`: its placed set. -/
theorem P0_placed (pOdd pEven : Word → PartialOdometer) (n : ℕ)
    (hO : SurgicalWeak.PaperBaseCond (List.replicate n Digit.two) (pOdd (List.replicate n Digit.two))
      (pEven (List.replicate n Digit.two))) (x : GInt) :
    x ∈ (stdPiece (pOdd (List.replicate n Digit.two)) (1, 1) (0, 0)).placed ↔
      (x.1 - 1, x.2) ∈ nstairF (2 * (n : ℤ) + 3) := by
  obtain ⟨hOd, -⟩ := pbc_two_stem n _ _ hO
  rw [placed_iff]
  show x - ((1 : ℤ), (1 : ℤ)) ∈ (pOdd (List.replicate n Digit.two)).dom ↔ _
  rw [hOd, mem_nstairN_iff]
  have e : x - ((1 : ℤ), (1 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = (x.1 - 1, x.2) := by ext <;> simp
  rw [e]

/-- The stem piece: its value on the placed set is the stair value. -/
theorem P0_val (pOdd pEven : Word → PartialOdometer) (n : ℕ)
    (hO : SurgicalWeak.PaperBaseCond (List.replicate n Digit.two) (pOdd (List.replicate n Digit.two))
      (pEven (List.replicate n Digit.two))) (x : GInt)
    (hx : x ∈ (stdPiece (pOdd (List.replicate n Digit.two)) (1, 1) (0, 0)).placed) :
    pieceVal (stdPiece (pOdd (List.replicate n Digit.two)) (1, 1) (0, 0)) x =
      paperNearStairValue (2 * (n : ℤ) + 3) (x.1 - 1, x.2) := by
  obtain ⟨hOd, hOv⟩ := pbc_two_stem n _ _ hO
  rw [placed_iff] at hx
  have hm : x - ((1 : ℤ), (1 : ℤ)) ∈ (pOdd (List.replicate n Digit.two)).dom := hx
  have hv := hOv _ hm
  show (pOdd (List.replicate n Digit.two)).val (x - ((1 : ℤ), (1 : ℤ))) + dotS (0, 0) x = _
  rw [hv]
  have e : x - ((1 : ℤ), (1 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = (x.1 - 1, x.2) := by ext <;> simp
  rw [e]
  simp [dotS]

/-- The bridge piece `(0,0), (0,0)` over the one odometer: its placed set is the one tile. -/
theorem P1_placed (x : GInt) :
    x ∈ (stdPiece FLatticePaper.Tiles.WeakStepPaper.paperS.oneO (0, 0) (0, 0)).placed ↔
      (x = (0, 0) ∨ x = (0, 1) ∨ x = (1, 0) ∨ x = (1, 1)) := by
  rw [placed_iff]
  have e : x - ((0 : ℤ), (0 : ℤ)) = x := by ext <;> simp
  show x - ((0 : ℤ), (0 : ℤ)) ∈ (FLatticePaper.Tiles.Standard.oneTile : Finset GInt) ↔ _
  rw [e]
  simp [FLatticePaper.Tiles.Standard.oneTile]

/-- The bridge piece: its value is the one odometer. -/
theorem P1_val (x : GInt) :
    pieceVal (stdPiece FLatticePaper.Tiles.WeakStepPaper.paperS.oneO (0, 0) (0, 0)) x = oneOdometer x := by
  have e : x - ((0 : ℤ), (0 : ℤ)) = x := by ext <;> simp
  show oneOdometer (x - ((0 : ℤ), (0 : ℤ))) + dotS (0, 0) x = _
  rw [e]
  simp [dotS]

/-- The enlarged piece `(1,1), (0,0)`: its placed set is the enlarged tile shifted by `(1,1)`. -/
theorem P2_placed (x : GInt) :
    x ∈ (stdPiece enlOdo (1, 1) (0, 0)).placed ↔ x - ((1 : ℤ), (1 : ℤ)) ∈ tileShape ZTile.oneD := by
  rw [placed_iff]
  exact List.mem_toFinset

/-- The enlarged piece: its value is `zOneD` at the shifted point. -/
theorem P2_val (x : GInt) :
    pieceVal (stdPiece enlOdo (1, 1) (0, 0)) x = FLatticePaper.Tiles.EvenPlusPairs.zOneD (x.1 - 1, x.2 - 1) := by
  have e : x - ((1 : ℤ), (1 : ℤ)) = (x.1 - 1, x.2 - 1) := by ext <;> simp
  show zTileOdo ZTile.oneD (x - ((1 : ℤ), (1 : ℤ))) + dotS (0, 0) x = _
  rw [e, zTileOdo_oneD]
  simp [dotS]

/-- Membership in a shifted finset. -/
theorem mem_image_shift_iff (T : Finset GInt) (v x : GInt) : x ∈ T.image (· + v) ↔ x - v ∈ T := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨x - v, h, by simp⟩

/-- The pieces of the even plus base at `2^(n+1)`, as in `evenPieces_base_plus_elong`. -/
def PP0 (pOdd : Word → PartialOdometer) (n : ℕ) : Piece :=
  stdPiece (pOdd (List.replicate n Digit.two)) (1, 1) (0, 0)

def PP1 (S : FLatticePaper.Tiles.SurgicalWeak.WeakData) : Piece := stdPiece S.oneO (0, 0) (0, 0)

def PP2 : Piece := stdPiece enlOdo (1, 1) (0, 0)

def PP3 (pOdd aOdd : Word → PartialOdometer) (n : ℕ) : Piece :=
  { odo := aOdd (List.replicate n Digit.two), off := (0, 2), aff := (1, -1),
    exc := {x | x - (0, 2) + (0, 1) ∈ paperNearStairAltA (2 * (n : ℤ) + 3) ∧
      x ∈ (pOdd (List.replicate n Digit.two)).dom.image (· + (1, 1))} }

def PP4 (aOdd : Word → PartialOdometer) (n : ℕ) : Piece :=
  { odo := aOdd (List.replicate n Digit.two), off := (-1, 2 * (n : ℤ) + 5),
    aff := ((n : ℤ) + 2, -((n : ℤ) + 3)) }

/-- The constants of the even plus base: `0` except on the heads `H1`. -/
def kappaPlus (n : ℕ) (i : ℕ) : ℤ := if i = 4 then ((n : ℤ) + 2) * ((n : ℤ) + 3) else 0

theorem PP3_placed (pOdd aOdd aEven : Word → PartialOdometer) (n : ℕ)
    (hA : FLatticePaper.Tiles.SurgicalAlt.PaperAltBaseCond (List.replicate n Digit.two) (aOdd (List.replicate n Digit.two))
      (aEven (List.replicate n Digit.two))) (x : GInt) :
    x ∈ (PP3 pOdd aOdd n).placed ↔ (x.1, x.2 - 1) ∈ paperNearStairAltTile (2 * (n : ℤ) + 3) := by
  have hd := (pal_two_head n _ _ hA).1
  rw [placed_iff]
  show x - ((0 : ℤ), (2 : ℤ)) ∈ (aOdd (List.replicate n Digit.two)).dom ↔ _
  rw [hd]
  have e : x - ((0 : ℤ), (2 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = (x.1, x.2 - 1) := by ext <;> first | (simp; done) | (simp; ring)
  rw [e]

theorem PP3_val (pOdd aOdd aEven : Word → PartialOdometer) (n : ℕ)
    (hA : FLatticePaper.Tiles.SurgicalAlt.PaperAltBaseCond (List.replicate n Digit.two) (aOdd (List.replicate n Digit.two))
      (aEven (List.replicate n Digit.two))) (x : GInt)
    (hx : x ∈ (PP3 pOdd aOdd n).placed) :
    pieceVal (PP3 pOdd aOdd n) x = paperNearStairAltValue (2 * (n : ℤ) + 3) (x.1, x.2 - 1) + (x.1 - x.2) := by
  have hv := (pal_two_head n _ _ hA).2
  rw [placed_iff] at hx
  have hm : x - ((0 : ℤ), (2 : ℤ)) ∈ (aOdd (List.replicate n Digit.two)).dom := hx
  have h1 := hv _ hm
  show (aOdd (List.replicate n Digit.two)).val (x - ((0 : ℤ), (2 : ℤ))) + dotS (1, -1) x = _
  rw [h1]
  have e : x - ((0 : ℤ), (2 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = (x.1, x.2 - 1) := by ext <;> first | (simp; done) | (simp; ring)
  rw [e]
  simp only [dotS]
  ring

theorem PP3_exc_iff (pOdd pEven aOdd : Word → PartialOdometer) (n : ℕ)
    (hO : SurgicalWeak.PaperBaseCond (List.replicate n Digit.two) (pOdd (List.replicate n Digit.two))
      (pEven (List.replicate n Digit.two))) (x : GInt) :
    x ∈ (PP3 pOdd aOdd n).exc ↔ (x.1, x.2 - 1) ∈ paperNearStairAltA (2 * (n : ℤ) + 3) ∧
      (x.1 - 1, x.2) ∈ nstairF (2 * (n : ℤ) + 3) := by
  obtain ⟨hOd, -⟩ := pbc_two_stem n _ _ hO
  have e1 : x - ((0 : ℤ), (2 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = (x.1, x.2 - 1) := by ext <;> first | (simp; done) | (simp; ring)
  have e2 : x - ((1 : ℤ), (1 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = (x.1 - 1, x.2) := by ext <;> simp
  show (x - ((0 : ℤ), (2 : ℤ)) + ((0 : ℤ), (1 : ℤ)) ∈ paperNearStairAltA (2 * (n : ℤ) + 3) ∧
      x ∈ (pOdd (List.replicate n Digit.two)).dom.image (· + ((1 : ℤ), (1 : ℤ)))) ↔ _
  rw [e1, mem_image_shift_iff, hOd, mem_nstairN_iff, e2]

theorem PP4_placed (aOdd aEven : Word → PartialOdometer) (n : ℕ)
    (hA : FLatticePaper.Tiles.SurgicalAlt.PaperAltBaseCond (List.replicate n Digit.two) (aOdd (List.replicate n Digit.two))
      (aEven (List.replicate n Digit.two))) (x : GInt) :
    x ∈ (PP4 aOdd n).placed ↔ (x.1 + 1, x.2 - 2 * (n : ℤ) - 4) ∈ paperNearStairAltTile (2 * (n : ℤ) + 3) := by
  have hd := (pal_two_head n _ _ hA).1
  rw [placed_iff]
  show x - ((-1 : ℤ), (2 * (n : ℤ) + 5)) ∈ (aOdd (List.replicate n Digit.two)).dom ↔ _
  rw [hd]
  have e : x - ((-1 : ℤ), (2 * (n : ℤ) + 5)) + ((0 : ℤ), (1 : ℤ)) = (x.1 + 1, x.2 - 2 * (n : ℤ) - 4) := by
    ext <;> first | (simp; done) | (simp; ring)
  rw [e]

theorem PP4_val (aOdd aEven : Word → PartialOdometer) (n : ℕ)
    (hA : FLatticePaper.Tiles.SurgicalAlt.PaperAltBaseCond (List.replicate n Digit.two) (aOdd (List.replicate n Digit.two))
      (aEven (List.replicate n Digit.two))) (x : GInt)
    (hx : x ∈ (PP4 aOdd n).placed) :
    pieceVal (PP4 aOdd n) x = paperNearStairAltValue (2 * (n : ℤ) + 3) (x.1 + 1, x.2 - 2 * (n : ℤ) - 4) +
      (((n : ℤ) + 2) * x.1 - ((n : ℤ) + 3) * x.2) := by
  have hv := (pal_two_head n _ _ hA).2
  rw [placed_iff] at hx
  have hm : x - ((-1 : ℤ), (2 * (n : ℤ) + 5)) ∈ (aOdd (List.replicate n Digit.two)).dom := hx
  have h1 := hv _ hm
  show (aOdd (List.replicate n Digit.two)).val (x - ((-1 : ℤ), (2 * (n : ℤ) + 5))) +
    dotS ((n : ℤ) + 2, -((n : ℤ) + 3)) x = _
  rw [h1]
  have e : x - ((-1 : ℤ), (2 * (n : ℤ) + 5)) + ((0 : ℤ), (1 : ℤ)) = (x.1 + 1, x.2 - 2 * (n : ℤ) - 4) := by
    ext <;> first | (simp; done) | (simp; ring)
  rw [e]
  simp only [dotS]
  ring

/-- The bridge sites, as explicit coordinates. -/
theorem mem_B_of (x : GInt) (h : x ∈ (PP1 FLatticePaper.Tiles.WeakStepPaper.paperS).placed) :
    (x.1 = 0 ∧ x.2 = 0) ∨ (x.1 = 0 ∧ x.2 = 1) ∨ (x.1 = 1 ∧ x.2 = 0) ∨ (x.1 = 1 ∧ x.2 = 1) := by
  rcases (P1_placed x).mp h with rfl | rfl | rfl | rfl <;> simp

/-- The enlarged sites, as explicit coordinates. -/
theorem mem_E_of (x : GInt) (h : x ∈ (PP2).placed) :
    (x.1 = 1 ∧ x.2 = 1) ∨ (x.1 = 1 ∧ x.2 = 2) ∨ (x.1 = 2 ∧ x.2 = 1) ∨ (x.1 = 2 ∧ x.2 = 2) ∨
      (x.1 = 0 ∧ x.2 = 2) ∨ (x.1 = 2 ∧ x.2 = 0) := by
  have h' := (P2_placed x).mp h
  have e : x - ((1 : ℤ), (1 : ℤ)) = (x.1 - 1, x.2 - 1) := by ext <;> simp
  rw [e] at h'
  exact FLatticePaper.Tiles.EvenPlusPairs.enl_sites x.1 x.2 (by simpa [tileShape] using h')

/-- The enlarged sites are not in the alternate head's odd tile. -/
theorem notA_of_E (n : ℕ) (x : GInt) (hE : (x.1 = 1 ∧ x.2 = 1) ∨ (x.1 = 1 ∧ x.2 = 2) ∨ (x.1 = 2 ∧ x.2 = 1) ∨
    (x.1 = 2 ∧ x.2 = 2) ∨ (x.1 = 0 ∧ x.2 = 2) ∨ (x.1 = 2 ∧ x.2 = 0)) :
    ¬ (x.1, x.2 - 1) ∈ paperNearStairAltA (2 * (n : ℤ) + 3) := by
  intro hA
  simp only [paperNearStairAltA, Set.mem_union, Set.mem_setOf_eq] at hA
  have hn : (0 : ℤ) ≤ n := by positivity
  omega

theorem A01 (pOdd pEven _aOdd _aEven : Word → PartialOdometer) (n : ℕ)
    (hO : SurgicalWeak.PaperBaseCond (List.replicate n Digit.two) (pOdd (List.replicate n Digit.two))
      (pEven (List.replicate n Digit.two))) (x : GInt)
    (hxp : x ∈ (PP0 pOdd n).placed) (hxq : x ∈ (PP1 FLatticePaper.Tiles.WeakStepPaper.paperS).placed) :
    pieceVal (PP0 pOdd n) x + kappaPlus n 0 = pieceVal (PP1 FLatticePaper.Tiles.WeakStepPaper.paperS) x + kappaPlus n 1 := by
  have hn : (0 : ℤ) ≤ n := by positivity
  have hS := (P0_placed pOdd pEven n hO x).mp hxp
  have hB := mem_B_of x hxq
  show pieceVal (stdPiece (pOdd (List.replicate n Digit.two)) (1, 1) (0, 0)) x + kappaPlus n 0 =
    pieceVal (stdPiece FLatticePaper.Tiles.WeakStepPaper.paperS.oneO (0, 0) (0, 0)) x + kappaPlus n 1
  rw [P0_val pOdd pEven n hO x hxp, P1_val x]
  simpa [kappaPlus] using FLatticePaper.Tiles.EvenPlusPairs.pair_SB n x.1 x.2 hn hS hB

theorem A02 (pOdd pEven _aOdd _aEven : Word → PartialOdometer) (n : ℕ)
    (hO : SurgicalWeak.PaperBaseCond (List.replicate n Digit.two) (pOdd (List.replicate n Digit.two))
      (pEven (List.replicate n Digit.two))) (x : GInt)
    (hxp : x ∈ (PP0 pOdd n).placed) (hxq : x ∈ (PP2).placed) :
    pieceVal (PP0 pOdd n) x + kappaPlus n 0 = pieceVal (PP2) x + kappaPlus n 2 := by
  have hn : (0 : ℤ) ≤ n := by positivity
  have hS := (P0_placed pOdd pEven n hO x).mp hxp
  have hE := mem_E_of x hxq
  show pieceVal (stdPiece (pOdd (List.replicate n Digit.two)) (1, 1) (0, 0)) x + kappaPlus n 0 =
    pieceVal (stdPiece enlOdo (1, 1) (0, 0)) x + kappaPlus n 2
  rw [P0_val pOdd pEven n hO x hxp, P2_val x]
  simpa [kappaPlus] using FLatticePaper.Tiles.EvenPlusPairs.pair_SE n x.1 x.2 hn hS hE

theorem A03 (pOdd pEven aOdd aEven : Word → PartialOdometer) (n : ℕ)
    (hO : SurgicalWeak.PaperBaseCond (List.replicate n Digit.two) (pOdd (List.replicate n Digit.two))
      (pEven (List.replicate n Digit.two)))
    (hA : FLatticePaper.Tiles.SurgicalAlt.PaperAltBaseCond (List.replicate n Digit.two) (aOdd (List.replicate n Digit.two))
      (aEven (List.replicate n Digit.two))) (x : GInt)
    (hxp : x ∈ (PP0 pOdd n).placed) (hxq : x ∈ (PP3 pOdd aOdd n).placed)
    (hxqe : x ∉ (PP3 pOdd aOdd n).exc) :
    pieceVal (PP0 pOdd n) x + kappaPlus n 0 = pieceVal (PP3 pOdd aOdd n) x + kappaPlus n 3 := by
  have hn : (0 : ℤ) ≤ n := by positivity
  have hS := (P0_placed pOdd pEven n hO x).mp hxp
  have hH := (PP3_placed pOdd aOdd aEven n hA x).mp hxq
  have hnA : ¬ (x.1, x.2 - 1) ∈ paperNearStairAltA (2 * (n : ℤ) + 3) := fun hA' =>
    hxqe ((PP3_exc_iff pOdd pEven aOdd n hO x).mpr ⟨hA', hS⟩)
  rw [show pieceVal (PP0 pOdd n) x = paperNearStairValue (2 * (n : ℤ) + 3) (x.1 - 1, x.2) from
    P0_val pOdd pEven n hO x hxp, PP3_val pOdd aOdd aEven n hA x hxq]
  simpa [kappaPlus] using FLatticePaper.Tiles.EvenPlusPairs.pair_SH0 n x.1 x.2 hn hS hH hnA

theorem A04 (pOdd pEven aOdd aEven : Word → PartialOdometer) (n : ℕ)
    (hO : SurgicalWeak.PaperBaseCond (List.replicate n Digit.two) (pOdd (List.replicate n Digit.two))
      (pEven (List.replicate n Digit.two)))
    (hA : FLatticePaper.Tiles.SurgicalAlt.PaperAltBaseCond (List.replicate n Digit.two) (aOdd (List.replicate n Digit.two))
      (aEven (List.replicate n Digit.two))) (x : GInt)
    (hxp : x ∈ (PP0 pOdd n).placed) (hxq : x ∈ (PP4 aOdd n).placed) :
    pieceVal (PP0 pOdd n) x + kappaPlus n 0 = pieceVal (PP4 aOdd n) x + kappaPlus n 4 := by
  have hn : (0 : ℤ) ≤ n := by positivity
  have hS := (P0_placed pOdd pEven n hO x).mp hxp
  have hH := (PP4_placed aOdd aEven n hA x).mp hxq
  rw [show pieceVal (PP0 pOdd n) x = paperNearStairValue (2 * (n : ℤ) + 3) (x.1 - 1, x.2) from
    P0_val pOdd pEven n hO x hxp, PP4_val aOdd aEven n hA x hxq]
  simpa [kappaPlus] using FLatticePaper.Tiles.EvenPlusPairs.pair_SH1 n x.1 x.2 hn hS hH

theorem A12 (_pOdd _aOdd _aEven : Word → PartialOdometer) (n : ℕ) (x : GInt)
    (hxp : x ∈ (PP1 FLatticePaper.Tiles.WeakStepPaper.paperS).placed) (hxq : x ∈ (PP2).placed) :
    pieceVal (PP1 FLatticePaper.Tiles.WeakStepPaper.paperS) x + kappaPlus n 1 = pieceVal (PP2) x + kappaPlus n 2 := by
  have hB := mem_B_of x hxp
  have hE := mem_E_of x hxq
  show pieceVal (stdPiece FLatticePaper.Tiles.WeakStepPaper.paperS.oneO (0, 0) (0, 0)) x + kappaPlus n 1 =
    pieceVal (stdPiece enlOdo (1, 1) (0, 0)) x + kappaPlus n 2
  rw [P1_val x, P2_val x]
  simpa [kappaPlus] using FLatticePaper.Tiles.EvenPlusPairs.pair_BE x.1 x.2 hB hE

theorem A23 (pOdd aOdd aEven : Word → PartialOdometer) (n : ℕ)
    (hA : FLatticePaper.Tiles.SurgicalAlt.PaperAltBaseCond (List.replicate n Digit.two) (aOdd (List.replicate n Digit.two))
      (aEven (List.replicate n Digit.two))) (x : GInt)
    (hxp : x ∈ (PP2).placed) (hxq : x ∈ (PP3 pOdd aOdd n).placed) :
    pieceVal (PP2) x + kappaPlus n 2 = pieceVal (PP3 pOdd aOdd n) x + kappaPlus n 3 := by
  have hE := mem_E_of x hxp
  have hH := (PP3_placed pOdd aOdd aEven n hA x).mp hxq
  rw [show pieceVal (PP2) x = FLatticePaper.Tiles.EvenPlusPairs.zOneD (x.1 - 1, x.2 - 1) from P2_val x,
    PP3_val pOdd aOdd aEven n hA x hxq]
  simpa [kappaPlus] using FLatticePaper.Tiles.EvenPlusPairs.pair_EH0 n x.1 x.2 hE hH (notA_of_E n x hE)

theorem A34 (pOdd aOdd aEven : Word → PartialOdometer) (n : ℕ)
    (hA : FLatticePaper.Tiles.SurgicalAlt.PaperAltBaseCond (List.replicate n Digit.two) (aOdd (List.replicate n Digit.two))
      (aEven (List.replicate n Digit.two))) (x : GInt)
    (hxp : x ∈ (PP3 pOdd aOdd n).placed) (hxq : x ∈ (PP4 aOdd n).placed) :
    pieceVal (PP3 pOdd aOdd n) x + kappaPlus n 3 = pieceVal (PP4 aOdd n) x + kappaPlus n 4 := by
  have hn : (0 : ℤ) ≤ n := by positivity
  have hH0 := (PP3_placed pOdd aOdd aEven n hA x).mp hxp
  have hH1 := (PP4_placed aOdd aEven n hA x).mp hxq
  rw [PP3_val pOdd aOdd aEven n hA x hxp, PP4_val aOdd aEven n hA x hxq]
  simpa [kappaPlus] using FLatticePaper.Tiles.EvenPlusPairs.pair_H0H1 n x.1 x.2 hn hH0 hH1

/-- The bridge and the head `H0` have disjoint placed sets. -/
theorem D13 (aOdd aEven pOdd : Word → PartialOdometer) (n : ℕ)
    (hA : FLatticePaper.Tiles.SurgicalAlt.PaperAltBaseCond (List.replicate n Digit.two) (aOdd (List.replicate n Digit.two))
      (aEven (List.replicate n Digit.two))) (x : GInt)
    (hxp : x ∈ (PP1 FLatticePaper.Tiles.WeakStepPaper.paperS).placed) (hxq : x ∈ (PP3 pOdd aOdd n).placed) : False := by
  have hn : (0 : ℤ) ≤ n := by positivity
  have hB := mem_B_of x hxp
  have hH := (PP3_placed pOdd aOdd aEven n hA x).mp hxq
  rw [FLatticePaper.Tiles.EvenPlusPairs.mem_altTile_explicit] at hH
  rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- The bridge and the head `H1` have disjoint placed sets. -/
theorem D14 (aOdd aEven : Word → PartialOdometer) (n : ℕ)
    (hA : FLatticePaper.Tiles.SurgicalAlt.PaperAltBaseCond (List.replicate n Digit.two) (aOdd (List.replicate n Digit.two))
      (aEven (List.replicate n Digit.two))) (x : GInt)
    (hxp : x ∈ (PP1 FLatticePaper.Tiles.WeakStepPaper.paperS).placed) (hxq : x ∈ (PP4 aOdd n).placed) : False := by
  have hn : (0 : ℤ) ≤ n := by positivity
  have hB := mem_B_of x hxp
  have hH := (PP4_placed aOdd aEven n hA x).mp hxq
  rw [FLatticePaper.Tiles.EvenPlusPairs.mem_altTile_explicit] at hH
  rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- The enlarged piece and the head `H1` have disjoint placed sets. -/
theorem D24 (aOdd aEven : Word → PartialOdometer) (n : ℕ)
    (hA : FLatticePaper.Tiles.SurgicalAlt.PaperAltBaseCond (List.replicate n Digit.two) (aOdd (List.replicate n Digit.two))
      (aEven (List.replicate n Digit.two))) (x : GInt)
    (hxp : x ∈ (PP2).placed) (hxq : x ∈ (PP4 aOdd n).placed) : False := by
  have hn : (0 : ℤ) ≤ n := by positivity
  have hE := mem_E_of x hxp
  have hH := (PP4_placed aOdd aEven n hA x).mp hxq
  rw [FLatticePaper.Tiles.EvenPlusPairs.mem_altTile_explicit] at hH
  rcases hE with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- **The `PiecesAgree` of the even plus base pieces at `2^(n+1)`, elongated.** -/
theorem plus_base_elong_agree (S : FLatticePaper.Tiles.SurgicalWeak.WeakData) (hS : S = FLatticePaper.Tiles.WeakStepPaper.paperS)
    (pOdd pEven aOdd aEven : Word → PartialOdometer) (n : ℕ)
    (hO : SurgicalWeak.PaperBaseCond (List.replicate n Digit.two) (pOdd (List.replicate n Digit.two))
      (pEven (List.replicate n Digit.two)))
    (hA : FLatticePaper.Tiles.SurgicalAlt.PaperAltBaseCond (List.replicate n Digit.two) (aOdd (List.replicate n Digit.two))
      (aEven (List.replicate n Digit.two))) :
    PiecesAgree (evenLPieces S pOdd pEven aOdd aEven (List.replicate (n + 1) Digit.two) true true) (kappaPlus n) := by
  subst hS
  rw [evenPieces_base_plus_elong]
  unfold PiecesAgree
  intro i j p q hp hq x hxp hxq hxpe hxqe
  rcases i with _ | _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | _ | j <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq,
      reduceCtorEq] at hp hq <;> subst hp hq <;>
    first
      | rfl
      | exact A01 pOdd pEven aOdd aEven n hO x hxp hxq
      | exact (A01 pOdd pEven aOdd aEven n hO x hxq hxp).symm
      | exact A02 pOdd pEven aOdd aEven n hO x hxp hxq
      | exact (A02 pOdd pEven aOdd aEven n hO x hxq hxp).symm
      | exact A03 pOdd pEven aOdd aEven n hO hA x hxp hxq hxqe
      | exact (A03 pOdd pEven aOdd aEven n hO hA x hxq hxp hxpe).symm
      | exact A04 pOdd pEven aOdd aEven n hO hA x hxp hxq
      | exact (A04 pOdd pEven aOdd aEven n hO hA x hxq hxp).symm
      | exact A12 pOdd aOdd aEven n x hxp hxq
      | exact (A12 pOdd aOdd aEven n x hxq hxp).symm
      | exact A23 pOdd aOdd aEven n hA x hxp hxq
      | exact (A23 pOdd aOdd aEven n hA x hxq hxp).symm
      | exact A34 pOdd aOdd aEven n hA x hxp hxq
      | exact (A34 pOdd aOdd aEven n hA x hxq hxp).symm
      | exact (D13 aOdd aEven pOdd n hA x hxp hxq).elim
      | exact (D13 aOdd aEven pOdd n hA x hxq hxp).elim
      | exact (D14 aOdd aEven n hA x hxp hxq).elim
      | exact (D14 aOdd aEven n hA x hxq hxp).elim
      | exact (D24 aOdd aEven n hA x hxp hxq).elim
      | exact (D24 aOdd aEven n hA x hxq hxp).elim

theorem evenPieces_base_plus_short (S : FLatticePaper.Tiles.SurgicalWeak.WeakData)
    (pOdd pEven aOdd aEven : Word → PartialOdometer) (n : ℕ) :
    evenLPieces S pOdd pEven aOdd aEven (List.replicate (n + 1) Digit.two) true false =
      [stdPiece (pOdd (List.replicate n Digit.two)) (1, 1) (0, 0),
       stdPiece S.oneO (0, 0) (0, 0),
       stdPiece enlOdo (1, 1) (0, 0),
       { odo := aOdd (List.replicate n Digit.two), off := (0, 2), aff := (1, -1),
         exc := {x | x - (0, 2) + (0, 1) ∈ paperNearStairAltA (2 * (n : ℤ) + 3) ∧
           x ∈ (pOdd (List.replicate n Digit.two)).dom.image (· + (1, 1))} }] := by
  have hstrip : stripTrailing Digit.three (List.replicate (n + 1) Digit.two) = List.replicate (n + 1) Digit.two := by
    simp [stripTrailing, trailingCount]
  have hk : trailingCount Digit.three (List.replicate (n + 1) Digit.two) = 0 := by
    simp [trailingCount]
  have hW : W1Odd (List.replicate (n + 1) Digit.two) = false := by
    simp [W1Odd, phase, List.count_replicate]
  have hr1 : (SurgicalWeak.regsAt (List.replicate (n + 1) Digit.two)).1 = some (List.replicate n Digit.two) := by
    have := FLatticePaper.Tiles.SwapVacuousV27.regsAt_rep_two_fst [] n
    simpa using this
  have hr2 : (SurgicalWeak.regsAt (List.replicate (n + 1) Digit.two)).2 = none := by
    have h := FLatticePaper.Tiles.SwapVacuousV27.regsAt_rep_two_snd [] (n + 1)
    rw [List.nil_append] at h
    rw [h]
    rfl
  have hlast : decide ((List.replicate (n + 1) Digit.two).getLast? = some Digit.two) = true := by
    rw [List.replicate_succ']
    simp
  unfold evenLPieces
  simp only [hstrip, hk, hW, hr1, hr2, hlast]
  simp [evenKCoeff, altOff, altAff, evenLInitOff, evenLInitAff, q0Off, q0Aff,
    FLatticePaper.Tiles.SurgicalDict.offsetQ0, pairAffine, offsetA,
    vP1, vP2, vQ1, vQ2, FLatticePaper.Tiles.BaseTileProps.parents_two,
    FLatticePaper.Tiles.SurgicalAlt.coeffOff, FLatticePaper.Tiles.SurgicalAlt.coeffAffine, texV1Odd, texV2,
    texV1Even, hW, List.range_succ]
  simp only [FLatticePaper.Tiles.SurgicalWeak.regOdo]
  have e : 2 * ((n : ℤ) + 1) + 1 = 2 * (n : ℤ) + 3 := by ring
  try simp only [e]
  constructorm* _ ∧ _ <;> trivial


/-- **The `PiecesAgree` of the even plus base pieces at `2^(n+1)`, short.** -/
theorem plus_base_short_agree (S : FLatticePaper.Tiles.SurgicalWeak.WeakData) (hS : S = FLatticePaper.Tiles.WeakStepPaper.paperS)
    (pOdd pEven aOdd aEven : Word → PartialOdometer) (n : ℕ)
    (hO : SurgicalWeak.PaperBaseCond (List.replicate n Digit.two) (pOdd (List.replicate n Digit.two))
      (pEven (List.replicate n Digit.two)))
    (hA : FLatticePaper.Tiles.SurgicalAlt.PaperAltBaseCond (List.replicate n Digit.two) (aOdd (List.replicate n Digit.two))
      (aEven (List.replicate n Digit.two))) :
    PiecesAgree (evenLPieces S pOdd pEven aOdd aEven (List.replicate (n + 1) Digit.two) true false) (kappaPlus n) := by
  subst hS
  rw [evenPieces_base_plus_short]
  unfold PiecesAgree
  intro i j p q hp hq x hxp hxq hxpe hxqe
  rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq,
      reduceCtorEq] at hp hq <;> subst hp hq <;>
    first
      | rfl
      | exact A01 pOdd pEven aOdd aEven n hO x hxp hxq
      | exact (A01 pOdd pEven aOdd aEven n hO x hxq hxp).symm
      | exact A02 pOdd pEven aOdd aEven n hO x hxp hxq
      | exact (A02 pOdd pEven aOdd aEven n hO x hxq hxp).symm
      | exact A03 pOdd pEven aOdd aEven n hO hA x hxp hxq hxqe
      | exact (A03 pOdd pEven aOdd aEven n hO hA x hxq hxp hxpe).symm
      | exact A12 pOdd aOdd aEven n x hxp hxq
      | exact (A12 pOdd aOdd aEven n x hxq hxp).symm
      | exact A23 pOdd aOdd aEven n hA x hxp hxq
      | exact (A23 pOdd aOdd aEven n hA x hxq hxp).symm
      | exact (D13 aOdd aEven pOdd n hA x hxp hxq).elim
      | exact (D13 aOdd aEven pOdd n hA x hxq hxp).elim

end FLatticePaper.Tiles.EvenPlusBase
