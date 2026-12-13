import FLatticePaper.Tiles.HeadQRegion
import FLatticePaper.Tiles.EvenPlusBase

/-! # The Q copy and the plus head at `2^j 3` (the pieces of `HeadQBaseInput`)

For `j = m + 1`, the word `hqWord j = 2^j 3` has parents `⟨⟨j, j+1⟩, ⟨2j+1, 2j+3⟩⟩`. The adjacent Q copy of `HeadQ` is the
standard piece `stdPiece E (offQ ±) (affQ ±)` with `E` the even odometer of `2^j`; `offQ` and `affQ` are the definitions of
`CorrectedLQFam.offQ` and `affQ` (with the same bodies), evaluated at `2^j 3`. The even odometer at `2^j` is `nladderN (2j+2)` with
values `paperNearLadderValue (2j+2) (· + (0,1))`, by the `rep two` clause of `PaperBaseCond`. The plus head is `PP4` at `m = j - 1`.

The minus head is not in this module: its offset and affine are hand-derived and not yet checked in Lean. -/

namespace FLatticePaper.Tiles.HeadQPieces

open FLatticePaper.Farey
open FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointGlue
open FLatticePaper.Construction
open FLatticePaper.Tiles.Standard

/-- The word `2^j 3`. -/
def hqWord (j : ℕ) : Word := List.replicate j Digit.two ++ [Digit.three]

theorem hqParents (j : ℕ) :
    parentsAt (hqWord j) = ⟨⟨(j : ℤ), (j : ℤ) + 1⟩, ⟨2 * (j : ℤ) + 1, 2 * (j : ℤ) + 3⟩⟩ := by
  unfold hqWord
  rw [parentsAt_append_singleton, FLatticePaper.Tiles.BaseTileProps.parents_two]
  simp only [Parents.step, Parents.current, Parents.combine]
  congr 2

theorem hqW1Odd (j : ℕ) : W1Odd (hqWord j) = false := by
  simp [W1Odd, phase, hqWord, List.count_append, List.count_replicate]

/-- The offset of the adjacent Q copy (as `CorrectedLQFam.offQ`). -/
def hqOffQ (plus : Bool) (w : Word) : Site :=
  if plus then altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Plus) +
      (SurgicalDict.altShifts (W1Odd w) (vP2 w) (vQ1 w)).2
  else altOff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus)

/-- The affine factor of the adjacent Q copy (as `CorrectedLQFam.affQ`). -/
def hqAffQ (plus : Bool) (w : Word) : Site :=
  if plus then altAff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Plus) + aP2 w
  else altAff w (SurgicalAlt.altQ0Coeff (W1Odd w) .dsQ1Minus)

theorem hqOffQ_plus (j : ℕ) : hqOffQ true (hqWord j) = (-2 * (j : ℤ) - 4, 0) := by
  ext <;> simp [hqOffQ, hqW1Odd, altOff, SurgicalAlt.coeffOff, vP1, vP2, vQ1, vQ2, hqParents, texV1Odd, texV2,
    texV1Even, SurgicalAlt.altQ0Coeff, SurgicalDict.altShifts] <;> ring

theorem hqOffQ_minus (j : ℕ) : hqOffQ false (hqWord j) = (2 * (j : ℤ) + 1, 4 * (j : ℤ) + 1) := by
  ext <;> simp [hqOffQ, hqW1Odd, altOff, SurgicalAlt.coeffOff, vP1, vP2, vQ1, vQ2, hqParents, texV1Odd, texV2,
    texV1Even, SurgicalAlt.altQ0Coeff] <;> ring

theorem hqAffQ_plus (j : ℕ) : hqAffQ true (hqWord j) = ((j : ℤ), -((j : ℤ) + 1)) := by
  ext <;> simp [hqAffQ, hqW1Odd, altAff, SurgicalAlt.coeffAffine, aP2, offsetA, hqParents,
    SurgicalAlt.altQ0Coeff]

theorem hqAffQ_minus (j : ℕ) : hqAffQ false (hqWord j) = ((j : ℤ), -((j : ℤ) + 1)) := by
  ext <;> simp [hqAffQ, hqW1Odd, altAff, SurgicalAlt.coeffAffine, hqParents, SurgicalAlt.altQ0Coeff]

/-- The standard piece of the adjacent Q copy at `2^j 3`, over the even odometer `E` of `2^j`. -/
def hqPiece (j : ℕ) (E : PartialOdometer) (plus : Bool) : Piece :=
  stdPiece E (hqOffQ plus (hqWord j)) (hqAffQ plus (hqWord j))

/-- Membership in the shifted near ladder `nladderN d`. -/
theorem hq_mem_nladderN (d : ℤ) (y : Site) : y ∈ nladderN d ↔ y + ((0 : ℤ), (1 : ℤ)) ∈ nladderF d := by
  unfold nladderN shift
  constructor
  · intro h
    obtain ⟨a, ha, hay⟩ := Finset.mem_image.mp h
    subst hay
    show a + ((0 : ℤ), (-1 : ℤ)) + ((0 : ℤ), (1 : ℤ)) ∈ nladderF d
    have e : a + ((0 : ℤ), (-1 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = a := by ext <;> simp
    rw [e]
    exact ha
  · intro h
    exact Finset.mem_image.mpr ⟨y + ((0 : ℤ), (1 : ℤ)), h, by ext <;> simp⟩

/-- The placed sites of the Q copy: `x` is placed iff `x - offQ + (0,1)` lies in `nladderF (2(m+1)+2)`. -/
theorem hq_placed (m : ℕ) (O E : PartialOdometer)
    (hS : SurgicalWeak.PaperBaseCond (List.replicate (m + 1) Digit.two) O E) (plus : Bool) (x : Site) :
    x ∈ (hqPiece (m + 1) E plus).placed ↔
      x - hqOffQ plus (hqWord (m + 1)) + ((0 : ℤ), (1 : ℤ)) ∈ nladderF (2 * ((m + 1 : ℕ) : ℤ) + 2) := by
  rw [EvenPlusBase.placed_iff]
  show x - hqOffQ plus (hqWord (m + 1)) ∈ E.dom ↔ _
  rw [(hS.2.2 (m + 1) (by omega) rfl).2.2.1, hq_mem_nladderN]

/-- The value of the Q copy: the even base odometer of `2^j` evaluated at the shifted site, plus the affine factor. -/
theorem hq_val (m : ℕ) (O E : PartialOdometer)
    (hS : SurgicalWeak.PaperBaseCond (List.replicate (m + 1) Digit.two) O E) (plus : Bool) (x : Site)
    (hx : x ∈ (hqPiece (m + 1) E plus).placed) :
    pieceVal (hqPiece (m + 1) E plus) x =
      paperNearLadderValue (2 * ((m + 1 : ℕ) : ℤ) + 2) (x - hqOffQ plus (hqWord (m + 1)) + ((0 : ℤ), (1 : ℤ))) +
        ((hqAffQ plus (hqWord (m + 1))).1 * x.1 + (hqAffQ plus (hqWord (m + 1))).2 * x.2) := by
  have hmem : x - hqOffQ plus (hqWord (m + 1)) ∈ E.dom := (EvenPlusBase.placed_iff _ x).mp hx
  have hv := (hS.2.2 (m + 1) (by omega) rfl).2.2.2 _ hmem
  show E.val (x - hqOffQ plus (hqWord (m + 1))) +
      ((hqAffQ plus (hqWord (m + 1))).1 * x.1 + (hqAffQ plus (hqWord (m + 1))).2 * x.2) = _
  rw [hv]

/-- **The plus identity of `HeadQ` at `2^j 3`** (`j = m + 1`): the plus head `PP4` and the adjacent Q copy differ by the
constant `-2(j+1)` on their overlap. -/
theorem headQ_plus_base (m : ℕ) (aOdd aEven : Word → PartialOdometer) (O E : PartialOdometer)
    (hA : SurgicalAlt.PaperAltBaseCond (List.replicate m Digit.two) (aOdd (List.replicate m Digit.two))
      (aEven (List.replicate m Digit.two)))
    (hS : SurgicalWeak.PaperBaseCond (List.replicate (m + 1) Digit.two) O E) :
    ∃ c : ℤ, ∀ x ∈ (EvenPlusBase.PP4 aOdd m).placed, x ∈ (hqPiece (m + 1) E true).placed →
      pieceVal (EvenPlusBase.PP4 aOdd m) x - pieceVal (hqPiece (m + 1) E true) x = c := by
  refine ⟨-2 * ((m : ℤ) + 2), fun x hH hQ => ?_⟩
  have hHp := (EvenPlusBase.PP4_placed aOdd aEven m hA x).mp hH
  have e1 : x - hqOffQ true (hqWord (m + 1)) + ((0 : ℤ), (1 : ℤ)) =
      (x.1 + 2 * ((m : ℤ) + 1) + 4, x.2 + 1) := by
    rw [hqOffQ_plus]
    ext <;> first | (simp; done) | (simp; ring)
  have hQ' : (x.1 + 2 * ((m : ℤ) + 1) + 4, x.2 + 1) ∈ nladderF (2 * ((m : ℤ) + 1) + 2) := by
    have h := (hq_placed m O E hS true x).mp hQ
    rw [e1] at h
    push_cast at h
    exact h
  have hH' : (x.1 + 1, x.2 - 2 * ((m : ℤ) + 1) - 2) ∈ paperNearStairAltTile (2 * ((m : ℤ) + 1) + 1) := by
    have e2 : x.2 - 2 * ((m : ℤ) + 1) - 2 = x.2 - 2 * (m : ℤ) - 4 := by ring
    have e3 : 2 * ((m : ℤ) + 1) + 1 = 2 * (m : ℤ) + 3 := by ring
    rw [e2, e3]
    exact hHp
  have k := HeadQRegion.headQ_plus ((m : ℤ) + 1) x.1 x.2 hH' hQ'
  have e2 : x.2 - 2 * ((m : ℤ) + 1) - 2 = x.2 - 2 * (m : ℤ) - 4 := by ring
  have e3 : 2 * ((m : ℤ) + 1) + 1 = 2 * (m : ℤ) + 3 := by ring
  rw [e2, e3] at k
  have hv := hq_val m O E hS true x hQ
  rw [e1, hqAffQ_plus] at hv
  push_cast at hv
  rw [EvenPlusBase.PP4_val aOdd aEven m hA x hH, hv]
  linear_combination k

end FLatticePaper.Tiles.HeadQPieces
