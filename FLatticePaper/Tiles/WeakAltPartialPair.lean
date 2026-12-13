import FLatticePaper.Tiles.WeakAltMaskBounds
import FLatticePaper.Tiles.AltPieces
import FLatticePaper.Tiles.AltShiftGeom
import FLatticePaper.Tiles.WeakStepAssembly
import FLatticePaper.Tiles.RequiredOverlapReflection

/-! Required masks and overlaps of partial alternate copies. -/

namespace FLatticePaper.Tiles.WeakAltPartialPair

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard (IsBase)
open FLatticePaper.Tiles.SiteInduction
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)

/-- Relative offset of the second required Q copy from the first. -/
def relativeOffset (w : Word) : Site :=
  if phase w = 1 then
    texV1Even (parentsAt w).even + texV2 (parentsAt w).odd +
      texV2 (parentsAt w).odd - texV1Odd (parentsAt w).odd
  else
    texV1Odd (parentsAt w).odd + texV2 (parentsAt w).odd +
      texV2 (parentsAt w).odd - texV1Even (parentsAt w).even

/-- The exact grade of the displacement between the two partial Q copies. -/
theorem relative_t (w : Word) (hw : ¬ IsBase w) :
    tCo (parentsAt w).even (relativeOffset w) =
      2 - 2 * ((parentsAt w).odd.den * ((parentsAt w).even.den + (parentsAt w).even.num) +
        (parentsAt w).odd.num * ((parentsAt w).even.den - (parentsAt w).even.num)) := by
  let p := (parentsAt w).odd
  let q := (parentsAt w).even
  obtain ⟨-, -, -, -, -, -, hdet⟩ := AltPieces.parents_facts hw
  change p.num * q.den - q.num * p.den = (if phase w = 1 then 1 else -1) at hdet
  have hU : tCo q (texV1Even q) = 0 := by simp only [tCo, texV1Even]; ring
  have hA : tCo q (texV1Odd p) = -2 * (p.num * q.den - q.num * p.den) := by
    simp only [tCo, texV1Odd]; ring
  have hB : tCo q (texV2 p) = -p.den * (q.den + q.num) - p.num * (q.den - q.num) := by
    simp only [tCo, texV2]; ring
  change tCo q (relativeOffset w) = 2 - 2 * (p.den * (q.den + q.num) + p.num * (q.den - q.num))
  unfold relativeOffset
  dsimp [p, q] at hU hA hB hdet ⊢
  split_ifs with hph
  · simp only [AltShiftGeom.tCo_sub, AltShiftGeom.tCo_add, hU, hA, hB, hdet, if_pos hph]
    ring
  · simp only [AltShiftGeom.tCo_sub, AltShiftGeom.tCo_add, hU, hA, hB, hdet, if_neg hph]
    ring

/-- The bottom marks of the first partial copy miss the entire opposite Q copy. -/
theorem horizontal_window_excluded (w u : Word) (hw : ¬ IsBase w)
    (hu : (SurgicalWeak.regsAt w).2 = some u) (z : Site)
    (hz : z ∈ placedSites (hStringAt (hWordOf u true) 0)) :
    ¬ InH (parentsAt w).even (z - relativeOffset w) := by
  intro hQ
  let p := (parentsAt w).odd
  let q := (parentsAt w).even
  obtain ⟨hp, hpD, hq, hqD, -, hqe, -⟩ := AltPieces.parents_facts hw
  change 0 < p.num at hp
  change p.num < p.den at hpD
  change 0 < q.num at hq
  change q.num < q.den at hqD
  change (q.num + q.den) % 2 = 0 at hqe
  have hC : 2 ≤ q.den - q.num := by omega
  have hparent := (WeakStepAssembly.regsAt_parents w).2 u hu
  have hX := WeakAltMaskBounds.horizontal_grade_lower u z hz
  change -2 * ((StandardClause.fracEven u).num + (StandardClause.fracEven u).den) <
    tCo (StandardClause.fracEven u) z at hX
  rw [← hparent] at hX
  change -2 * (q.num + q.den) < tCo q z at hX
  have hT := hQ.2.1
  have hnn : 0 ≤ aOf q (decide (((z - relativeOffset w).1 + (z - relativeOffset w).2) % 2 = 0)) := by
    unfold aOf
    split_ifs
    · exact le_min (by omega) (by omega)
    · omega
  change tCo q (z - relativeOffset w) ≤ q.den + q.num -
    aOf q (decide (((z - relativeOffset w).1 + (z - relativeOffset w).2) % 2 = 0)) at hT
  rw [AltShiftGeom.tCo_sub, relative_t w hw] at hT
  change tCo q z - (2 - 2 * (p.den * (q.den + q.num) + p.num * (q.den - q.num))) ≤ _ at hT
  have h1 := mul_nonneg (show 0 ≤ p.den - 2 by omega) (show 0 ≤ q.den + q.num by omega)
  have h2 := mul_nonneg (show 0 ≤ p.num - 1 by omega) (show 0 ≤ q.den - q.num by omega)
  nlinarith only [hX, hT, hnn, h1, h2, hC, hq, hqD]

/-- A reflected horizontal/full intersection gives a forward horizontal/full intersection. -/
theorem reflected_horizontal_excluded (C a b : Site) (H Q : Standard.Tile)
    (hQ : ∀ z, z ∈ Q ↔ C - z ∈ Q)
    (hdisj : ∀ x, x ∈ Standard.shift H a → x ∈ Standard.shift Q b → False)
    (x : Site) (hx : x ∈ Standard.shift (RequiredOverlapReflection.reflect C H) b)
    (hy : x ∈ Standard.shift Q a) : False := by
  have he : C + a + b - (C + a + b - x) = x := by abel
  have hp : C + a + b + 0 - (C + a + b - x) ∈
      Standard.shift (RequiredOverlapReflection.reflect C H) (b + 0) ∧
      C + a + b + 0 - (C + a + b - x) ∈ Standard.shift Q (a + 0) := by
    simpa only [he, add_zero] using And.intro hx hy
  have h := (RequiredOverlapReflection.required_cross_reflect C a b 0 (C + a + b - x) H Q hQ).2 hp
  exact hdisj _ h.1 h.2

/-- The reflected left-coordinate sum has the same grade in both phases. -/
theorem vertical_sum_grade (w : Word) (hw : ¬ IsBase w) :
    let q := (parentsAt w).even
    let C := texV1Even q + texV2 q + ((1 : ℤ), (-1 : ℤ))
    sCo q (if phase w = 1 then C - relativeOffset w else C + relativeOffset w) =
      sCo q (texV1Odd (parentsAt w).odd) + 2 * q.num - 4 := by
  let p := (parentsAt w).odd
  let q := (parentsAt w).even
  obtain ⟨-, -, -, -, -, -, hdet⟩ := AltPieces.parents_facts hw
  change p.num * q.den - q.num * p.den = (if phase w = 1 then 1 else -1) at hdet
  have hB : sCo q (texV2 p) = 2 * (p.num * q.den - q.num * p.den) := by
    simp only [sCo, texV2]; ring
  have hU : sCo q (texV1Even q) = tOf q := by
    simp only [sCo, texV1Even, tOf]; ring
  have hC : sCo q (texV1Even q + texV2 q + ((1 : ℤ), (-1 : ℤ))) = tOf q + 2 * q.num := by
    simp only [sCo, tOf, texV1Even, texV2, Prod.fst_add, Prod.snd_add]
    ring
  have hdelta : sCo q (relativeOffset w) =
      if phase w = 1 then tOf q + 4 - sCo q (texV1Odd p)
      else sCo q (texV1Odd p) - 4 - tOf q := by
    unfold relativeOffset
    dsimp [p, q] at hU hB hdet ⊢
    split_ifs with hph
    · simp only [AltShiftGeom.sCo_sub, AltShiftGeom.sCo_add, hU, hB, hdet, if_pos hph]
      ring
    · simp only [AltShiftGeom.sCo_sub, AltShiftGeom.sCo_add, hU, hB, hdet, if_neg hph]
      ring
  change sCo q (if phase w = 1 then
    texV1Even q + texV2 q + (1, -1) - relativeOffset w else
    texV1Even q + texV2 q + (1, -1) + relativeOffset w) = sCo q (texV1Odd p) + 2 * q.num - 4
  split_ifs with hph
  · rw [AltShiftGeom.sCo_sub, hC, hdelta, if_pos hph]
    ring
  · rw [AltShiftGeom.sCo_add, hC, hdelta, if_neg hph]
    ring

end FLatticePaper.Tiles.WeakAltPartialPair
