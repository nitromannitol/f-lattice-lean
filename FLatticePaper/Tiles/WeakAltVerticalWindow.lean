import FLatticePaper.Tiles.WeakAltMaskBounds
import FLatticePaper.Tiles.AltShiftGeom
import FLatticePaper.Tiles.AltPieces
import FLatticePaper.Tiles.WeakStepAssembly
import FLatticePaper.Tiles.ReflectedCoverConverse
import FLatticePaper.Tiles.StdHalfTurnCentre

/-! Vertical window bounds for alternate copy contacts. -/

namespace FLatticePaper.Tiles.WeakAltVerticalWindow

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard (IsBase evenTile)
open FLatticePaper.Tiles.StandardClause (fracEven)
open FLatticePaper.Tiles.SurgicalWeak (regsAt)
open FLatticePaper.Tiles.SiteInduction
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)

/-- The two coarse s-window bounds for a point of an even register. -/
theorem even_window (w : Word) (hw : ¬ IsBase w) (z : Site)
    (hz : InH (parentsAt w).even z) :
    -(parentsAt w).even.den ≤ sCo (parentsAt w).even z ∧
      sCo (parentsAt w).even z ≤ tOf (parentsAt w).even +
        2 * (parentsAt w).even.num + (parentsAt w).even.den := by
  let q := (parentsAt w).even
  obtain ⟨-, -, hN, hND, -, hpar, -⟩ := AltPieces.parents_facts hw
  change 0 < q.num at hN
  change q.num < q.den at hND
  change (q.num + q.den) % 2 = 0 at hpar
  have hm : SiteInduction.muOf q = 1 := by simp [SiteInduction.muOf, hpar]
  have hl : -q.den ≤ lOf q (decide ((z.1 + z.2) % 2 = 0)) := by
    unfold lOf
    split_ifs <;> simp <;> omega
  change InH q z at hz
  change (-q.den ≤ sCo q z ∧ sCo q z ≤ tOf q + 2 * q.num + q.den)
  have hsL := hz.2.2.1
  have hsU := hz.2.2.2
  rw [hm] at hsU
  constructor <;> omega

/-- Grades of the two odd-register lattice vectors in the even-register frame. -/
theorem odd_vector_grades (w : Word) (hw : ¬ IsBase w) :
    6 * (parentsAt w).even.den + 2 * (parentsAt w).even.num ≤
        sCo (parentsAt w).even (texV1Odd (parentsAt w).odd) ∧
      sCo (parentsAt w).even (texV2 (parentsAt w).odd) =
        if phase w = 1 then 2 else -2 := by
  let p := (parentsAt w).odd
  let q := (parentsAt w).even
  obtain ⟨hp, hpD, hq, hqD, -, -, hdet⟩ := AltPieces.parents_facts hw
  change 0 < p.num at hp
  change p.num < p.den at hpD
  change 0 < q.num at hq
  change q.num < q.den at hqD
  change p.num * q.den - q.num * p.den = (if phase w = 1 then 1 else -1) at hdet
  change 6 * q.den + 2 * q.num ≤ sCo q (texV1Odd p) ∧
    sCo q (texV2 p) = if phase w = 1 then 2 else -2
  constructor
  · have h1 : 0 ≤ q.den * (p.den - 2) := mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ q.den * (p.num - 1) := mul_nonneg (by omega) (by omega)
    have h3 : 0 ≤ q.num * (p.den - p.num - 1) := mul_nonneg (by omega) (by omega)
    simp only [sCo, texV1Odd]
    nlinarith only [h1, h2, h3]
  · have he : sCo q (texV2 p) = 2 * (p.num * q.den - q.num * p.den) := by
      simp only [sCo, texV2]
      ring
    rw [he, hdet]
    split_ifs <;> norm_num

/-- The even-first reversed vertical mask cannot meet the displaced full even register. -/
theorem left_window_excluded (w u : Word) (hw : ¬ IsBase w)
    (hu : (regsAt w).2 = some u) (hphase : phase w ≠ 1) (z : Site)
    (hz : z ∈ placedSites (vRevStringAt (vWordOf u true).reverse 0)) :
    ¬ InH (parentsAt w).even
      (z - (texV1Odd (parentsAt w).odd + texV2 (parentsAt w).odd)) := by
  intro hQ
  have hparent := (WeakStepAssembly.regsAt_parents w).2 u hu
  have hz' := WeakAltMaskBounds.left_grade_upper u z hz
  change sCo (fracEven u) z < 4 * (fracEven u).den at hz'
  rw [← hparent] at hz'
  obtain ⟨hA, hB⟩ := odd_vector_grades w hw
  rw [if_neg hphase] at hB
  have hlow := (even_window w hw _ hQ).1
  rw [AltShiftGeom.sCo_sub, AltShiftGeom.sCo_add, hB] at hlow
  obtain ⟨-, -, hN, hND, -, -, -⟩ := AltPieces.parents_facts hw
  omega

/-- The odd-first forward vertical mask cannot meet the displaced full even register. -/
theorem right_window_excluded (w u : Word) (hw : ¬ IsBase w)
    (hu : (regsAt w).2 = some u) (hphase : phase w = 1) (z : Site)
    (hz : z ∈ placedSites (vStringAt (vWordOf u true)
      (lastPosOf (hStringAt (hWordOf u true) 0)))) :
    ¬ InH (parentsAt w).even
      (z - (texV2 (parentsAt w).odd - texV1Odd (parentsAt w).odd)) := by
  intro hQ
  have hparent := (WeakStepAssembly.regsAt_parents w).2 u hu
  have href := (ReflectedCoverConverse.vFwd_halfTurn_even u z).1 hz
  rw [StdHalfTurnCentre.stdCentre_even u] at href
  have hz' := WeakAltMaskBounds.left_grade_upper u
    (texV1Even (fracEven u) + texV2 (fracEven u) + (1, -1) - z) href
  change sCo (fracEven u) (texV1Even (fracEven u) + texV2 (fracEven u) + (1, -1) - z) <
    4 * (fracEven u).den at hz'
  rw [← hparent] at hz'
  have hC : sCo (parentsAt w).even
      (texV1Even (parentsAt w).even + texV2 (parentsAt w).even + (1, -1)) =
        tOf (parentsAt w).even + 2 * (parentsAt w).even.num := by
    simp only [sCo, tOf, texV1Even, texV2, Prod.fst_add, Prod.snd_add]
    ring
  rw [AltShiftGeom.sCo_sub, hC] at hz'
  obtain ⟨hA, hB⟩ := odd_vector_grades w hw
  rw [if_pos hphase] at hB
  have hupp := (even_window w hw _ hQ).2
  rw [AltShiftGeom.sCo_sub, AltShiftGeom.sCo_sub, hB] at hupp
  obtain ⟨-, -, hN, hND, -, -, -⟩ := AltPieces.parents_facts hw
  omega

end FLatticePaper.Tiles.WeakAltVerticalWindow
