import FLatticePaper.Tiles.WeakAltPartialPair
import FLatticePaper.Tiles.JointFamilyPaper
import FLatticePaper.Tiles.AltCorrectedNodeEven
import FLatticePaper.Tiles.AltGlueRespectsPaper

/-! Physical placement of partial alternate copy masks. -/

namespace FLatticePaper.Tiles.WeakAltPartialPairBridge

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard (IsBase evenTile)
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)
open FLatticePaper.Tiles.SiteInduction
open FLatticePaper.Tiles.StandardClause (fracEven)
open FLatticePaper.Tiles.SurgicalWeak (regsAt RespectsAnchored)
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointInduction
open FLatticePaper.Tiles.JointFamilyPaper
open FLatticePaper.Tiles.WeakAltPartialPair

/-- The first required local Q mask: the horizontal side and the phase-selected vertical side. -/
def firstMask (w u : Word) : Set Site :=
  {x | x ∈ placedSites (hStringAt (hWordOf u true) 0) ∨
    if phase w = 1 then
      x ∈ placedSites (vStringAt (vWordOf u true) (lastPosOf (hStringAt (hWordOf u true) 0)))
    else x ∈ placedSites (vRevStringAt (vWordOf u true).reverse 0)}

/-- The centre of the actual even-register tile. -/
def centre (w : Word) : Site :=
  texV1Even (parentsAt w).even + texV2 (parentsAt w).even + ((1 : ℤ), (-1 : ℤ))

/-- The opposite required mask, reflected in the even register. -/
def oppositeMask (w u : Word) : Set Site := {x | centre w - x ∈ firstMask w u}

/-- The offset of a Q copy in the corrected-copy order. -/
def copyOffset (w : Word) (i : ℕ) : Site :=
  (ClosedPathAlt.altEvenD w).getD (AltCorrectedNodeEven.evenCopyIdx i) 0

/-- The two required partial copies have the displacement from the window proof. -/
theorem copyOffset_diff (w : Word) : copyOffset w 2 - copyOffset w 0 = relativeOffset w := by
  by_cases hph : phase w = 1 <;> ext <;>
    simp [copyOffset, ClosedPathAlt.altEvenD, AltCorrectedNodeEven.evenCopyIdx,
      ClosedPathAlt.cofW, ClosedPathAlt.shiftQ, SurgicalDict.altShifts, SurgicalAlt.coeffOff,
      SurgicalAlt.altQ0Coeff, relativeOffset, hph, texV1Odd, texV1Even, texV2] <;> ring

/-- Every required point belongs to the actual parent tile odometer. -/
theorem mask_subset_parent (f : Word → JSlice) (w u : Word)
    (hR : RespectsAnchored (f u).tEven.dom (hWordOf u true) (vWordOf u true) (f u).tEven.val)
    (z : Site) (hz : z ∈ firstMask w u) : z ∈ (f u).tEven.dom := by
  rcases hz with hh | hv
  · exact LSidesOddV.side_mem_dom hR .hPlus hh
  · by_cases hph : phase w = 1
    · have hv' := hv
      simp only [if_pos hph] at hv'
      exact LSidesOddV.side_mem_dom hR .vPlus hv'
    · have hv' := hv
      simp only [if_neg hph] at hv'
      exact LSidesOddV.side_mem_dom hR .vMinus hv'

/-- Rotation of the actual full even-register odometer, from its joint properties. -/
theorem actual_parent_rotation (f : Word → JSlice) (w u : Word)
    (hgood : GoodBelow paperJointData f w.length) (hu : (regsAt w).2 = some u) :
    TileRotation (f u).tEven (f (Standard.swapW u)).tOdd (texV1Even (parentsAt w).even) := by
  have hlu : u.length < w.length := regsAt_lt w u (Or.inr hu)
  have hp := (WeakStepAssembly.regsAt_parents w).2 u hu
  have hrot := ((hgood u hlu).2.2.2.1).2.1
  change TileRotation (f u).tEven (f (Standard.swapW u)).tOdd (texV1Even (fracEven u)) at hrot
  rw [hp]
  exact hrot

/-- The rotated parent domain maps into the actual full Q copy. -/
theorem actual_rotated_domain (f : Word → JSlice) (w u : Word)
    (hgood : GoodBelow paperJointData f w.length) (hu : (regsAt w).2 = some u)
    (x : Site) (hx : x ∈ (f (Standard.swapW u)).tOdd.dom) :
    mulI x + texV1Even (parentsAt w).even - ((0 : ℤ), (1 : ℤ)) ∈ (f u).tEven.dom := by
  obtain ⟨_, _, _, _, _, _, hr⟩ := actual_parent_rotation f w u hgood hu
  exact (hr x hx).1

/-- The full actual Q copy is invariant under the even parent's half-turn. -/
theorem actual_parent_halfTurn (f : Word → JSlice) (w u : Word)
    (hgood : GoodBelow paperJointData f w.length) (hu : (regsAt w).2 = some u) :
    ∀ z, z ∈ (f u).tEven.dom ↔ centre w - z ∈ (f u).tEven.dom := by
  have hlu : u.length < w.length := regsAt_lt w u (Or.inr hu)
  have hparent := (WeakStepAssembly.regsAt_parents w).2 u hu
  have hprops := (hgood u hlu).2.2.1
  have hturn := hprops.2.2.2.1
  obtain ⟨_, _, _, ht⟩ := hturn
  have hc : centre w = texV1Even (fracEven u) + texV2 (fracEven u) + (1, -1) := by
    simp only [centre, hparent]
  intro z
  constructor
  · intro hz
    rw [hc]
    exact (ht z hz).1
  · intro hz
    have hh := (ht (centre w - z) (by simpa only [← hc] using hz)).1
    have he : centre w - (centre w - z) = z := by abel
    change (texV1Even (fracEven u) + texV2 (fracEven u) + (1, -1)) - (centre w - z) ∈ (f u).tEven.dom at hh
    rw [← hc, he] at hh
    exact hh

end FLatticePaper.Tiles.WeakAltPartialPairBridge
