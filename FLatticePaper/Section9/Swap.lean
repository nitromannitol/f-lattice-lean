import FLatticePaper.Section9.TargetBase
import FLatticePaper.Section9.Distinct
import FLatticePaper.Section9.ChartWords
import FLatticePaper.Tiles.StandardHalfTurn
import FLatticePaper.Tiles.JointFamilyPaper
import FLatticePaper.Tiles.LOppAltZeroPaper

/-! # The turn of the per-word target and the reduction to physical words

The quarter turn and the rotation carry the criterion (9.1) of the four tile odometers of a word
to the four tile odometers of its turn `swapW w` (the digits `2` and `3` exchanged). Since the
turn is an involution and preserves the base words, the per-word target at every word follows
from the target at the physical non-base words (the words beginning in `1` or `3`): a word
beginning in `2` is the turn of a word beginning in `3`. With the unconditional joint family of
the paper data and the distinctness of the even pair, `theorem:odometers` follows from the
per-word target at the physical non-base words. -/

namespace FLatticePaper.Section9

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
  FLatticePaper.Tiles.StandardClause FLatticePaper.Tiles.CommonExtFamily
  FLatticePaper.Tiles.SiteStrings

/-! ### The rotation transfers -/

private theorem oddSite_offset : ¬ EvenSite ((0 : ℤ), (-1 : ℤ)) := by
  unfold EvenSite
  decide

/-- The rotated field `x ↦ A(ix + c) + h₀(x) + γ·x` keeps binary heights and the absence of
forbidden sets when `c` is an odd site. -/
private theorem rotAlt_criterion {A : Field} (c γ : Site) (hc : ¬ EvenSite c)
    (hb : BinaryHeight A) (hn : NoForbidden A) :
    BinaryHeight (fun x => A (mulI x + c) + Induction.harmonicGrid x + dotS γ x) ∧
      NoForbidden (fun x => A (mulI x + c) + Induction.harmonicGrid x + dotS γ x) := by
  have hharm : Harmonic (fun x => Induction.harmonicGrid x + dotS γ x) := by
    intro x
    have h1 := Induction.harmonicGrid_harmonic x
    have e1 : (incomingNeg x).1 + (incomingPos x).1 = 2 * x.1 := by
      by_cases he : EvenSite x
      · simp only [incomingNeg, incomingPos, if_pos he]; omega
      · simp only [incomingNeg, incomingPos, if_neg he]; omega
    have e2 : (incomingNeg x).2 + (incomingPos x).2 = 2 * x.2 := by
      by_cases he : EvenSite x
      · simp only [incomingNeg, incomingPos, if_pos he]; omega
      · simp only [incomingNeg, incomingPos, if_neg he]; omega
    unfold laplacian at h1 ⊢
    simp only [dotS]
    linear_combination h1 + γ.1 * e1 + γ.2 * e2
  have heq : (fun x => A (mulI x + c) + Induction.harmonicGrid x + dotS γ x) =
      fun y => A (QuarterTurn.counterclockwise.mapSite c y) +
        (fun x => Induction.harmonicGrid x + dotS γ x) y := by
    funext x
    show A (mulI x + c) + Induction.harmonicGrid x + dotS γ x =
      A (mulI x + c) + (Induction.harmonicGrid x + dotS γ x)
    ring
  rw [heq]
  exact ⟨BinaryHeight.quarterTurn hb QuarterTurn.counterclockwise c hc _ hharm,
    NoForbidden.quarterTurn hn QuarterTurn.counterclockwise c hc _ hharm⟩

/-- The offsets `(altCf w b).1` are odd sites. -/
private theorem altCf_fst_odd (w : Word) (b : Bool) : ¬ EvenSite (JointFamily.altCf w b).1 := by
  have hq : ((parentsAt w).even.num + (parentsAt w).even.den) % 2 = 0 :=
    (parentsAt_valid w).even_parity
  unfold EvenSite
  cases b <;> cases h : JointFamily.W1Odd w <;>
    simp only [JointFamily.altCf, h, Bool.false_eq_true, if_false, if_true, JointFamily.vP1,
      JointFamily.vP2, JointFamily.vQ1, texV1Odd, texV1Even, texV2, smul_eq_mul, Prod.fst_add,
      Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd] <;> omega

/-- The quarter turn carries the target of the even standard tile odometer of `w` to the odd
standard tile odometer of `swapW w`. -/
theorem recurrentPlaneField_odd_standard_of_swapW (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word)
    (h : RecurrentPlaneField (fracEven w) (↑(Standard.evenTile w) : Set Site) (f w).tEven) :
    RecurrentPlaneField (fracOdd (Standard.swapW w))
      (↑(Standard.oddTile (Standard.swapW w)) : Set Site) (f (Standard.swapW w)).tOdd := by
  obtain ⟨G, ⟨hc, hp, hg⟩, hb, hn⟩ := h
  exact ⟨Induction.quarterTurnField G, standard_rotation f hf w G hc hp hg,
    BinaryHeight.quarterTurn hb QuarterTurn.counterclockwise (0, -1) oddSite_offset
      Induction.harmonicGrid Induction.harmonicGrid_harmonic,
    NoForbidden.quarterTurn hn QuarterTurn.counterclockwise (0, -1) oddSite_offset
      Induction.harmonicGrid Induction.harmonicGrid_harmonic⟩

/-- The rotation carries the target of the odd alternate tile odometer of `w` to the even
alternate tile odometer of `swapW w`. -/
theorem recurrentPlaneField_even_alternate_of_swapW (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word)
    (h : RecurrentPlaneField (fracOdd w)
      (↑(SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w) : Set Site) (f w).aOdd) :
    RecurrentPlaneField (fracEven (Standard.swapW w))
      (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles (Standard.swapW w)) :
        Set Site)
      (f (Standard.swapW w)).aEven := by
  obtain ⟨A, ⟨hA, hp, hg⟩, hb, hn⟩ := h
  obtain ⟨h1, h2, h3⟩ := alternate_rotation_odd f hf w A hA hp hg
  obtain ⟨hb', hn'⟩ := rotAlt_criterion (JointFamily.altCf w true).1
    (JointFamily.altCf w true).2 (altCf_fst_odd w true) hb hn
  exact ⟨_, ⟨h1, h2, h3⟩, hb', hn'⟩

/-- **The turn of the per-word target**: the target at `w` gives the target at `swapW w`. -/
theorem wordTarget_swapW (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f) (w : Word)
    (h : WordTarget f w) : WordTarget f (Standard.swapW w) := by
  obtain ⟨hOS, hES, hOA, hEA⟩ := h
  exact ⟨recurrentPlaneField_odd_standard_of_swapW f hf w hES,
    recurrentPlaneField_even_standard_of_swap f hf w hOS,
    recurrentPlaneField_odd_alternate_of_swap f hf w hEA,
    recurrentPlaneField_even_alternate_of_swapW f hf w hOA⟩

/-! ### The four tiles of a word -/

/-- The tile of a tile type at a word: the odd and even standard tiles for `P, Q`, the odd and
even alternate tiles for `J, H`. -/
def TileType.tile (w : Word) : TileType → Set Site
  | .P => (↑(Standard.oddTile w) : Set Site)
  | .Q => (↑(Standard.evenTile w) : Set Site)
  | .J => (↑(SurgicalAltTiles.altOddTile PaperAltBase.paperAltBaseTiles w) : Set Site)
  | .H => (↑(SurgicalAltTiles.altEvenTile PaperAltBase.paperAltBaseTiles w) : Set Site)

/-- The tile odometer of a tile type at a word in the family `f`. -/
def TileType.odometer (f : Word → JointFamily.JSlice) (w : Word) : TileType → PartialOdometer
  | .P => (f w).tOdd
  | .Q => (f w).tEven
  | .J => (f w).aOdd
  | .H => (f w).aEven

/-- The per-word target says that each of the four tile odometers of the word has a plane field
satisfying the criterion (9.1). -/
theorem wordTarget_iff (f : Word → JointFamily.JSlice) (w : Word) :
    WordTarget f w ↔
      ∀ t : TileType, RecurrentPlaneField (t.frac w) (t.tile w) (t.odometer f w) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ t
    cases t
    exacts [h1, h2, h3, h4]
  · intro h
    exact ⟨h .P, h .Q, h .J, h .H⟩

/-! ### The reduction to physical words -/

/-- A base word stays a base word under the turn. -/
private theorem isBase_swapW {w : Word} (hw : Standard.IsBase w) :
    Standard.IsBase (Standard.swapW w) := by
  by_contra h
  have := Standard.nonbase_swap h
  rw [StandardHalfTurn.swapW_swapW] at this
  exact this hw

/-- **The per-word target from the physical words**: if the target holds at every physical
non-base word, it holds at every word. -/
theorem wordTarget_all_of_physical (f : Word → JointFamily.JSlice)
    (hf : JointFamily.IsJointFamily JointFamilyPaper.paperJointData f)
    (h : ∀ w, Physical w → ¬ Standard.IsBase w → WordTarget f w) (w : Word) :
    WordTarget f w := by
  by_cases hb : Standard.IsBase w
  · exact wordTarget_base f hf w hb
  rcases physical_or_swapW_physical w with hp | hp
  · exact h w hp hb
  · have h' := wordTarget_swapW f hf _ (h _ hp (Standard.nonbase_swap hb))
    rwa [StandardHalfTurn.swapW_swapW] at h'

/-- **The odometer theorem from the physical words** (conditional): if for every paper joint
family the per-word target holds at every physical non-base word, then `theorem:odometers`
holds. -/
theorem odometersTheorem_of_physical
    (h : ∀ (f : Word → JointFamily.JSlice),
      JointFamily.IsJointFamily JointFamilyPaper.paperJointData f →
      ∀ w, Physical w → ¬ Standard.IsBase w → WordTarget f w) : OdometersTheorem := by
  obtain ⟨f, hf⟩ :=
    JointFamilyPaper.joint_family_paper LOppAltZeroPaper.corrected_compat_input_paper
  exact odometersTheorem_of_wordTargets_family f hf
    (fun w _ => wordTarget_all_of_physical f hf (h f hf) w)

end FLatticePaper.Section9
