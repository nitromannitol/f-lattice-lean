import FLatticePaper.Tiles.WeakCorrectedEvenHorizontal
import FLatticePaper.Tiles.ClosedWalkEven
import FLatticePaper.Tiles.OverlapSides
import FLatticePaper.Tiles.AltItem3

/-! # The second lattice vector of the weak even child

The lower boundary field is the weak glue and the upper field is assembled from the two
full upper copies. Their corner factors and their values on the lattice overlap give
second-vector compatibility for the actual weak even child.
-/

namespace FLatticePaper.Tiles.WeakCorrectedEvenV2

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SiteStrings FLatticePaper.Tiles.SurgicalWeak
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.WeakStepAssembly
open FLatticePaper.Tiles.OverlapStrings FLatticePaper.Tiles.GlueRespectsAll
open FLatticePaper.Tiles.WeakCorrectedCornersOdd FLatticePaper.Tiles.WeakCorrectedCornersEven
open FLatticePaper.Tiles.WeakCorrectedEvenHorizontal

/-- The upper endpoint of a second-vector edge lies on the even tile's reversed horizontal string. -/
theorem even_second_overlap_in_reverse (w : Word) (x : Site)
    (hx : x ∈ evenTile w) (hxv : x + texV2 (fracEven w) ∈ evenTile w) :
    x + texV2 (fracEven w) ∈ placedSites (hRevStringAt (hWordOf w true).reverse
      (lastPosOf (vRevStringAt (vWordOf w true).reverse 0))) := by
  let v := texV2 (fracEven w)
  let bottom := hStringAt (hWordOf w true) 0
  let top := hRevStringAt (hWordOf w true).reverse (1, -2)
  have hx' : x - (-v) ∈ evenTile w := by simpa [v] using hxv
  obtain ⟨_, htop⟩ := common_in_strings_of_translate (evenTile_hcc w) (-v)
    (even_hdisj_neg2 w) {z | tileCovers bottom z} {z | tileCovers top z}
    (OverlapSides.horizontal_H2X_even w) (OverlapSides.horizontal_H2Y_even w) x hx hx'
  have ht := (StdPseudoAnchoredSets.mem_placedSites_iff_tileCovers top x).2 htop
  have hoff : lastPosOf (vRevStringAt (vWordOf w true).reverse 0) = (1, -2) + v := by
    rw [GlueStringDecomp.lp_left_even, zero_add, add_comm v]
  rw [hoff, hRevStringAt_add, AltItem3.mem_placedSites_map]
  change x + v - v ∈ placedSites top
  rwa [add_sub_cancel_right]

/-- The even second-vector difference follows from its two horizontal fields and agreement with the actual
glue along the translated upper overlap. -/
theorem even_lattice_v2_of_fields (w : Word) (ge upper : Site → ℤ)
    (hbottom : RespectsTiles .horizontal false (hStringAt (hWordOf w true) 0) ge)
    (htop : RespectsTiles .horizontal true (hRevStringAt (hWordOf w true).reverse
      (lastPosOf (vRevStringAt (vWordOf w true).reverse 0))) upper)
    (hcorner : tileAffine upper (cornerTiles (hWordOf w true) (vWordOf w true) 0).2.2.1 -
      tileAffine ge (cornerTiles (hWordOf w true) (vWordOf w true) 0).2.1 =
      ((((parentsAt w).current .even).num : ℚ) - 1, 1 - (((parentsAt w).current .even).den : ℚ)))
    (hvalues : ∀ y ∈ placedSites (hRevStringAt (hWordOf w true).reverse
      (lastPosOf (vRevStringAt (vWordOf w true).reverse 0))),
      y - texV2 (fracEven w) ∈ evenTile w → upper y = ge y) :
    LatticeSelfCompatible (⟨evenTile w, ge⟩ : PartialOdometer) (texV2 (fracEven w))
      (offsetA (fracEven w).num (fracEven w).den true) := by
  obtain ⟨κ, hκ⟩ := horizontal_kappa_even_of_fields w ge upper hbottom htop hcorner
    (OverlapSides.horizontal_H2X_even w) (OverlapSides.horizontal_H2Y_even w)
  refine ⟨-κ, fun x hx hxv => ?_⟩
  change x ∈ evenTile w at hx
  change x + texV2 (fracEven w) ∈ evenTile w at hxv
  have h := hκ x (Finset.mem_coe.2 hx) (by rw [sub_neg_eq_add]; exact Finset.mem_coe.2 hxv)
  have hupper := hvalues _ (even_second_overlap_in_reverse w x hx hxv) (by rwa [add_sub_cancel_right])
  rw [sub_neg_eq_add, hupper] at h
  simp only [dotS, offsetA]
  linarith

/-- The second-vector affine difference for the paper's corrected weak even child. -/
theorem even_lattice_v2_paper (f : Word → JSlice) (w u1 u2 : Word)
    (hgood : JointInduction.GoodBelow JointFamilyPaper.paperJointData f w.length)
    (hc : CorrectedAfterTwo w) (hreg : regsAt w = (some u1, some u2))
    (κo κe : ℕ → ℤ) (go ge : Site → ℤ) (hglue : GluedChildren f w u1 u2 κo κe go ge) :
    LatticeSelfCompatible (⟨evenTile w, ge⟩ : PartialOdometer)
      (texV2 ((parentsAt w).current .even))
      (offsetA ((parentsAt w).current .even).num ((parentsAt w).current .even).den true) := by
  have hl1 : u1.length < w.length := JointInduction.regsAt_lt w u1 (Or.inl (by rw [hreg]))
  have hl2 : u2.length < w.length := JointInduction.regsAt_lt w u2 (Or.inr (by rw [hreg]))
  obtain ⟨hS1, -⟩ := hgood u1 hl1
  obtain ⟨hS2, -⟩ := hgood u2 hl2
  have hdO : (f u1).tOdd.dom = oddTile u1 := by
    rw [(slice_domains _ _ _ hS1).1, JointFamilyPaper.paper_S]
    rfl
  have hdE : (f u2).tEven.dom = evenTile u2 := by
    rw [(slice_domains _ _ _ hS2).2, JointFamilyPaper.paper_S]
    rfl
  have hRP := (slice_respects _ _ _ hS1).1
  have hRQ := (slice_respects _ _ _ hS2).2
  rw [hdO] at hRP
  rw [hdE] at hRQ
  have hnorm := TileSlopeZeroPaper.tileSlopeZero_paper JointFamilyPaper.paperJointData
    JointFamilyPaper.paper_S JointFamilyPaper.paper_altBase f w.length hgood
  obtain ⟨⟨βP, hNP⟩, -⟩ := hnorm u1 hl1
  obtain ⟨-, ⟨βQ, hNQ⟩⟩ := hnorm u2 hl2
  obtain ⟨hbottom, htop, hvalues, hcornerValues⟩ :=
    horizontal_fields f w u1 u2 hc.1 hreg hc.2 hRP βP (normal_of _ _ hNP)
      hRQ βQ (normal_of _ _ hNQ) κo κe go ge hglue
  have hC : tileAffine (upperField f w u1 u2 κe) (stdCorners w true).2.2.1 =
      tileAffine ge (stdCorners w true).2.2.1 := by
    unfold tileAffine
    rw [slopeOf_congr (upperField f w u1 u2 κe) ge _ hcornerValues]
  have hpaper := (WeakCorrectedCornersEven.corner_affine_paper
    f w u1 u2 hgood hreg κo κe go ge hglue).2.2
  have hcorner : tileAffine (upperField f w u1 u2 κe)
        (cornerTiles (hWordOf w true) (vWordOf w true) 0).2.2.1 -
      tileAffine ge (cornerTiles (hWordOf w true) (vWordOf w true) 0).2.1 =
      ((((parentsAt w).current .even).num : ℚ) - 1, 1 - (((parentsAt w).current .even).den : ℚ)) := by
    change tileAffine (upperField f w u1 u2 κe) (stdCorners w true).2.2.1 -
      tileAffine ge (stdCorners w true).2.1 = _
    rw [hC]
    exact hpaper
  exact even_lattice_v2_of_fields w ge (upperField f w u1 u2 κe) hbottom htop hcorner hvalues

end FLatticePaper.Tiles.WeakCorrectedEvenV2
