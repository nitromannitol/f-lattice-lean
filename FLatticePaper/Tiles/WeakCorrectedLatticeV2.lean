import FLatticePaper.Tiles.GlueColumns
import FLatticePaper.Tiles.LatticeOfRespects
import FLatticePaper.Tiles.ClosedWalkHorizontal
import FLatticePaper.Tiles.GlueStringDecomp
import FLatticePaper.Tiles.AltItem3
import FLatticePaper.Tiles.AltLSides
import FLatticePaper.Tiles.StdPseudoAnchoredSets
import FLatticePaper.Tiles.WeakStepPaper
import FLatticePaper.Tiles.MixedFromCells
import FLatticePaper.Tiles.ClosedPathCycle
import FLatticePaper.Tiles.GlueRespectsStd
import FLatticePaper.Tiles.GlueRespectsAll
import FLatticePaper.Tiles.WeakCorrectedLatticeV1
import FLatticePaper.Tiles.WeakCorrectedCornersOdd
import FLatticePaper.Tiles.JointFamilyPaper
import FLatticePaper.Tiles.TileSlopeZeroPaper

/-! # Second-vector compatibility of the glued odd child -/

namespace FLatticePaper.Tiles.WeakCorrectedLatticeV2

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.Standard FLatticePaper.Tiles.StandardClause
open FLatticePaper.Tiles.SiteInduction FLatticePaper.Tiles.ChildGlue
open FLatticePaper.Tiles.SurgicalWeak (regsAt)

private theorem coordinate_bounds (a b c d tp tq tc x₂ : ℤ)
    (ha : 1 ≤ a) (hab : a + 1 ≤ b) (hc : 3 ≤ c) (hbd : 2 * b + 1 ≤ d)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1)
    (htc : tc ≤ (a + c) + (b + d) - 1)
    (hx₀ : 0 ≤ x₂) (hx₁ : x₂ ≤ 3 * (a + c) + (b + d) - 1)
    (hp : (a + c) * tp = a * tc + (a * d - b * c) * x₂)
    (hq : (a + c) * tq = c * tc - (a * d - b * c) * x₂) :
    tp ≤ a + 2 * b + 4 ∧ tq ≤ c + 2 * d + 3 := by
  have hn : 1 ≤ a + c := by omega
  have hδ₁ : a * d - b * c ≤ 1 := by rcases hdet with h | h <;> omega
  have hδ₂ : -1 ≤ a * d - b * c := by rcases hdet with h | h <;> omega
  have hδx : (a * d - b * c) * x₂ ≤ x₂ := by
    rcases hdet with h | h <;> rw [h] <;> nlinarith
  have hδnx : -(a * d - b * c) * x₂ ≤ x₂ := by
    rcases hdet with h | h <;> rw [h] <;> nlinarith
  have hDa : b + d ≤ (a + c) * (b + 1) := by
    have hm := mul_nonneg (show 0 ≤ a - 1 by omega) (show 0 ≤ b + d by omega)
    nlinarith [hm]
  have hDc : b + d ≤ (a + c) * d := by
    have hm := mul_nonneg (show 0 ≤ a + c - 2 by omega) (show 0 ≤ d by omega)
    nlinarith [hm]
  have hta := mul_le_mul_of_nonneg_left htc (show 0 ≤ a by omega)
  have htc' := mul_le_mul_of_nonneg_left htc (show 0 ≤ c by omega)
  have hp' : (a + c) * tp ≤ (a + c) * (a + 2 * b + 4) := by
    nlinarith [hp, hδx, hta, hx₁, hDa, hδ₁]
  have hq' : (a + c) * tq ≤ (a + c) * (c + 2 * d + 3) := by
    nlinarith [hq, hδnx, htc', hx₁, hDc, hδ₂]
  constructor
  · by_contra h
    have hgap : 1 ≤ tp - (a + 2 * b + 4) := by omega
    have hm := mul_nonneg (show 0 ≤ a + c - 1 by omega) (show 0 ≤ tp - (a + 2 * b + 4) by omega)
    nlinarith [hm]
  · by_contra h
    have hgap : 1 ≤ tq - (c + 2 * d + 3) := by omega
    have hm := mul_nonneg (show 0 ≤ a + c - 1 by omega) (show 0 ≤ tq - (c + 2 * d + 3) by omega)
    nlinarith [hm]

private theorem parent_separation (a b c d x₁ x₂ : ℤ)
    (ha : 1 ≤ a) (hab : a + 1 ≤ b) (hc : 3 ≤ c) (hbd : 2 * b + 1 ≤ d)
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1)
    (htc : (a + c) * x₁ - (b + d) * x₂ ≤ (a + c) + (b + d) - 1)
    (hx₀ : 0 ≤ x₂) (hx₁ : x₂ ≤ 3 * (a + c) + (b + d) - 1) :
    a * x₁ - b * x₂ < 5 * (a + b) - 1 ∧
      c * x₁ - d * x₂ < 1 + 2 * (c + d) := by
  have hp : (a + c) * (a * x₁ - b * x₂) =
      a * ((a + c) * x₁ - (b + d) * x₂) + (a * d - b * c) * x₂ := by ring
  have hq : (a + c) * (c * x₁ - d * x₂) =
      c * ((a + c) * x₁ - (b + d) * x₂) - (a * d - b * c) * x₂ := by ring
  obtain ⟨hp', hq'⟩ := coordinate_bounds a b c d _ _ _ _ ha hab hc hbd hdet htc hx₀ hx₁ hp hq
  constructor <;> omega

set_option maxHeartbeats 400000 in
/-- The copies at indices `0`, `2`, and `3` miss the odd child translated by its second lattice vector after a final `3`. -/
theorem earlier_copies_disjoint (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2)) (hlast : w.getLast? = some Digit.three)
    (j : ℕ) (hj : j = 0 ∨ j = 2 ∨ j = 3) (y : GInt)
    (hx : y - texV2 (fracOdd w) ∈ oddTile w) :
    y ∉ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) j := by
  have hw : w ≠ [] := by intro h; simp [h] at hlast
  have hp : (parentsAt w).odd = fracOdd u1 := (WeakStepAssembly.regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (WeakStepAssembly.regsAt_parents w).2 u2 (by rw [hreg])
  let a : ℤ := (fracOdd u1).num
  let b : ℤ := (fracOdd u1).den
  let c : ℤ := (fracEven u2).num
  let d : ℤ := (fracEven u2).den
  have hposp := GlueColumns.pos_odd u1
  have hposq := GlueColumns.pos_even u2
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hab : a + 1 ≤ b := by dsimp [a, b]; omega
  obtain ⟨p', q', hpden, hpnum, hqnum, hqden, _, _, _, _, _, hlast'⟩ :=
    GlueBlockBounds.last_facts w hw
  rw [hp, hq] at hlast'
  obtain ⟨hpnum', hpden', hqnum', hqden'⟩ := hlast' hlast
  have hc : 3 ≤ c := by
    have ha' : 1 ≤ (fracOdd u1).num := ha
    dsimp [c]
    omega
  have hbd : 2 * b + 1 ≤ d := by
    dsimp [b, d]
    omega
  have hpar : (c + d) % 2 = 0 := GlueColumns.par_even u2
  have hcd : c + 2 ≤ d := by
    have hpos : c < d := hposq.2
    omega
  have hdet : a * d - b * c = 1 ∨ a * d - b * c = -1 := by
    have h := (parentsAt_valid w).unit_det
    rw [hp, hq] at h
    simpa [Fraction.det, a, b, c, d, mul_comm] using h
  have hchild : fracOdd w = ⟨a + c, b + d⟩ := by
    change (parentsAt w).current .odd = _
    simp [Parents.current, Parents.combine, hp, hq, a, b, c, d]
  let x : GInt := y - texV2 (fracOdd w)
  have hx' : x ∈ oddTile w := hx
  have hxshift : x ∈ shiftS (tOddSet w) 0 := ⟨x, hx', by simp⟩
  have hwx := (GlueColumns.window_odd w 0 x hxshift).2.1
  have hbox := ClosedPathExcluded.site_box_odd w x hx'
  rw [hchild] at hwx hbox
  simp only [tCo, sub_zero] at hwx
  have hwx' : (a + c) * x.1 - (b + d) * x.2 ≤ (a + c) + (b + d) - 1 := by omega
  have hsep := parent_separation a b c d x.1 x.2 ha hab hc hbd hdet hwx' hbox.2.2.1 hbox.2.2.2
  have hPbound : ∀ off : GInt, y ∈ shiftS (tOddSet u1) off →
      1 - (b ^ 2 + 2 * b * a - a ^ 2) - 2 ≤ a * y.1 - b * y.2 → False := by
    intro off _ hy
    have heq : a * x.1 - b * x.2 = a * y.1 - b * y.2 +
        (b ^ 2 + 2 * b * a - a ^ 2) + c * (b - a) + d * (a + b) := by
      dsimp [x]
      rw [hchild]
      simp only [texV2]
      ring
    have hm₁ := mul_nonneg (show 0 ≤ c by omega) (show 0 ≤ b - a by omega)
    have hm₂ := mul_nonneg (show 0 ≤ d - 5 by omega) (show 0 ≤ a + b by omega)
    nlinarith [hsep.1, heq, hm₁, hm₂]
  have hQbound : ∀ off : GInt, y ∈ shiftS (tEvenSet u2) off →
      1 - (d ^ 2 + 2 * d * c - c ^ 2) - 2 ≤ c * y.1 - d * y.2 → False := by
    intro off _ hy
    have heq : c * x.1 - d * x.2 = c * y.1 - d * y.2 +
        (d ^ 2 + 2 * d * c - c ^ 2) + a * (d - c) + b * (c + d) := by
      dsimp [x]
      rw [hchild]
      simp only [texV2]
      ring
    have hm₁ := mul_nonneg (show 0 ≤ a - 1 by omega) (show 0 ≤ d - c by omega)
    have hm₂ := mul_nonneg (show 0 ≤ b - 2 by omega) (show 0 ≤ c + d by omega)
    nlinarith [hsep.2, heq, hm₁, hm₂]
  intro hy
  by_cases hph : phase w = 1
  · have hP := ClosedPathAssembly.oddP_of w hph
    have hQ := ClosedPathAssembly.oddQ_of w hph
    rcases hj with rfl | rfl | rfl
    · have hy' : y ∈ shiftS (tOddSet u1) 0 := by simpa [pieceSet, hP, hq] using hy
      have hwin := (GlueColumns.window_odd u1 0 y hy').1
      apply hPbound 0 hy'
      simp only [tCo, tOf, sub_zero] at hwin
      change 1 - (b ^ 2 + 2 * b * a - a ^ 2) ≤ a * y.1 - b * y.2 at hwin
      omega
    · have hy' : y ∈ shiftS (tEvenSet u2) (texV1Odd (fracOdd u1)) := by
        simpa [pieceSet, hP, hQ, hp, hq, add_assoc] using hy
      have hwin := (GlueColumns.window_even u2 _ y hy').1
      apply hQbound _ hy'
      simp only [tCo, tOf, texV1Odd, Prod.fst_sub, Prod.snd_sub] at hwin
      change 1 - (d ^ 2 + 2 * d * c - c ^ 2) ≤
        c * (y.1 - 2 * b) - d * (y.2 - 2 * a) at hwin
      rcases hdet with hdet | hdet <;> nlinarith
    · have hy' : y ∈ shiftS (tEvenSet u2) (texV1Odd (fracOdd u1) + texV1Even (fracEven u2)) := by
        simpa [pieceSet, hP, hQ, hp, hq, add_assoc] using hy
      have hwin := (GlueColumns.window_even u2 _ y hy').1
      apply hQbound _ hy'
      simp only [tCo, tOf, texV1Odd, texV1Even, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hwin
      change 1 - (d ^ 2 + 2 * d * c - c ^ 2) ≤
        c * (y.1 - (2 * b + d)) - d * (y.2 - (2 * a + c)) at hwin
      rcases hdet with hdet | hdet <;> nlinarith
  · have hP := ClosedPathAssembly.oddP_ef w hph
    have hQ := ClosedPathAssembly.oddQ_ef w hph
    rcases hj with rfl | rfl | rfl
    · have hy' : y ∈ shiftS (tOddSet u1) (texV1Even (fracEven u2) + texV1Even (fracEven u2)) := by
        simpa [pieceSet, hP, hq] using hy
      have hwin := (GlueColumns.window_odd u1 _ y hy').1
      apply hPbound _ hy'
      simp only [tCo, tOf, texV1Even, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hwin
      change 1 - (b ^ 2 + 2 * b * a - a ^ 2) ≤
        a * (y.1 - (d + d)) - b * (y.2 - (c + c)) at hwin
      rcases hdet with hdet | hdet <;> nlinarith
    · have hy' : y ∈ shiftS (tEvenSet u2) 0 := by simpa [pieceSet, hP, hQ, hp, hq] using hy
      have hwin := (GlueColumns.window_even u2 0 y hy').1
      apply hQbound 0 hy'
      simp only [tCo, tOf, sub_zero] at hwin
      change 1 - (d ^ 2 + 2 * d * c - c ^ 2) ≤ c * y.1 - d * y.2 at hwin
      omega
    · have hy' : y ∈ shiftS (tEvenSet u2) (texV1Even (fracEven u2)) := by
        simpa [pieceSet, hP, hQ, hp, hq] using hy
      have hwin := (GlueColumns.window_even u2 _ y hy').1
      apply hQbound _ hy'
      simp only [tCo, tOf, texV1Even, Prod.fst_sub, Prod.snd_sub] at hwin
      change 1 - (d ^ 2 + 2 * d * c - c ^ 2) ≤ c * (y.1 - d) - d * (y.2 - c) at hwin
      nlinarith

end FLatticePaper.Tiles.WeakCorrectedLatticeV2

namespace FLatticePaper.Tiles

open FLatticePaper.Farey FLatticePaper.Construction
open StandardClause SiteStrings

/-- A standard odd tile of denominator at least five has disjoint forward and reversed horizontal strings. -/
theorem odd_horizontal_strings_disjoint (w : Word) (hd : 5 ≤ (fracOdd w).den) :
    ∀ x ∈ placedSites (hStringAt (hWordOf w false) 0),
      x ∉ placedSites (hRevStringAt (hWordOf w false).reverse
        (lastPosOf (vRevStringAt (vWordOf w false).reverse 0))) := by
  intro x hx htop
  rw [GlueStringDecomp.lp_left_odd, zero_add] at htop
  have hbottom := GlueColumns.bot_band_odd w x hx
  have htop := GlueColumns.top_band_odd w x htop
  let n := (fracOdd w).num
  let d := (fracOdd w).den
  obtain ⟨hn, hnd⟩ := GlueColumns.pos_odd w
  change 0 < n at hn
  change n < d at hnd
  change 5 ≤ d at hd
  change -2 * n - 2 * d + 1 ≤ n * x.1 - d * x.2 at hbottom
  change n * x.1 - d * x.2 ≤ n * (d + n + 1) - d * (3 * n + d - 1) + 2 * n + 2 * d - 1 at htop
  have hwidth := mul_nonneg (show 0 ≤ d - 5 by omega) (show 0 ≤ d + n by omega)
  have hgrade := mul_nonneg (show 0 ≤ d - n by omega) hn.le
  nlinarith

end FLatticePaper.Tiles

namespace FLatticePaper.Tiles.WeakCorrectedLatticeV2

open FLatticePaper.Farey FLatticePaper.Construction
open SiteStrings Standard StandardClause OverlapStrings

/-- Both endpoints of a second-vector edge lie on the corresponding horizontal strings. -/
theorem horizontal_overlap_in_strings (w : Word) (x : Site)
    (hx : x ∈ oddTile w) (hxv : x + texV2 (fracOdd w) ∈ oddTile w) :
    x ∈ placedSites (hStringAt (hWordOf w false) 0) ∧
      x + texV2 (fracOdd w) ∈ placedSites (hRevStringAt (hWordOf w false).reverse
        (lastPosOf (vRevStringAt (vWordOf w false).reverse 0))) := by
  let v := texV2 (fracOdd w)
  let A := hStringAt (hWordOf w false) 0
  let C := hRevStringAt (hWordOf w false).reverse (1, -2)
  have hx' : x - (-v) ∈ oddTile w := by simpa [v] using hxv
  obtain ⟨hA, hC⟩ := common_in_strings_of_translate (oddTile_hcc w) (-v)
    (odd_hdisj_neg2 w) {z | z ∈ placedSites A} {z | z ∈ placedSites C}
    (fun z hz hzv => (StdPseudoAnchoredSets.mem_placedSites_iff_tileCovers A z).2
      (OverlapSides.horizontal_H2X_odd w z hz hzv))
    (fun z hz hzP => (StdPseudoAnchoredSets.mem_placedSites_iff_tileCovers C z).2
      (OverlapSides.horizontal_H2Y_odd w z hz hzP)) x hx hx'
  refine ⟨hA, ?_⟩
  have hstart : lastPosOf (vRevStringAt (vWordOf w false).reverse 0) = (1, -2) + v := by
    rw [GlueStringDecomp.lp_left_odd, zero_add, add_comm v]
  rw [hstart, hRevStringAt_add, AltItem3.mem_placedSites_map]
  change x + v - v ∈ placedSites C
  rwa [add_sub_cancel_right]

/-- Boundary respect transfers to a field with the same values on the placed string. -/
theorem respectsTiles_of_eq_on (o : Orientation) (rev : Bool) (ts : List (ZTile × Site))
    {g g' : Site → ℤ} (h : RespectsTiles o rev ts g)
    (heq : ∀ x ∈ placedSites ts, g' x = g x) : RespectsTiles o rev ts g' := by
  obtain ⟨F, hts, hf, hR⟩ := h
  refine ⟨F, hts, fun k hk x hx => ?_, hR⟩
  have hplaced := (StdPseudoAnchoredSets.mem_placedSites_iff_tileCovers ts x).2
    ((covers_iff_dom F ts hts x).1 ⟨k, hk, hx⟩)
  exact (heq x hplaced).trans (hf k hk x hx)

/-- A horizontal boundary field agreeing at every second-vector pair gives that lattice compatibility. -/
theorem lattice_v2_of_horizontal_field (w : Word) (g g' : Site → ℤ)
    (hb : RespectsTiles .horizontal false (hStringAt (hWordOf w false) 0) g')
    (ht : RespectsTiles .horizontal true (hRevStringAt (hWordOf w false).reverse
      (lastPosOf (vRevStringAt (vWordOf w false).reverse 0))) g')
    (hcorner : tileAffine g' (cornerTiles (hWordOf w false) (vWordOf w false) 0).2.2.1 -
      tileAffine g' (cornerTiles (hWordOf w false) (vWordOf w false) 0).2.1 =
      ((((parentsAt w).current .odd).num : ℚ) - 1, 1 - (((parentsAt w).current .odd).den : ℚ)))
    (hmatch : ∀ x ∈ oddTile w, x + texV2 (fracOdd w) ∈ oddTile w →
      g' x = g x ∧ g' (x + texV2 (fracOdd w)) = g (x + texV2 (fracOdd w))) :
    JointFamily.LatticeSelfCompatible (⟨oddTile w, g⟩ : PartialOdometer) (texV2 (fracOdd w))
      (offsetA (fracOdd w).num (fracOdd w).den true) := by
  obtain ⟨κ, hκ⟩ := horizontal_kappa_of_strings w g' hb ht hcorner
    (OverlapSides.horizontal_H2X_odd w) (OverlapSides.horizontal_H2Y_odd w)
  refine ⟨-κ, fun x hx hxv => ?_⟩
  change x ∈ oddTile w at hx
  change x + texV2 (fracOdd w) ∈ oddTile w at hxv
  have h := hκ x (Finset.mem_coe.2 hx) (by rw [sub_neg_eq_add]; exact Finset.mem_coe.2 hxv)
  obtain ⟨h₁, h₂⟩ := hmatch x hx hxv
  rw [sub_neg_eq_add, h₁, h₂] at h
  simp only [dotS, offsetA]
  linarith

/-- Separate horizontal fields give the second-vector difference for the weak child when the upper field
has the weak values on the last reversed tile and the translated overlap. -/
theorem lattice_v2_of_split_strings (w : Word) (go top : Site → ℤ) (hd : 5 ≤ (fracOdd w).den)
    (hb : RespectsTiles .horizontal false (hStringAt (hWordOf w false) 0) go)
    (ht : RespectsTiles .horizontal true (hRevStringAt (hWordOf w false).reverse
      (lastPosOf (vRevStringAt (vWordOf w false).reverse 0))) top)
    (hcorner : tileAffine go (cornerTiles (hWordOf w false) (vWordOf w false) 0).2.2.1 -
      tileAffine go (cornerTiles (hWordOf w false) (vWordOf w false) 0).2.1 =
      ((((parentsAt w).current .odd).num : ℚ) - 1, 1 - (((parentsAt w).current .odd).den : ℚ)))
    (hCval : ∀ x ∈ placedSites [(cornerTiles (hWordOf w false) (vWordOf w false) 0).2.2.1],
      top x = go x)
    (hOverlap : ∀ y ∈ placedSites (hRevStringAt (hWordOf w false).reverse
      (lastPosOf (vRevStringAt (vWordOf w false).reverse 0))),
      y - texV2 (fracOdd w) ∈ oddTile w → top y = go y) :
    JointFamily.LatticeSelfCompatible (⟨oddTile w, go⟩ : PartialOdometer) (texV2 (fracOdd w))
      (offsetA (fracOdd w).num (fracOdd w).den true) := by
  classical
  let bottom := hStringAt (hWordOf w false) 0
  let reverse := hRevStringAt (hWordOf w false).reverse (lastPosOf (vRevStringAt (vWordOf w false).reverse 0))
  let B := (cornerTiles (hWordOf w false) (vWordOf w false) 0).2.1
  let C := (cornerTiles (hWordOf w false) (vWordOf w false) 0).2.2.1
  let g := fun x : Site => if x ∈ placedSites reverse then top x else go x
  have hbottom : ∀ x ∈ placedSites bottom, g x = go x := by
    intro x hx
    exact if_neg (odd_horizontal_strings_disjoint w hd x hx)
  have hreverse : ∀ x ∈ placedSites reverse, g x = top x := by
    intro x hx
    exact if_pos hx
  have hn := GlueStringDecomp.hWord_ne w false
  have hB : B ∈ bottom :=
    AltLSides.getLastD_mem' _ _ (GlueStringDecomp.hStringAt_ne _ _ hn)
  have hC : C ∈ reverse :=
    AltLSides.getLastD_mem' _ _ (GlueStringDecomp.hRevStringAt_ne _ _ (by simpa using hn))
  have hsubset {ts : List (ZTile × Site)} {t : ZTile × Site} (hts : t ∈ ts) {x : Site}
      (hx : x ∈ placedSites [t]) : x ∈ placedSites ts := by
    unfold placedSites at *
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
    exact List.mem_flatMap.mpr ⟨t, hts, hx⟩
  have hBa : tileAffine g B = tileAffine go B := by
    unfold tileAffine
    rw [slopeOf_congr g go _ (fun x hx => hbottom x (hsubset hB hx))]
  have hCa : tileAffine g C = tileAffine go C := by
    unfold tileAffine
    rw [slopeOf_congr g go _ (fun x hx => (hreverse x (hsubset hC hx)).trans (hCval x hx))]
  refine lattice_v2_of_horizontal_field w go g
    (respectsTiles_of_eq_on _ _ _ hb hbottom) (respectsTiles_of_eq_on _ _ _ ht hreverse) ?_ ?_
  · change tileAffine g C - tileAffine g B = _
    rwa [hCa, hBa]
  · intro x hx hxv
    have ⟨hA, htop⟩ := horizontal_overlap_in_strings w x hx hxv
    exact ⟨hbottom x hA, (hreverse _ htop).trans (hOverlap _ htop (by rwa [add_sub_cancel_right]))⟩

end FLatticePaper.Tiles.WeakCorrectedLatticeV2

namespace FLatticePaper.Tiles.WeakCorrectedLatticeV2

open FLatticePaper.Farey FLatticePaper.Construction
open Standard SurgicalWeak SiteInduction ChildGlue

/-- The three upper copies of a weak odd child can be glued on their full placed domains. -/
theorem odd_upper_copies_glue (w u1 u2 : Word) (hw : ¬ IsBase w) (hreg : regsAt w = (some u1, some u2))
    (values : ℕ → Site → ℤ) (hm : MarksAgreeOdd w u1 u2 values)
    (hd : DoubledAgreeOdd w u1 u2 (dblOdd w) values) :
    ∃ top : Site → ℤ, ∀ i : ℕ, (i = 1 ∨ i = 4 ∨ i = 5) →
      ∀ y ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) i, top y = values i y := by
  let D := pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2)
  let M := pieceSet (oddP w) (oddQ w) (marksOdd u1) (marksEven u2)
  let K := fun i : ℕ => {y : Site | (i = 1 ∨ i = 4 ∨ i = 5) ∧ y ∈ D i}
  have hP := (WeakStepPaper.regsAt_tiles w).1 u1 (by rw [hreg])
  have hQ := (WeakStepPaper.regsAt_tiles w).2.2.1 u2 (by rw [hreg])
  have hmix := copies_mixed (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) (marksOdd u1) (marksEven u2)
      (MixedFromCells.mixedOdd_all w hw u1 u2 hP hQ)
  have h45 : ∀ y ∈ D 4, y ∈ D 5 → values 4 y = values 5 y := by
    exact hd 4 5
      (by norm_num [ClosedPathCycle.oddP_length, ClosedPathCycle.oddQ_length])
      (by norm_num [ClosedPathCycle.oddP_length, ClosedPathCycle.oddQ_length])
      (by decide) (by simp [pieceFlag, ClosedPathCycle.oddP_length]) (by simp [dblOdd, ClosedPathCycle.oddP_length])
  obtain ⟨top, htop⟩ := glue_sets ((oddP w).length + (oddQ w).length) K D M (pieceFlag (oddP w)) values
    (fun _ _ hy => hy.2) hmix hm (by
      intro i j _ _ hne hflag y hi hj
      have hpair : (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) := by
        rcases hi.1 with rfl | rfl | rfl <;> rcases hj.1 with rfl | rfl | rfl <;>
          simp [pieceFlag, ClosedPathCycle.oddP_length] at hne hflag ⊢
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h45 y hi.2 hj.2
      · exact (h45 y hj.2 hi.2).symm)
  refine ⟨top, ?_⟩
  intro i hi y hy
  have hil : i < (oddP w).length + (oddQ w).length := by
    rw [ClosedPathCycle.oddP_length, ClosedPathCycle.oddQ_length]
    omega
  exact htop i hil y ⟨hi, hy⟩

open FLatticePaper.Tiles FLatticePaper.Tiles.GlueRegister FLatticePaper.Tiles.GlueRespectsStd
open FLatticePaper.Tiles.GlueRespectsAll
open FLatticePaper.Tiles.SiteStrings (hWordOf vWordOf)
open FLatticePaper.Tiles.StandardClause (fracOdd fracEven)
open FLatticePaper.Tiles.SurgicalWeak (RespectsAnchored)
open FLatticePaper.Tiles.ClosedPathAssembly (placedOdd affOdd)

/-- The upper copies of a glued odd child carry its reverse horizontal string. -/
theorem odd_upper_respects_of_agreement (w u1 u2 : Word) (hw : ¬ IsBase w)
    (hreg : regsAt w = (some u1, some u2)) (oP oQ : GInt → ℤ)
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) oP)
    (βP : ℤ) (hNP : ∀ x ∈ tileShape ZTile.one, oP x = zTileOdo ZTile.one x + βP)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) oQ)
    (βQ : ℤ) (hNQ : ∀ x ∈ tileShape ZTile.one, oQ x = zTileOdo ZTile.one x + βQ)
    (κ : ℕ → ℤ)
    (hm : MarksAgreeOdd w u1 u2 (fun i x => placedOdd w oP oQ 0 i x + κ i))
    (hd : DoubledAgreeOdd w u1 u2 (dblOdd w) (fun i x => placedOdd w oP oQ 0 i x + κ i)) :
    ∃ top : GInt → ℤ,
      (∀ i : ℕ, (i = 1 ∨ i = 4 ∨ i = 5) →
        ∀ x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) i,
          top x = placedOdd w oP oQ 0 i x + κ i) ∧
      RespectsTiles .horizontal true
        (hRevStringAt (hWordOf w false).reverse (lastPosOf (vRevStringAt (vWordOf w false).reverse 0))) top ∧
      ∀ y ∈ placedSites (hRevStringAt (hWordOf w false).reverse
          (lastPosOf (vRevStringAt (vWordOf w false).reverse 0))),
        ∃ i : ℕ, (i = 1 ∨ i = 4 ∨ i = 5) ∧
          y ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) i := by
  obtain ⟨top, htop⟩ := odd_upper_copies_glue w u1 u2 hw hreg _ hm hd
  refine ⟨top, htop, ?_⟩
  have hp : (parentsAt w).odd = fracOdd u1 := (WeakStepAssembly.regsAt_parents w).1 u1 (by rw [hreg])
  have hq : (parentsAt w).even = fracEven u2 := (WeakStepAssembly.regsAt_parents w).2 u2 (by rw [hreg])
  have RP := regData_odd u1 _ oP hRP βP hNP
  have RQ := regData_even u2 _ oQ hRQ βQ hNQ
  have hInP : ∀ y ∈ placedSites (fourStrings (hWordOf u1 false) (vWordOf u1 false)), y ∈ (↑(oddTile u1) : Set GInt) := hRP.1
  have hInQ : ∀ y ∈ placedSites (fourStrings (hWordOf u2 true) (vWordOf u2 true)), y ∈ (↑(evenTile u2) : Set GInt) := hRQ.1
  by_cases hph : phase w = 1
  · have hP := ClosedPathAssembly.oddP_of w hph
    have hQ := ClosedPathAssembly.oddQ_of w hph
    have pc1 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 1 = shiftS (tOddSet u1) (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2)) := by
      simp [pieceSet, hP, hq, add_assoc]
    have pc4 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 4 = shiftS (tEvenSet u2) (texV2 (fracOdd u1)) := by
      simp [pieceSet, hP, hQ, hp, hq, add_assoc]
    have pc5 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 5 = shiftS (tEvenSet u2) (texV2 (fracOdd u1) + texV1Even (fracEven u2)) := by
      simp [pieceSet, hP, hQ, hp, hq, add_assoc]
    have m4t : ∀ x ∈ placedSites (hRevStringAt (hWordOf u2 true).reverse (texV2 (fracOdd u1) + (texV2 (fracEven u2) + (1, -2)))), x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 4 := by
      intro x hx
      rw [pc4]
      exact mem_copy (Standard.evenTile u2) _ _ (in_top (hWordOf u2 true) (vWordOf u2 true) _ hInQ) (texV2 (fracOdd u1)) (by rw [GlueChain.hRevStringAt_shift, RQ.pY, add_comm (texV2 (fracEven u2) + (1, -2)) (texV2 (fracOdd u1))]) x hx
    have m5t : ∀ x ∈ placedSites (hRevStringAt (hWordOf u2 true).reverse (texV2 (fracOdd u1) + texV1Even (fracEven u2) + (texV2 (fracEven u2) + (1, -2)))), x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 5 := by
      intro x hx
      rw [pc5]
      exact mem_copy (Standard.evenTile u2) _ _ (in_top (hWordOf u2 true) (vWordOf u2 true) _ hInQ) (texV2 (fracOdd u1) + texV1Even (fracEven u2)) (by rw [GlueChain.hRevStringAt_shift, RQ.pY, add_comm (texV2 (fracEven u2) + (1, -2)) (texV2 (fracOdd u1) + texV1Even (fracEven u2))]) x hx
    have m1t : ∀ x ∈ placedSites (hRevStringAt (hWordOf u1 false).reverse (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2) + (texV2 (fracOdd u1) + (1, -2)))), x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 1 := by
      intro x hx
      rw [pc1]
      exact mem_copy (Standard.oddTile u1) _ _ (in_top (hWordOf u1 false) (vWordOf u1 false) _ hInP) (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2)) (by rw [GlueChain.hRevStringAt_shift, RP.pY, add_comm (texV2 (fracOdd u1) + (1, -2)) (texV1Even (fracEven u2) + texV1Even (fracEven u2) + texV2 (fracEven u2))]) x hx
    constructor
    · apply odd_of_top_respects w u1 u2 hreg hph _ _ oP oQ hRP βP hNP hRQ βQ hNQ top κ
      · intro x hx
        rw [htop 4 (by simp) x (m4t x hx)]
        simp [placedOdd, pl, ClosedPathSum.dot2, affOdd, hQ, hp, hq]; ring
      · intro x hx
        rw [htop 5 (by simp) x (m5t x hx)]
        simp [placedOdd, pl, ClosedPathSum.dot2, affOdd, hQ, hp, hq]; ring
      · intro x hx
        rw [htop 1 (by simp) x (m1t x hx)]
        simp [placedOdd, pl, ClosedPathSum.dot2, affOdd, hP, hq]; ring
    · intro y hy
      have hdecomp := (GlueStringDecomp.odd_of w u1 u2 hreg hph).2.2.2
      rw [hdecomp] at hy
      simp only [ps_append, List.mem_append, or_assoc] at hy
      rcases hy with hfirst | hsecond | hthird
      · exact ⟨4, by simp, m4t y hfirst⟩
      · exact ⟨5, by simp, m5t y hsecond⟩
      · exact ⟨1, by simp, m1t y hthird⟩
  · have hP := ClosedPathAssembly.oddP_ef w hph
    have hQ := ClosedPathAssembly.oddQ_ef w hph
    have pc1 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 1 = shiftS (tOddSet u1) (texV2 (fracEven u2)) := by
      simp [pieceSet, hP, hq]
    have pc4 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 4 = shiftS (tEvenSet u2) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1)) := by
      simp [pieceSet, hP, hQ, hp, hq, add_assoc]
    have pc5 : pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 5 = shiftS (tEvenSet u2) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2)) := by
      simp [pieceSet, hP, hQ, hp, hq, add_assoc]
    have m1t : ∀ x ∈ placedSites (hRevStringAt (hWordOf u1 false).reverse (texV2 (fracEven u2) + (texV2 (fracOdd u1) + (1, -2)))), x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 1 := by
      intro x hx
      rw [pc1]
      exact mem_copy (Standard.oddTile u1) _ _ (in_top (hWordOf u1 false) (vWordOf u1 false) _ hInP) (texV2 (fracEven u2)) (by rw [GlueChain.hRevStringAt_shift, RP.pY, add_comm (texV2 (fracOdd u1) + (1, -2)) (texV2 (fracEven u2))]) x hx
    have m4t : ∀ x ∈ placedSites (hRevStringAt (hWordOf u2 true).reverse (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + (texV2 (fracEven u2) + (1, -2)))), x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 4 := by
      intro x hx
      rw [pc4]
      exact mem_copy (Standard.evenTile u2) _ _ (in_top (hWordOf u2 true) (vWordOf u2 true) _ hInQ) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1)) (by rw [GlueChain.hRevStringAt_shift, RQ.pY, add_comm (texV2 (fracEven u2) + (1, -2)) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1))]) x hx
    have m5t : ∀ x ∈ placedSites (hRevStringAt (hWordOf u2 true).reverse (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2) + (texV2 (fracEven u2) + (1, -2)))), x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) 5 := by
      intro x hx
      rw [pc5]
      exact mem_copy (Standard.evenTile u2) _ _ (in_top (hWordOf u2 true) (vWordOf u2 true) _ hInQ) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2)) (by rw [GlueChain.hRevStringAt_shift, RQ.pY, add_comm (texV2 (fracEven u2) + (1, -2)) (texV1Odd (fracOdd u1) + texV2 (fracOdd u1) + texV1Even (fracEven u2))]) x hx
    constructor
    · apply odd_ef_top_respects w u1 u2 hreg hph _ _ oP oQ hRP βP hNP hRQ βQ hNQ top κ
      · intro x hx
        rw [htop 1 (by simp) x (m1t x hx)]
        simp [placedOdd, pl, ClosedPathSum.dot2, affOdd, hP, hq]; ring
      · intro x hx
        rw [htop 4 (by simp) x (m4t x hx)]
        simp [placedOdd, pl, ClosedPathSum.dot2, affOdd, hQ, hp, hq]; ring
      · intro x hx
        rw [htop 5 (by simp) x (m5t x hx)]
        simp [placedOdd, pl, ClosedPathSum.dot2, affOdd, hQ, hp, hq]; ring
    · intro y hy
      have hdecomp := (GlueStringDecomp.odd_ef w u1 u2 hreg hph).2.2.2
      rw [hdecomp] at hy
      simp only [ps_append, List.mem_append, or_assoc] at hy
      rcases hy with hfirst | hsecond | hthird
      · exact ⟨1, by simp, m1t y hfirst⟩
      · exact ⟨4, by simp, m4t y hsecond⟩
      · exact ⟨5, by simp, m5t y hthird⟩

/-- The reverse string field for the actual placed values of `GluedChildren`. -/
theorem odd_upper_respects_of_glued_children (f : Word → JointFamily.JSlice) (w u1 u2 : Word)
    (hw : ¬ IsBase w) (hreg : regsAt w = (some u1, some u2))
    (κo κe : ℕ → ℤ) (go ge : Site → ℤ)
    (hglue : WeakStepAssembly.GluedChildren f w u1 u2 κo κe go ge)
    (hRP : RespectsAnchored (oddTile u1) (hWordOf u1 false) (vWordOf u1 false) (f u1).tOdd.val)
    (βP : ℤ) (hNP : ∀ x ∈ tileShape ZTile.one, (f u1).tOdd.val x = zTileOdo ZTile.one x + βP)
    (hRQ : RespectsAnchored (evenTile u2) (hWordOf u2 true) (vWordOf u2 true) (f u2).tEven.val)
    (βQ : ℤ) (hNQ : ∀ x ∈ tileShape ZTile.one, (f u2).tEven.val x = zTileOdo ZTile.one x + βQ) :
    ∃ top : GInt → ℤ,
      (∀ i : ℕ, (i = 1 ∨ i = 4 ∨ i = 5) →
        ∀ x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) i,
          top x = placedOdd w (f u1).tOdd.val (f u2).tEven.val 0 i x + κo i) ∧
      RespectsTiles .horizontal true
        (hRevStringAt (hWordOf w false).reverse (lastPosOf (vRevStringAt (vWordOf w false).reverse 0))) top ∧
      ∀ y ∈ placedSites (hRevStringAt (hWordOf w false).reverse
          (lastPosOf (vRevStringAt (vWordOf w false).reverse 0))),
        ∃ i : ℕ, (i = 1 ∨ i = 4 ∨ i = 5) ∧
          y ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) i := by
  exact odd_upper_respects_of_agreement w u1 u2 hw hreg (f u1).tOdd.val (f u2).tEven.val
    hRP βP hNP hRQ βQ hNQ κo hglue.1 hglue.2.1

/-- The reverse string field obtained from the shorter members of a joint family. -/
theorem odd_upper_respects_of_goodBelow (D : JointFamily.JointData) (hS : D.S = WeakStepPaper.paperS)
    (hsl : WeakStepAssembly.TileSlopeZero D) (f : Word → JointFamily.JSlice) (w u1 u2 : Word)
    (hgood : JointInduction.GoodBelow D f w.length) (hw : ¬ IsBase w)
    (hreg : regsAt w = (some u1, some u2))
    (κo κe : ℕ → ℤ) (go ge : Site → ℤ)
    (hglue : WeakStepAssembly.GluedChildren f w u1 u2 κo κe go ge) :
    ∃ top : GInt → ℤ,
      (∀ i : ℕ, (i = 1 ∨ i = 4 ∨ i = 5) →
        ∀ x ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) i,
          top x = placedOdd w (f u1).tOdd.val (f u2).tEven.val 0 i x + κo i) ∧
      RespectsTiles .horizontal true
        (hRevStringAt (hWordOf w false).reverse (lastPosOf (vRevStringAt (vWordOf w false).reverse 0))) top ∧
      ∀ y ∈ placedSites (hRevStringAt (hWordOf w false).reverse
          (lastPosOf (vRevStringAt (vWordOf w false).reverse 0))),
        ∃ i : ℕ, (i = 1 ∨ i = 4 ∨ i = 5) ∧
          y ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) i := by
  have hl1 : u1.length < w.length := JointInduction.regsAt_lt w u1 (Or.inl (by rw [hreg]))
  have hl2 : u2.length < w.length := JointInduction.regsAt_lt w u2 (Or.inr (by rw [hreg]))
  obtain ⟨hS1, -⟩ := hgood u1 hl1
  obtain ⟨hS2, -⟩ := hgood u2 hl2
  have hdO : (f u1).tOdd.dom = oddTile u1 := by
    rw [(WeakStepAssembly.slice_domains D f u1 hS1).1, hS]
    rfl
  have hdE : (f u2).tEven.dom = evenTile u2 := by
    rw [(WeakStepAssembly.slice_domains D f u2 hS2).2, hS]
    rfl
  have hRP := (WeakStepAssembly.slice_respects D f u1 hS1).1
  have hRQ := (WeakStepAssembly.slice_respects D f u2 hS2).2
  rw [hdO] at hRP
  rw [hdE] at hRQ
  obtain ⟨⟨βP, hNP⟩, -⟩ := hsl f w.length hgood u1 hl1
  obtain ⟨-, ⟨βQ, hNQ⟩⟩ := hsl f w.length hgood u2 hl2
  exact odd_upper_respects_of_glued_children f w u1 u2 hw hreg κo κe go ge hglue
    hRP βP (normal_of _ _ hNP) hRQ βQ (normal_of _ _ hNQ)

end FLatticePaper.Tiles.WeakCorrectedLatticeV2

namespace FLatticePaper.Tiles.WeakCorrectedLatticeV2

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard SurgicalWeak SiteInduction ChildGlue SiteStrings StandardClause

/-- An upper copy containing a second-vector overlap site retains that site. -/
theorem upper_kept_on_second_overlap (w u1 u2 : Word)
    (hreg : regsAt w = (some u1, some u2)) (hlast : w.getLast? = some Digit.three)
    (i : ℕ) (hi : i = 1 ∨ i = 4 ∨ i = 5) (y : Site)
    (hx : y - texV2 (fracOdd w) ∈ oddTile w)
    (hy : y ∈ pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2) i) :
    y ∈ keptSet (pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2)) (pieceFlag (oddP w)) (dblOdd w) i := by
  refine ⟨hy, ?_⟩
  rintro ⟨j, hj, hflag, hnd, hyj⟩
  have hear : j = 0 ∨ j = 2 ∨ j = 3 := by
    rcases hi with rfl | rfl | rfl <;> interval_cases j <;>
      simp [pieceFlag, dblOdd, ClosedPathCycle.oddP_length] at hflag hnd ⊢
  exact earlier_copies_disjoint w u1 u2 hreg hlast j hear y hx hyj

/-- The actual odd kept-part glue after a final three is compatible along the second lattice vector. -/
theorem odd_lattice_v2_paper (f : Word → JointFamily.JSlice) (w u1 u2 : Word)
    (hgood : JointInduction.GoodBelow JointFamilyPaper.paperJointData f w.length)
    (hc : JointFamily.CorrectedAfterThree w) (hreg : regsAt w = (some u1, some u2))
    (κo κe : ℕ → ℤ) (go ge : Site → ℤ) (hglue : WeakStepAssembly.GluedChildren f w u1 u2 κo κe go ge) :
    JointFamily.LatticeSelfCompatible (⟨oddTile w, go⟩ : PartialOdometer) (texV2 (fracOdd w))
      (offsetA (fracOdd w).num (fracOdd w).den true) := by
  let D := JointFamilyPaper.paperJointData
  have hsl : WeakStepAssembly.TileSlopeZero D :=
    TileSlopeZeroPaper.tileSlopeZero_paper D JointFamilyPaper.paper_S JointFamilyPaper.paper_altBase
  obtain ⟨top, hvalues, htop, hcover⟩ := odd_upper_respects_of_goodBelow D JointFamilyPaper.paper_S hsl
    f w u1 u2 hgood hc.1 hreg κo κe go ge hglue
  have hbot := WeakCorrectedLatticeV1.odd_bottom_paper f w u1 u2 hgood hreg κo κe go ge hglue
  have hcorner := (WeakCorrectedCornersOdd.corner_affine_paper f w u1 u2 hgood hreg κo κe go ge hglue).2.2
  have hp := (WeakStepAssembly.regsAt_parents w).1 u1 (by rw [hreg])
  have hq := (WeakStepAssembly.regsAt_parents w).2 u2 (by rw [hreg])
  have hw : w ≠ [] := by intro he; have hlast := hc.2; simp [he] at hlast
  obtain ⟨p', q', _, _, hqnum', hqden', _, _, _, _, _, hpar⟩ := GlueBlockBounds.last_facts w hw
  obtain ⟨-, hpden, -, hqden⟩ := hpar hc.2
  have hd : 5 ≤ (fracOdd w).den := by
    have hdp := GlueColumns.pos_odd u1
    have hpden_min : 2 ≤ (fracOdd u1).den := by omega
    have hqden_min : 1 ≤ q'.den := by omega
    rw [hp] at hpden
    rw [hq] at hqden
    simp only [fracOdd, Parents.current, Parents.combine, one_mul]
    rw [hp, hq]
    omega
  have hsame (i : ℕ) (hi : i = 1 ∨ i = 4 ∨ i = 5) (y : Site)
      (hy : y ∈ keptSet (pieceSet (oddP w) (oddQ w) (tOddSet u1) (tEvenSet u2))
        (pieceFlag (oddP w)) (dblOdd w) i) : top y = go y := by
    have hil : i < (oddP w).length + (oddQ w).length := by
      rw [ClosedPathCycle.oddP_length, ClosedPathCycle.oddQ_length]
      omega
    exact (hvalues i hi y hy.1).trans (hglue.2.2.1 i hil y hy).symm
  have hl1 : u1.length < w.length := JointInduction.regsAt_lt w u1 (Or.inl (by rw [hreg]))
  have hl2 : u2.length < w.length := JointInduction.regsAt_lt w u2 (Or.inr (by rw [hreg]))
  have hRP := (WeakStepAssembly.slice_respects D f u1 (hgood u1 hl1).1).1
  have hRQ := (WeakStepAssembly.slice_respects D f u2 (hgood u2 hl2).1).2
  have hdO : (f u1).tOdd.dom = oddTile u1 := by
    rw [(WeakStepAssembly.slice_domains D f u1 (hgood u1 hl1).1).1, JointFamilyPaper.paper_S]
    rfl
  have hdE : (f u2).tEven.dom = evenTile u2 := by
    rw [(WeakStepAssembly.slice_domains D f u2 (hgood u2 hl2).1).2, JointFamilyPaper.paper_S]
    rfl
  rw [hdO] at hRP
  rw [hdE] at hRQ
  refine lattice_v2_of_split_strings w go top hd hbot htop hcorner ?_ ?_
  · intro x hx
    by_cases hph : phase w = 1
    · exact hsame 1 (by simp) x
        ((WeakCorrectedCornersOdd.reverse_corners_kept_odd w u1 u2 hreg hph _ _ hRP hRQ).1 x hx)
    · exact hsame 5 (by simp) x
        ((WeakCorrectedCornersOdd.reverse_corners_kept_even w u1 u2 hreg hph _ _ hRP hRQ).1 x hx)
  · intro y hy hx
    obtain ⟨i, hi, hiy⟩ := hcover y hy
    exact hsame i hi y (upper_kept_on_second_overlap w u1 u2 hreg hc.2 i hi y hx hiy)

end FLatticePaper.Tiles.WeakCorrectedLatticeV2
