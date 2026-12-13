import FLatticePaper.Tiles.LOppAltZeroEntryFourDonorSupport
import FLatticePaper.Tiles.LOppAltZeroProjection
import FLatticePaper.Tiles.LOppAltZeroSecondRowOne

/-! # First-period overlap tests for determinant bands

For an even period, the signed first-period overlap is equivalent to a
single transverse determinant inequality. -/

namespace FLatticePaper.Tiles.LOppAltZeroFirstPeriodBands

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open TileStepAssembly
open Standard StandardClause JointFamily JointInduction SurgicalWeak SurgicalDict CorrectedCellsBands LCorrecProps
open LOppAltZeroEntryFourDonorSupport

/-- On a band, membership after adding the first axis is equivalent to the
upper transverse inequality with one area subtracted. -/
theorem band_add_first_iff (a b z : Site) (ha : EvenSite a)
    (harea : 0 ≤ CorrectedCellsBands.cross a b) (hz : Band a b 0 0 z) :
    Band a b 0 0 (z + a) ↔
      CorrectedCellsBands.cross z b ≤
        (allowances a b (oddSite z)).2.2.2 - CorrectedCellsBands.cross a b := by
  have hp : oddSite (z + a) = oddSite z := by
    have he : ((z + a).1 + (z + a).2) % 2 = (z.1 + z.2) % 2 := by
      simp only [Prod.fst_add, Prod.snd_add]
      unfold EvenSite at ha
      omega
    simp only [oddSite, he]
  have hh : CorrectedCellsBands.cross a (z + a) = CorrectedCellsBands.cross a z := by
    simp [CorrectedCellsBands.cross]
    all_goals ring
  have hv : CorrectedCellsBands.cross (z + a) b =
      CorrectedCellsBands.cross z b + CorrectedCellsBands.cross a b := by
    simp [CorrectedCellsBands.cross]
    all_goals ring
  simp only [Band, Nat.cast_zero, zero_mul, add_zero, hp, hh, hv] at hz ⊢
  omega

/-- On a band, membership after subtracting the first axis is equivalent
to the lower transverse inequality with one area added. -/
theorem band_sub_first_iff (a b z : Site) (ha : EvenSite a)
    (harea : 0 ≤ CorrectedCellsBands.cross a b) (hz : Band a b 0 0 z) :
    Band a b 0 0 (z - a) ↔
      (allowances a b (oddSite z)).2.2.1 + CorrectedCellsBands.cross a b ≤
        CorrectedCellsBands.cross z b := by
  have hp : oddSite (z - a) = oddSite z := by
    have he : ((z - a).1 + (z - a).2) % 2 = (z.1 + z.2) % 2 := by
      simp only [Prod.fst_sub, Prod.snd_sub]
      unfold EvenSite at ha
      omega
    simp only [oddSite, he]
  have hh : CorrectedCellsBands.cross a (z - a) = CorrectedCellsBands.cross a z := by
    simp [CorrectedCellsBands.cross]
    all_goals ring
  have hv : CorrectedCellsBands.cross (z - a) b =
      CorrectedCellsBands.cross z b - CorrectedCellsBands.cross a b := by
    simp [CorrectedCellsBands.cross]
    all_goals ring
  simp only [Band, Nat.cast_zero, zero_mul, add_zero, hp, hh, hv] at hz ⊢
  omega

/-- At an exit by one, the phase-selected first-period overlap of the
actual even register is exactly one transverse determinant inequality. -/
theorem even_register_signed_period_iff (v : Word) (z : Site) (hz : z ∈ evenTile v) :
    let u := v ++ [Digit.one]
    let a := texV1Even (fracEven v)
    let b := texV2 (fracEven v)
    let cost := allowances a b (oddSite z)
    (if W1Odd u then z - vQ1 u ∈ evenTile v else z + vQ1 u ∈ evenTile v) ↔
      (if W1Odd u then cost.2.2.1 + CorrectedCellsBands.cross a b ≤ CorrectedCellsBands.cross z b
      else CorrectedCellsBands.cross z b ≤ cost.2.2.2 - CorrectedCellsBands.cross a b) := by
  let u := v ++ [Digit.one]
  let a := texV1Even (fracEven v)
  let b := texV2 (fracEven v)
  have hr : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have he : (parentsAt u).even = fracEven v := (WeakStepAssembly.regsAt_parents u).2 v (by rw [hr])
  have ha : vQ1 u = a := by simp [vQ1, a, he]
  have hpar : EvenSite a := by
    have hp := SiteHullEven.curE_even v
    change ((fracEven v).num + (fracEven v).den) % 2 = 0 at hp
    simp only [EvenSite, a, texV1Even]
    omega
  have harea : 0 ≤ CorrectedCellsBands.cross a b := (LOppAltZeroProjection.even_axes_cross_pos v).le
  have hband : Band a b 0 0 z := (CorrectedCellsBands.even_band v z).1 hz
  let cost := allowances a b (oddSite z)
  change (if W1Odd u then z - vQ1 u ∈ evenTile v else z + vQ1 u ∈ evenTile v) ↔
    (if W1Odd u then cost.2.2.1 + cross a b ≤ cross z b else cross z b ≤ cost.2.2.2 - cross a b)
  cases h : W1Odd u
  · simp only [Bool.false_eq_true, if_false, ha, CorrectedCellsBands.even_band]
    exact band_add_first_iff a b z hpar harea hband
  · simp only [if_true, ha, CorrectedCellsBands.even_band]
    exact band_sub_first_iff a b z hpar harea hband

/-- The same exact first-period test in the placed entry-4 coordinates. -/
theorem physical_row_signed_period_iff (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (z : Site)
    (hz : z ∈ (LOppAltZeroStemHeadFrame.physicalRow f v).placed) :
    let u := v ++ [Digit.one]
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let r := z - Q.off
    let a := texV1Even (fracEven v)
    let b := texV2 (fracEven v)
    let cost := allowances a b (oddSite r)
    (if W1Odd u then z - vQ1 u ∈ Q.placed else z + vQ1 u ∈ Q.placed) ↔
      (if W1Odd u then cost.2.2.1 + CorrectedCellsBands.cross a b ≤ CorrectedCellsBands.cross r b
      else CorrectedCellsBands.cross r b ≤ cost.2.2.2 - CorrectedCellsBands.cross a b) := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let Q := LOppAltZeroStemHeadFrame.physicalRow f v
  let r := z - Q.off
  let a := texV1Even (fracEven v)
  let b := texV2 (fracEven v)
  let cost := allowances a b (oddSite r)
  have hvlen : v.length < w.length := by simp [u, w]
  have he : (f v).tEven.dom = evenTile v := CorrectedLQFam.tEven_dom D hS f v (hg v hvlen).1
  have hr : r ∈ evenTile v := by
    have h := JointRot.mem_placed.mp hz
    change r ∈ (f v).tEven.dom at h
    rwa [he] at h
  have h := even_register_signed_period_iff v r hr
  change (if W1Odd u then r - vQ1 u ∈ evenTile v else r + vQ1 u ∈ evenTile v) ↔
    (if W1Odd u then cost.2.2.1 + cross a b ≤ cross r b else cross r b ≤ cost.2.2.2 - cross a b) at h
  change (if W1Odd u then z - vQ1 u ∈ Q.placed else z + vQ1 u ∈ Q.placed) ↔
    (if W1Odd u then cost.2.2.1 + cross a b ≤ cross r b else cross r b ≤ cost.2.2.2 - cross a b)
  cases hp : W1Odd u
  · simp only [hp, Bool.false_eq_true, if_false] at h ⊢
    rw [JointRot.mem_placed]
    change z + vQ1 u - Q.off ∈ (f v).tEven.dom ↔ _
    rw [he]
    have eq : z + vQ1 u - Q.off = r + vQ1 u := by dsimp [r]; abel
    rw [eq]
    exact h
  · simp only [hp, if_true] at h ⊢
    rw [JointRot.mem_placed]
    change z - vQ1 u - Q.off ∈ (f v).tEven.dom ↔ _
    rw [he]
    have eq : z - vQ1 u - Q.off = r - vQ1 u := by dsimp [r]; abel
    rw [eq]
    exact h

/-- The transverse cost condition yields the phase-selected donor edge,
with the inner entry 4 and enclosing entry 2 both retained. -/
theorem donor_edge_of_transverse_cost (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (x : Site) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let y := x + LOppAltZeroRegister.rowOneChartOffset u v
    let z := mulI x + LOppAltZeroHeadTrace.oppositeOrigin u
    let r := z - Q.off
    let a := texV1Even (fracEven v)
    let b := texV2 (fracEven v)
    let cost := allowances a b (oddSite r)
    (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧ (aEP D f w)[2]? = some P ∧
      (z ∈ Q.placed →
        (if W1Odd u then cost.2.2.1 + CorrectedCellsBands.cross a b ≤ CorrectedCellsBands.cross r b
          else CorrectedCellsBands.cross r b ≤ cost.2.2.2 - CorrectedCellsBands.cross a b) →
        y ∈ (f (swapW v)).tOdd.dom ∧
          MixedCompatEdges.edge (SiteStrings.hWordOf (swapW v) false)
            (SiteStrings.hWordOf (swapW (swapW v)) true)
            (texV1Odd (fracOdd (swapW v))) (texV2 (fracOdd (swapW v)))
            (if W1Odd u then .hPlus else .hMinus) y) := by
  let u := v ++ [Digit.one]
  let z := mulI x + LOppAltZeroHeadTrace.oppositeOrigin u
  have h := signed_row_overlap_donor_edge D hS f v hv hg x
  refine ⟨h.1, h.2.1, ?_⟩
  intro hz hcost
  have hp := (physical_row_signed_period_iff D hS f v hg z hz).2 hcost
  exact h.2.2 hz hp

/-- The row-one and added-head offsets differ by the current transverse
axis and the phase-signed first even axis. -/
theorem row_one_head_one_offset (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.one]
    let H := CorrectedHeadHeights.head D f u true true 1
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    Q.off - H.off = if W1Odd u then -vQ1 u - vP2 u else vQ1 u - vP2 u := by
  let u := v ++ [Digit.one]
  let H := CorrectedHeadHeights.head D f u true true 1
  let Q := LOppAltZeroStemHeadFrame.physicalRow f v
  have hQ : Q.off = LOppAltZeroRowOne.caseShift v + AltParentMinusSites.negCorner v true :=
    (LOppAltZeroRowOne.case_offsets D f v).2
  have hH := (LOppAltZeroSecondRowOne.second_frames D f v).1
  have hp := ConnectedAltL.W1Odd_snoc_one v
  change Q.off - H.off = if W1Odd u then -vQ1 u - vP2 u else vQ1 u - vP2 u
  change H.off = _ at hH
  rw [hQ, hH]
  cases h : W1Odd v <;> apply Prod.ext
  all_goals simp [LOppAltZeroRowOne.caseShift, AltParentMinusSites.negCorner, AltParentMinusSites.negOff,
    AltParentSharedSites.headCorner, AltParentSharedSites.headOff, hp, h, u, vP1, vP2, vQ1, vQ2,
    parentsAt_append_singleton, Parents.step, Parents.current, Parents.combine,
    texV1Odd, texV1Even, texV2]
  all_goals ring

/-- The signed first-period row membership is exactly membership of the
head-local point translated by the current transverse axis. -/
theorem physical_row_period_iff_head_local (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (z : Site) :
    let u := v ++ [Digit.one]
    let H := CorrectedHeadHeights.head D f u true true 1
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    (if W1Odd u then z - vQ1 u ∈ Q.placed else z + vQ1 u ∈ Q.placed) ↔
      z - H.off + vP2 u ∈ evenTile v := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := CorrectedHeadHeights.head D f u true true 1
  let Q := LOppAltZeroStemHeadFrame.physicalRow f v
  have hvlen : v.length < w.length := by simp [u, w]
  have he : (f v).tEven.dom = evenTile v := CorrectedLQFam.tEven_dom D hS f v (hg v hvlen).1
  have hoff := row_one_head_one_offset D f v
  change Q.off - H.off = (if W1Odd u then -vQ1 u - vP2 u else vQ1 u - vP2 u) at hoff
  change (if W1Odd u then z - vQ1 u ∈ Q.placed else z + vQ1 u ∈ Q.placed) ↔
    z - H.off + vP2 u ∈ evenTile v
  cases hp : W1Odd u
  · simp only [hp, Bool.false_eq_true, if_false] at hoff ⊢
    have hQ : Q.off = H.off + vQ1 u - vP2 u := by
      calc
        Q.off = H.off + (Q.off - H.off) := by abel
        _ = H.off + vQ1 u - vP2 u := by rw [hoff]; abel
    rw [JointRot.mem_placed]
    change z + vQ1 u - Q.off ∈ (f v).tEven.dom ↔ _
    rw [he, hQ]
    have eq : z + vQ1 u - (H.off + vQ1 u - vP2 u) = z - H.off + vP2 u := by abel
    rw [eq]
  · simp only [hp, if_true] at hoff ⊢
    have hQ : Q.off = H.off - vQ1 u - vP2 u := by
      calc
        Q.off = H.off + (Q.off - H.off) := by abel
        _ = H.off - vQ1 u - vP2 u := by rw [hoff]; abel
    rw [JointRot.mem_placed]
    change z - vQ1 u - Q.off ∈ (f v).tEven.dom ↔ _
    rw [he, hQ]
    have eq : z - vQ1 u - (H.off - vQ1 u - vP2 u) = z - H.off + vP2 u := by abel
    rw [eq]

/-- The remaining donor-edge criterion, in the head coordinates of the
actual entry-4 overlap. -/
theorem donor_edge_of_head_local_period (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (x : Site) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let H := CorrectedHeadHeights.head D f u true true 1
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let y := x + LOppAltZeroRegister.rowOneChartOffset u v
    let z := mulI x + LOppAltZeroHeadTrace.oppositeOrigin u
    (tEP D f u)[4]? = some (LOppAltZeroRegister.rowOne f u v) ∧ (aEP D f w)[2]? = some P ∧
      (z ∈ Q.placed → z - H.off + vP2 u ∈ evenTile v →
        y ∈ (f (swapW v)).tOdd.dom ∧
          MixedCompatEdges.edge (SiteStrings.hWordOf (swapW v) false)
            (SiteStrings.hWordOf (swapW (swapW v)) true)
            (texV1Odd (fracOdd (swapW v))) (texV2 (fracOdd (swapW v)))
            (if W1Odd u then .hPlus else .hMinus) y) := by
  let u := v ++ [Digit.one]
  let z := mulI x + LOppAltZeroHeadTrace.oppositeOrigin u
  have h := signed_row_overlap_donor_edge D hS f v hv hg x
  refine ⟨h.1, h.2.1, ?_⟩
  intro hz hy
  have hp := (physical_row_period_iff_head_local D hS f v hg z).2 hy
  exact h.2.2 hz hp

/-- Both actual overlap memberships in the local coordinates of the
added alternate head. -/
theorem actual_overlap_iff_head_local (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) (z : Site) :
    let u := v ++ [Digit.one]
    let H := CorrectedHeadHeights.head D f u true true 1
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    let x := z - H.off
    z ∈ H.placed ∧ z ∈ Q.placed ↔
      x ∈ altOddT v ∧
        (if W1Odd u then x + vP2 u + vQ1 u ∈ evenTile v
          else x + vP2 u - vQ1 u ∈ evenTile v) := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let H := CorrectedHeadHeights.head D f u true true 1
  let Q := LOppAltZeroStemHeadFrame.physicalRow f v
  let x := z - H.off
  have hvlen : v.length < w.length := by simp [u, w]
  have hJ := (hg v hvlen).1
  have he : (f v).tEven.dom = evenTile v := CorrectedLQFam.tEven_dom D hS f v hJ
  obtain ⟨_, _, tile, _⟩ := hJ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, had, _⟩ := tile
  have hAlt : (f v).aOdd.dom = altOddT v := had.trans (hB v).1
  have ho : H.odo = (f v).aOdd := LOppAltZeroHeadTrace.head_odo D f v Digit.one (by decide) 1
  have hh : z ∈ H.placed ↔ x ∈ altOddT v := by
    rw [JointRot.mem_placed]
    rw [ho, hAlt]
  have hoff := row_one_head_one_offset D f v
  change Q.off - H.off = (if W1Odd u then -vQ1 u - vP2 u else vQ1 u - vP2 u) at hoff
  have hq : z ∈ Q.placed ↔
      (if W1Odd u then x + vP2 u + vQ1 u ∈ evenTile v
        else x + vP2 u - vQ1 u ∈ evenTile v) := by
    rw [JointRot.mem_placed]
    change z - Q.off ∈ (f v).tEven.dom ↔ _
    rw [he]
    cases hp : W1Odd u
    · simp only [hp, Bool.false_eq_true, if_false] at hoff ⊢
      have hQ : Q.off = H.off + vQ1 u - vP2 u := by
        calc
          Q.off = H.off + (Q.off - H.off) := by abel
          _ = H.off + vQ1 u - vP2 u := by rw [hoff]; abel
      rw [hQ]
      have eq : z - (H.off + vQ1 u - vP2 u) = x + vP2 u - vQ1 u := by dsimp [x]; abel
      rw [eq]
    · simp only [hp, if_true] at hoff ⊢
      have hQ : Q.off = H.off - vQ1 u - vP2 u := by
        calc
          Q.off = H.off + (Q.off - H.off) := by abel
          _ = H.off - vQ1 u - vP2 u := by rw [hoff]; abel
      rw [hQ]
      have eq : z - (H.off - vQ1 u - vP2 u) = x + vP2 u + vQ1 u := by dsimp [x]; abel
      rw [eq]
  exact and_congr hh hq

/-- The remaining phase-dependent period-cover problem is exactly this
pure placed-set inclusion in the head-local coordinates. -/
theorem physical_period_cover_iff_local (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hB : PaperAltBdry D) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let H := CorrectedHeadHeights.head D f u true true 1
    let Q := LOppAltZeroStemHeadFrame.physicalRow f v
    (∀ z ∈ H.placed, z ∈ Q.placed →
      if W1Odd u then z - vQ1 u ∈ Q.placed else z + vQ1 u ∈ Q.placed) ↔
      (∀ x ∈ altOddT v,
        (if W1Odd u then x + vP2 u + vQ1 u ∈ evenTile v
          else x + vP2 u - vQ1 u ∈ evenTile v) →
        x + vP2 u ∈ evenTile v) := by
  let u := v ++ [Digit.one]
  let H := CorrectedHeadHeights.head D f u true true 1
  let Q := LOppAltZeroStemHeadFrame.physicalRow f v
  constructor
  · intro h x hx hq
    let z := x + H.off
    have he : z - H.off = x := by dsimp [z]; abel
    have hp := actual_overlap_iff_head_local D hS hB f v hg z
    change (z ∈ H.placed ∧ z ∈ Q.placed) ↔
      (z - H.off ∈ altOddT v ∧ (if W1Odd u then z - H.off + vP2 u + vQ1 u ∈ evenTile v
        else z - H.off + vP2 u - vQ1 u ∈ evenTile v)) at hp
    rw [he] at hp
    have hz := hp.2 ⟨hx, hq⟩
    have hs := h z hz.1 hz.2
    have ht := (physical_row_period_iff_head_local D hS f v hg z).1 hs
    change z - H.off + vP2 u ∈ evenTile v at ht
    rwa [he] at ht
  · intro h z hzH hzQ
    have hp := (actual_overlap_iff_head_local D hS hB f v hg z).1 ⟨hzH, hzQ⟩
    have hs := h (z - H.off) hp.1 hp.2
    exact (physical_row_period_iff_head_local D hS f v hg z).2 hs

end FLatticePaper.Tiles.LOppAltZeroFirstPeriodBands
