import FLatticePaper.Tiles.LOppAltZeroStemHeadFrame
import FLatticePaper.Tiles.LOppAltZeroBridge
import FLatticePaper.Tiles.LOppAltZeroMargin
import FLatticePaper.Tiles.PointNonNeighbour

/-! # The exit-one opposite cover

The positive stem meets the opposite even tile only in its selected
even-register copy, in both phases. -/

namespace FLatticePaper.Tiles.LOppAltZeroExitOneCover

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction SurgicalWeak SurgicalAlt SurgicalDict
open CorrectedHeadColumn CorrectedHeadHeights JointGlue LOppAltZeroStemHeadFrame

/-- The two translates with two transverse periods do not meet an odd
standard tile. -/
theorem odd_double_transverse_disjoint (v : Word) (z : Site) (hz : z ∈ oddTile v) :
    let a := texV1Odd (fracOdd v)
    let b := texV2 (fracOdd v)
    z - (a + b + b) ∉ oddTile v ∧ z - (b + b - a) ∉ oddTile v := by
  let a := texV1Odd (fracOdd v)
  let b := texV2 (fracOdd v)
  have h₁ := PointNonNeighbour.oddTile_nonneighbour v 1 2 (by norm_num) z hz
  have h₂ := PointNonNeighbour.oddTile_nonneighbour v (-1) 2 (by norm_num) z hz
  have e₁ : (((1 : ℤ) * a.1 + 2 * b.1, 1 * a.2 + 2 * b.2) : Site) = a + b + b := by
    apply Prod.ext <;> simp <;> ring
  have e₂ : (((-1 : ℤ) * a.1 + 2 * b.1, -1 * a.2 + 2 * b.2) : Site) = b + b - a := by
    apply Prod.ext <;> simp <;> ring
  change z - (((1 : ℤ) * a.1 + 2 * b.1, 1 * a.2 + 2 * b.2) : Site) ∉ oddTile v at h₁
  change z - (((-1 : ℤ) * a.1 + 2 * b.1, -1 * a.2 + 2 * b.2) : Site) ∉ oddTile v at h₂
  rw [e₁] at h₁
  rw [e₂] at h₂
  exact ⟨h₁, h₂⟩

/-- In the physical frame the first odd-register offset differs from the
stem offset by a diagonal odd-tile period. -/
theorem first_odd_offset (v : Word) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let s := CorrectedLQOppStd0.startU u true + evenOff u true true
    CorrectedLQ.offQ w false + q0Off u .p1DPlus - s =
      if W1Odd u then vP2 u - vP1 u else vP1 u + vP2 u := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  have hO := (outer_dictionary u).1
  have hP := LOppAltZeroBridge.opposite_physical_offset u
  change CorrectedLQ.offQ w false + q0Off u .p1DPlus -
      (CorrectedLQOppStd0.startU u true + evenOff u true true) =
    (if W1Odd u then vP2 u - vP1 u else vP1 u + vP2 u)
  rw [hO, hP]
  cases h : W1Odd u <;>
    simp [CorrectedLQOppStd0.startU, q0Off, offsetQ0, altOff, coeffOff, altQ0Coeff, h]

/-- The positive stem avoids both copies in the first doubled odd-register
piece of the opposite standard even tile. -/
theorem stem_avoids_first_odd_copies (v : Word) (z : Site)
    (hz : let u := v ++ [Digit.one]
      z - (CorrectedLQOppStd0.startU u true + evenOff u true true) ∈ oddTile v) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    z - (CorrectedLQ.offQ w false + q0Off u .p1DPlus) ∉ oddTile v ∧
      z - (CorrectedLQ.offQ w false + q0Off u .p1DPlus + vP2 u) ∉ oddTile v := by
  dsimp only
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let s := CorrectedLQOppStd0.startU u true + evenOff u true true
  let t := z - s
  let a := texV1Odd (fracOdd v)
  let b := texV2 (fracOdd v)
  have ht : t ∈ oddTile v := hz
  have ha : vP1 u = a := by
    simp [u, a, vP1, fracOdd, parentsAt_append_singleton, Parents.step]
  have hb : vP2 u = b := by
    simp [u, b, vP2, fracOdd, parentsAt_append_singleton, Parents.step]
  have hoff := first_odd_offset v
  change CorrectedLQ.offQ w false + q0Off u .p1DPlus - s =
    (if W1Odd u then vP2 u - vP1 u else vP1 u + vP2 u) at hoff
  have hd := PointNonNeighbour.oddTile_diagonal_disjoint v
  have ht2 := odd_double_transverse_disjoint v t ht
  cases h : W1Odd u
  · simp only [h, Bool.false_eq_true, if_false, ha, hb] at hoff
    have hbase : CorrectedLQ.offQ w false + q0Off u .p1DPlus = s + (a + b) := by
      rw [← hoff]
      abel
    have e₀ : z - (CorrectedLQ.offQ w false + q0Off u .p1DPlus) = t - (a + b) := by
      rw [hbase]
      dsimp [t]
      abel
    have e₁ : z - (CorrectedLQ.offQ w false + q0Off u .p1DPlus + vP2 u) = t - (a + b + b) := by
      rw [hbase, hb]
      dsimp [t]
      abel
    rw [e₀, e₁]
    exact ⟨hd.1 t ht, ht2.1⟩
  · simp only [h, if_true, ha, hb] at hoff
    have hbase : CorrectedLQ.offQ w false + q0Off u .p1DPlus = s + (b - a) := by
      rw [← hoff]
      abel
    have e₀ : z - (CorrectedLQ.offQ w false + q0Off u .p1DPlus) = t + (a - b) := by
      rw [hbase]
      dsimp [t]
      abel
    have e₁ : z - (CorrectedLQ.offQ w false + q0Off u .p1DPlus + vP2 u) = t - (b + b - a) := by
      rw [hbase, hb]
      dsimp [t]
      abel
    rw [e₀, e₁]
    exact ⟨hd.2.2.2 t ht, ht2.2⟩

/-- The first two entries of the ordinary even decomposition are the
first doubled odd-register copy at an exit by one. -/
theorem first_odd_entries (D : JointData) (f : Word → JSlice) (v : Word) :
    let u := v ++ [Digit.one]
    (TileStepAssembly.tEP D f u)[0]? = some
      (stdPiece (f v).tOdd (q0Off u .p1DPlus) (q0Aff u .p1DPlus)) ∧
    (TileStepAssembly.tEP D f u)[1]? = some
      (stdPiece (f v).tOdd (q0Off u .p1DPlus + vP2 u) (q0Aff u .p1DPlus + aP2 u)) := by
  let u := v ++ [Digit.one]
  have hr : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hb : below f u v = f v := JointRot.below_of_lt f u v (by simp [u])
  simp [TileStepAssembly.tEP, tileEvenPieces, hr, regOdo, hb, u]

/-- The actual positive stem avoids the physical translations of entries
`0` and `1` inside the opposite standard even entry. -/
theorem physical_stem_avoids_first_odd_copies (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (f : Word → JSlice) (v : Word)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let a := CorrectedLQ.offQ w false
    let α := CorrectedLQ.affQ w false
    let R₀ := stdPiece (f v).tOdd (a + q0Off u .p1DPlus) (α + q0Aff u .p1DPlus)
    let R₁ := stdPiece (f v).tOdd (a + q0Off u .p1DPlus + vP2 u)
      (α + q0Aff u .p1DPlus + aP2 u)
    ∀ z ∈ (physicalStem f v).placed, z ∉ R₀.placed ∧ z ∉ R₁.placed := by
  dsimp only
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  have hv : v.length < w.length := by simp [u, w]
  have hd : (f v).tOdd.dom = oddTile v := by
    rw [(WeakStepAssembly.slice_domains D f v (hg v hv).1).1, hS]
    rfl
  intro z hz
  have hs := JointRot.mem_placed.mp hz
  change z - (CorrectedLQOppStd0.startU u true + evenOff u true true) ∈ (f v).tOdd.dom at hs
  rw [hd] at hs
  have hn := stem_avoids_first_odd_copies v z hs
  constructor
  · intro hm
    have h := JointRot.mem_placed.mp hm
    change z - (CorrectedLQ.offQ w false + q0Off u .p1DPlus) ∈ (f v).tOdd.dom at h
    rw [hd] at h
    exact hn.1 h
  · intro hm
    have h := JointRot.mem_placed.mp hm
    change z - (CorrectedLQ.offQ w false + q0Off u .p1DPlus + vP2 u) ∈ (f v).tOdd.dom at h
    rw [hd] at h
    exact hn.2 h

set_option maxHeartbeats 400000 in
/-- The other doubled odd copies are separated from the stem band by the
horizontal determinant bounds. -/
theorem stem_second_odd_band_disjoint (d n f g : ℤ) (hn : 1 ≤ n) (hnd : n < d)
    (hf : 1 ≤ f) (hg : 0 ≤ g) (hdet : -1 ≤ d * g - n * f ∧ d * g - n * f ≤ 1)
    (hparity : (f + g) % 2 = 0) (odd extra : Bool) (z : Site) :
    let a : Site := (2 * d, 2 * n)
    let b : Site := (n - d, n + d)
    let u : Site := (f, g)
    let v : Site := (g - f, g + f)
    let Δ := (if odd then b - a + u + v else a + b + v - u) + (if extra then b else 0)
    CorrectedCellsBands.Band a b 0 0 z → ¬ CorrectedCellsBands.Band a b 0 0 (z - Δ) := by
  dsimp only
  let a : Site := (2 * d, 2 * n)
  let b : Site := (n - d, n + d)
  let u : Site := (f, g)
  let v : Site := (g - f, g + f)
  let Δ := (if odd then b - a + u + v else a + b + v - u) + (if extra then b else 0)
  change CorrectedCellsBands.Band a b 0 0 z → ¬ CorrectedCellsBands.Band a b 0 0 (z - Δ)
  have hJ : n + d ≤ f * (n + d) + g * (d - n) := by
    have h₁ := mul_nonneg (show 0 ≤ f - 1 by omega) (show 0 ≤ n + d by omega)
    have h₂ := mul_nonneg hg (show 0 ≤ d - n by omega)
    nlinarith
  have hΔ : (Δ.1 + Δ.2) % 2 = 0 := by
    cases odd <;> cases extra <;>
      simp [Δ, a, b, u, v] <;> omega
  have hpar : CorrectedCellsBands.oddSite (z - Δ) = CorrectedCellsBands.oddSite z := by
    have hmod : ((z.1 - Δ.1) + (z.2 - Δ.2)) % 2 = (z.1 + z.2) % 2 := by omega
    simp only [CorrectedCellsBands.oddSite, Prod.fst_sub, Prod.snd_sub, hmod]
  intro hz hp
  simp only [CorrectedCellsBands.Band, Nat.cast_zero, zero_mul, add_zero, hpar] at hz hp
  obtain ⟨_, hz, _, _⟩ := hz
  obtain ⟨hp, _, _, _⟩ := hp
  cases ho : CorrectedCellsBands.oddSite z <;> cases odd <;> cases extra <;>
    simp [CorrectedCellsBands.allowances, CorrectedCellsBands.probe,
      CorrectedCellsBands.cross, ho, a, b, u, v, Δ] at hz hp
  all_goals try (split_ifs at hz hp)
  all_goals nlinarith [hJ, hdet.1, hdet.2]

/-- In the physical frame, the second odd-register offset differs from
the stem offset by the phase-dependent Farey combination. -/
theorem second_odd_offset (v : Word) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let s := CorrectedLQOppStd0.startU u true + evenOff u true true
    CorrectedLQ.offQ w false + q0Off u .p1DMinus - s =
      if W1Odd u then vP2 u - vP1 u + vQ1 u + vQ2 u
      else vP1 u + vP2 u + vQ2 u - vQ1 u := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  have hO := (outer_dictionary u).1
  have hP := LOppAltZeroBridge.opposite_physical_offset u
  change CorrectedLQ.offQ w false + q0Off u .p1DMinus -
      (CorrectedLQOppStd0.startU u true + evenOff u true true) =
    (if W1Odd u then vP2 u - vP1 u + vQ1 u + vQ2 u
      else vP1 u + vP2 u + vQ2 u - vQ1 u)
  rw [hO, hP]
  cases h : W1Odd u <;>
    simp [CorrectedLQOppStd0.startU, q0Off, offsetQ0, altOff, coeffOff, altQ0Coeff, h,
      show ((0, 0) : Site) = 0 from rfl]
  all_goals abel

/-- The positive stem avoids both copies of the second doubled odd
register in the opposite standard even tile. -/
theorem stem_avoids_second_odd_copies (v : Word) (z : Site)
    (hz : let u := v ++ [Digit.one]
      z - (CorrectedLQOppStd0.startU u true + evenOff u true true) ∈ oddTile v) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    z - (CorrectedLQ.offQ w false + q0Off u .p1DMinus) ∉ oddTile v ∧
      z - (CorrectedLQ.offQ w false + q0Off u .p1DMinus + vP2 u) ∉ oddTile v := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let p := (parentsAt u).odd
  let q := (parentsAt u).even
  let a := vP1 u
  let b := vP2 u
  let e := vQ1 u
  let g := vQ2 u
  let s := CorrectedLQOppStd0.startU u true + evenOff u true true
  let t := z - s
  let Δ := if W1Odd u then b - a + e + g else a + b + g - e
  have hp : 0 < p.num ∧ p.num < p.den := by
    have h := SiteHullOdd.curO_pos_lt v
    simpa [p, u, SiteInduction.curO, parentsAt_append_singleton, Parents.step] using h
  have hq : 0 < q.den ∧ 0 ≤ q.num ∧ q.num ≤ q.den := (parentsAt_valid u).even_bounds
  have hpar : (q.num + q.den) % 2 = 0 := (parentsAt_valid u).even_parity
  have hd := (parentsAt_valid u).unit_det
  have hdet : -1 ≤ p.den * q.num - p.num * q.den ∧ p.den * q.num - p.num * q.den ≤ 1 := by
    dsimp [Fraction.det] at hd
    rcases hd with h | h <;> constructor <;> nlinarith
  have ha : a = ((2 * p.den, 2 * p.num) : Site) := by rfl
  have hb : b = ((p.num - p.den, p.num + p.den) : Site) := by rfl
  have he : e = ((q.den, q.num) : Site) := by rfl
  have hg : g = ((q.num - q.den, q.num + q.den) : Site) := by rfl
  have hframe : CorrectedLQ.offQ w false + q0Off u .p1DMinus - s = Δ := second_odd_offset v
  have ht : CorrectedCellsBands.Band a b 0 0 t := by
    have h := (CorrectedCellsBands.odd_band v t).1 hz
    have e₁ : texV1Odd (SiteInduction.curO v) = a := by
      simp [a, u, vP1, SiteInduction.curO, parentsAt_append_singleton, Parents.step]
    have e₂ : texV2 (SiteInduction.curO v) = b := by
      simp [b, u, vP2, SiteInduction.curO, parentsAt_append_singleton, Parents.step]
    simpa only [e₁, e₂] using h
  have hno₀ := stem_second_odd_band_disjoint p.den p.num q.den q.num (by omega) (by omega)
    (by omega) (by omega) hdet (by omega) (W1Odd u) false t
  have hno₁ := stem_second_odd_band_disjoint p.den p.num q.den q.num (by omega) (by omega)
    (by omega) (by omega) hdet (by omega) (W1Odd u) true t
  have hno₀' : ¬ CorrectedCellsBands.Band a b 0 0 (t - Δ) := by
    have h := hno₀ (by simpa [ha, hb] using ht)
    simpa [Δ, ha, hb, he, hg] using h
  have hno₁' : ¬ CorrectedCellsBands.Band a b 0 0 (t - (Δ + b)) := by
    have h := hno₁ (by simpa [ha, hb] using ht)
    simpa [Δ, ha, hb, he, hg] using h
  have e₀ : z - (CorrectedLQ.offQ w false + q0Off u .p1DMinus) = t - Δ := by
    dsimp [t]
    rw [← hframe]
    abel
  have e₁ : z - (CorrectedLQ.offQ w false + q0Off u .p1DMinus + vP2 u) = t - (Δ + b) := by
    dsimp [t, b]
    rw [← hframe]
    abel
  constructor <;> intro h
  · apply hno₀'
    have h' := (CorrectedCellsBands.odd_band v _).1 h
    rw [e₀] at h'
    simpa [a, b, u, vP1, vP2, SiteInduction.curO,
      parentsAt_append_singleton, Parents.step] using h'
  · apply hno₁'
    have h' := (CorrectedCellsBands.odd_band v _).1 h
    rw [e₁] at h'
    simpa [a, b, u, vP1, vP2, SiteInduction.curO,
      parentsAt_append_singleton, Parents.step] using h'

set_option maxHeartbeats 600000 in
/-- An exit-one standard even tile is the union of its six ordinary
registered copies. -/
theorem standard_six_cover (v : Word) (hv : ¬ IsBase v) (x : Site)
    (hx : x ∈ evenTile (v ++ [Digit.one])) :
    let u := v ++ [Digit.one]
    (x - q0Off u .p1DPlus ∈ oddTile v) ∨
    (x - (q0Off u .p1DPlus + vP2 u) ∈ oddTile v) ∨
    (x - q0Off u .p1DMinus ∈ oddTile v) ∨
    (x - (q0Off u .p1DMinus + vP2 u) ∈ oddTile v) ∨
    (x - q0Off u .q1Plus ∈ evenTile v) ∨
    (x - q0Off u .q1Minus ∈ evenTile v) := by
  let u := v ++ [Digit.one]
  have hn : ¬ IsBase u := CorrectedLDisjoint.not_base_snoc v Digit.one hv
  have hr : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have ht := WeakStepPaper.regsAt_tiles u
  have ho : (stateAt u).tOdd = oddTile v := ht.1 v (by rw [hr])
  have he : (stateAt u).tEven = evenTile v := ht.2.2.1 v (by rw [hr])
  have hc := (HorizontalStep.tiles_nonbase u hn).2
  change evenTile u = evenChildB (W1Odd u) (stateAt u).tOdd (stateAt u).tEven
    (parentsAt u).odd (parentsAt u).even at hc
  rw [ho, he] at hc
  change x ∈ evenTile u at hx
  change (x - q0Off u .p1DPlus ∈ oddTile v) ∨
    (x - (q0Off u .p1DPlus + vP2 u) ∈ oddTile v) ∨
    (x - q0Off u .p1DMinus ∈ oddTile v) ∨
    (x - (q0Off u .p1DMinus + vP2 u) ∈ oddTile v) ∨
    (x - q0Off u .q1Plus ∈ evenTile v) ∨
    (x - q0Off u .q1Minus ∈ evenTile v)
  rw [hc] at hx
  cases h : W1Odd u <;>
    simp [evenChildB, h, Finset.mem_union, Standard.mem_shift, add_assoc] at hx
  all_goals simp [q0Off, offsetQ0, h, vP1, vP2, vQ1, vQ2, add_assoc] at ⊢
  all_goals tauto

/-- Every positive stem point in the opposite even tile lies in one of its
two actual even-register copies. -/
theorem stem_opposite_even_copies (v : Word) (hv : ¬ IsBase v) (z : Site)
    (hs : let u := v ++ [Digit.one]
      z - (CorrectedLQOppStd0.startU u true + evenOff u true true) ∈ oddTile v)
    (hp : let u := v ++ [Digit.one]
      z - CorrectedLQ.offQ (u ++ [Digit.three]) false ∈ evenTile u) :
    let u := v ++ [Digit.one]
    let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
    z - (P + q0Off u .q1Plus) ∈ evenTile v ∨
      z - (P + q0Off u .q1Minus) ∈ evenTile v := by
  let u := v ++ [Digit.one]
  let P := CorrectedLQ.offQ (u ++ [Digit.three]) false
  have h₁ := stem_avoids_first_odd_copies v z hs
  have h₂ := stem_avoids_second_odd_copies v z hs
  have h := standard_six_cover v hv (z - P) hp
  have e₀ : z - P - q0Off u .p1DPlus = z - (P + q0Off u .p1DPlus) := by abel
  have e₁ : z - P - (q0Off u .p1DPlus + vP2 u) =
      z - (P + q0Off u .p1DPlus + vP2 u) := by abel
  have e₂ : z - P - q0Off u .p1DMinus = z - (P + q0Off u .p1DMinus) := by abel
  have e₃ : z - P - (q0Off u .p1DMinus + vP2 u) =
      z - (P + q0Off u .p1DMinus + vP2 u) := by abel
  have e₄ : z - P - q0Off u .q1Plus = z - (P + q0Off u .q1Plus) := by abel
  have e₅ : z - P - q0Off u .q1Minus = z - (P + q0Off u .q1Minus) := by abel
  dsimp only at h
  rw [e₀, e₁, e₂, e₃, e₄, e₅] at h
  rcases h with h | h | h | h | h | h
  · exact (h₁.1 h).elim
  · exact (h₁.2 h).elim
  · exact (h₂.1 h).elim
  · exact (h₂.2 h).elim
  · exact Or.inl h
  · exact Or.inr h

/-- The stem--opposite overlap is carried by the two physical even
register copies. -/
theorem physical_stem_opposite_even_copies (D : JointData)
    (hS : D.S = WeakStepPaper.paperS) (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Qminus := stdPiece (f v).tEven (CorrectedLQ.offQ w false + q0Off u .q1Minus)
      (CorrectedLQ.affQ w false + q0Aff u .q1Minus)
    ∀ z ∈ (physicalStem f v).placed, z ∈ P.placed →
      z ∈ (physicalRow f v).placed ∨ z ∈ Qminus.placed := by
  dsimp only
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Qminus := stdPiece (f v).tEven (CorrectedLQ.offQ w false + q0Off u .q1Minus)
    (CorrectedLQ.affQ w false + q0Aff u .q1Minus)
  have hvlen : v.length < w.length := by simp [u, w]
  have hulen : u.length < w.length := by simp [w]
  have ho : (f v).tOdd.dom = oddTile v := by
    rw [(WeakStepAssembly.slice_domains D f v (hg v hvlen).1).1, hS]
    rfl
  have he : (f v).tEven.dom = evenTile v := CorrectedLQFam.tEven_dom D hS f v (hg v hvlen).1
  have hu : (f u).tEven.dom = evenTile u := CorrectedLQFam.tEven_dom D hS f u (hg u hulen).1
  intro z hzS hzP
  have hs := JointRot.mem_placed.mp hzS
  change z - (CorrectedLQOppStd0.startU u true + evenOff u true true) ∈ (f v).tOdd.dom at hs
  rw [ho] at hs
  have hp := JointRot.mem_placed.mp hzP
  change z - CorrectedLQ.offQ w false ∈ (f u).tEven.dom at hp
  rw [hu] at hp
  have hcover := stem_opposite_even_copies v hv z hs hp
  rcases hcover with hp | hm
  · left
    apply JointRot.mem_placed.mpr
    change z - (q0Off u .q1Plus + CorrectedLQ.offQ w false) ∈ (f v).tEven.dom
    rw [he]
    have e : z - (q0Off u .q1Plus + CorrectedLQ.offQ w false) =
        z - (CorrectedLQ.offQ w false + q0Off u .q1Plus) := by abel
    rwa [e]
  · right
    apply JointRot.mem_placed.mpr
    change z - (CorrectedLQ.offQ w false + q0Off u .q1Minus) ∈ (f v).tEven.dom
    rwa [he]

set_option maxHeartbeats 400000 in
/-- The stem odd band is separated from the minus even copy by the
horizontal determinant, using the Farey-neighbour relation. -/
theorem stem_minus_even_band_disjoint (d n f g : ℤ) (hn : 1 ≤ n) (hnd : n < d)
    (hg : 0 < g) (hgf : g < f) (hdet : d * g - n * f = 1 ∨ d * g - n * f = -1)
    (odd : Bool) (x y : Site)
    (hx : CorrectedCellsBands.Band (2 * d, 2 * n) (n - d, n + d) 0 0 x)
    (hy : CorrectedCellsBands.Band (f, g) (g - f, g + f) 0 0 y)
    (hbox : g - f ≤ y.1 ∧ y.1 ≤ f + 1)
    (hpos : x = y + (if odd then (3 : ℤ) • ((n - d, n + d) : Site) - (2 * d, 2 * n)
      else (2 : ℤ) • ((2 * d, 2 * n) : Site) + (3 : ℤ) • ((n - d, n + d) : Site) - (f, g))) : False := by
  let a : Site := (2 * d, 2 * n)
  let b : Site := (n - d, n + d)
  let u : Site := (f, g)
  let F := CorrectedCellsBands.cross a b
  let Δ : Site := if odd then (3 : ℤ) • b - a else (2 : ℤ) • a + (3 : ℤ) • b - u
  change CorrectedCellsBands.Band a b 0 0 x at hx
  change x = y + Δ at hpos
  have htop : CorrectedCellsBands.cross a x ≤ F := by
    have h := hx.2.1
    cases ho : CorrectedCellsBands.oddSite x <;>
      simp [CorrectedCellsBands.allowances, CorrectedCellsBands.probe,
        CorrectedCellsBands.cross, ho, a, b, F] at h ⊢
    all_goals try (split_ifs at h)
    all_goals nlinarith
  have hband := LOppAltZeroMargin.even_band_uniform_bounds g f hg hgf y hy
  have hlow : -2 * f ≤ CorrectedCellsBands.cross u y := hband.1
  have hid : f * CorrectedCellsBands.cross a y =
      2 * d * CorrectedCellsBands.cross u y + 2 * (d * g - n * f) * y.1 := by
    simp only [CorrectedCellsBands.cross, a, u]
    ring
  have hnon : 0 ≤ 2 * d := by omega
  have hweight := mul_le_mul_of_nonneg_left hlow hnon
  have hbound : -4 * d * f - 2 * f - 2 ≤ f * CorrectedCellsBands.cross a y := by
    rcases hdet with hd | hd <;> rw [hd] at hid <;> nlinarith only [hweight, hid, hbox.1, hbox.2, hg]
  have hdet' : -1 ≤ d * g - n * f ∧ d * g - n * f ≤ 1 := by
    rcases hdet with hd | hd <;> constructor <;> omega
  have hshift : 3 * F - 2 ≤ CorrectedCellsBands.cross a Δ := by
    cases odd <;>
      simp [Δ, a, b, u, F, CorrectedCellsBands.cross
        ] <;> nlinarith only [hdet'.1, hdet'.2]
  have heq : CorrectedCellsBands.cross a x =
      CorrectedCellsBands.cross a y + CorrectedCellsBands.cross a Δ := by
    rw [hpos]
    simp [CorrectedCellsBands.cross, Prod.fst_add, Prod.snd_add]; ring
  have heq' := congrArg (fun t : ℤ => f * t) heq
  simp only [mul_add] at heq'
  have hF : 4 * d + 6 < 2 * F := by
    have hw : 0 ≤ n * (2 * d - n) := mul_nonneg (by omega) (by omega)
    have hd : 2 ≤ d := by omega
    have hs : 0 ≤ (d - 2) * (d + 1) := mul_nonneg (by omega) (by omega)
    dsimp [F, a, b, CorrectedCellsBands.cross]
    nlinarith only [hw, hs, hd]
  have hf : 0 < f := by omega
  have hbig := mul_lt_mul_of_pos_left hF hf
  have htop' := mul_le_mul_of_nonneg_left htop hf.le
  have hshift' := mul_le_mul_of_nonneg_left hshift hf.le
  have hf1 : 1 ≤ f := by omega
  nlinarith only [hbound, heq', hbig, htop', hshift', hf1]

/-- The physical minus even-register offset relative to the positive stem. -/
theorem minus_even_offset (v : Word) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let s := CorrectedLQOppStd0.startU u true + evenOff u true true
    CorrectedLQ.offQ w false + q0Off u .q1Minus - s =
      if W1Odd u then (3 : ℤ) • vP2 u - vP1 u
      else (2 : ℤ) • vP1 u + (3 : ℤ) • vP2 u - vQ1 u := by
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  have hO := (outer_dictionary u).1
  have hP := LOppAltZeroBridge.opposite_physical_offset u
  change CorrectedLQ.offQ w false + q0Off u .q1Minus -
      (CorrectedLQOppStd0.startU u true + evenOff u true true) = _
  rw [hO, hP]
  cases h : W1Odd u <;>
    simp [CorrectedLQOppStd0.startU, q0Off, offsetQ0, altOff, coeffOff, altQ0Coeff, h
      ] <;> apply Prod.ext <;> simp <;> ring

/-- The positive stem is disjoint from the physical minus even-register
copy of the opposite tile. -/
theorem stem_avoids_minus_even (v : Word) (z : Site)
    (hz : let u := v ++ [Digit.one]
      z - (CorrectedLQOppStd0.startU u true + evenOff u true true) ∈ oddTile v) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    z - (CorrectedLQ.offQ w false + q0Off u .q1Minus) ∉ evenTile v := by
  dsimp only
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let p := (parentsAt u).odd
  let q := (parentsAt u).even
  let a := vP1 u
  let b := vP2 u
  let e := vQ1 u
  let s := CorrectedLQOppStd0.startU u true + evenOff u true true
  let t := z - s
  let y := z - (CorrectedLQ.offQ w false + q0Off u .q1Minus)
  let Δ := if W1Odd u then (3 : ℤ) • b - a else (2 : ℤ) • a + (3 : ℤ) • b - e
  have hr : regsAt u = (some v, some v) := ConnectedAltL.regs_snoc_one v
  have hp : p = fracOdd v := (WeakStepAssembly.regsAt_parents u).1 v (by rw [hr])
  have hq : q = fracEven v := (WeakStepAssembly.regsAt_parents u).2 v (by rw [hr])
  have hp' : 0 < p.num ∧ p.num < p.den := by
    rw [hp]
    exact SiteHullOdd.curO_pos_lt v
  have hq' : 0 < q.num ∧ q.num < q.den := by
    rw [hq]
    exact SiteHullEven.curE_pos_lt v
  have hd := (parentsAt_valid u).unit_det
  have hdet : p.den * q.num - p.num * q.den = 1 ∨ p.den * q.num - p.num * q.den = -1 := by
    dsimp [Fraction.det] at hd
    rcases hd with h | h
    · right; nlinarith only [h]
    · left; nlinarith only [h]
  have hframe : CorrectedLQ.offQ w false + q0Off u .q1Minus - s = Δ := minus_even_offset v
  have ht : CorrectedCellsBands.Band (2 * p.den, 2 * p.num)
      (p.num - p.den, p.num + p.den) 0 0 t := by
    have h := (CorrectedCellsBands.odd_band v t).1 hz
    change CorrectedCellsBands.Band (texV1Odd (fracOdd v)) (texV2 (fracOdd v)) 0 0 t at h
    rw [← hp] at h
    exact h
  intro hy
  have hy' : y ∈ evenTile v := hy
  have hband : CorrectedCellsBands.Band (q.den, q.num) (q.num - q.den, q.num + q.den) 0 0 y := by
    have h := (CorrectedCellsBands.even_band v y).1 hy'
    change CorrectedCellsBands.Band (texV1Even (fracEven v)) (texV2 (fracEven v)) 0 0 y at h
    rw [← hq] at h
    exact h
  have hbox := AltPieces.inH_box (SiteInduction.curE v)
    (SiteHullEven.curE_pos_lt v).1 (SiteHullEven.curE_pos_lt v).2 y
    ((SubEvenCopy.mem_evenTile_iff v y).1 hy')
  have hpar := SiteHullEven.curE_even v
  have hmu : SiteInduction.muOf (SiteInduction.curE v) = 1 := H3Data.muOf_of_even _ hpar
  rw [hmu] at hbox
  have hxy : q.num - q.den ≤ y.1 ∧ y.1 ≤ q.den + 1 := by
    rw [hq]
    change (SiteInduction.curE v).num - (SiteInduction.curE v).den ≤ y.1 ∧
      y.1 ≤ (SiteInduction.curE v).den + 1
    exact ⟨hbox.1, by simpa only [one_mul] using hbox.2.1⟩
  have hpos : t = y + Δ := by
    dsimp [t, y]
    rw [← hframe]
    abel
  have heA : a = ((2 * p.den, 2 * p.num) : Site) := by rfl
  have heB : b = ((p.num - p.den, p.num + p.den) : Site) := by rfl
  have heQ : e = ((q.den, q.num) : Site) := by rfl
  apply stem_minus_even_band_disjoint p.den p.num q.den q.num (by omega) hp'.2 hq'.1 hq'.2 hdet
    (W1Odd u) t y ht hband hxy
  simpa only [Δ, heA, heB, heQ] using hpos

/-- The positive stem meets the opposite tile only through the selected
positive even-register copy. -/
theorem stem_opposite_only_row (v : Word) (hv : ¬ IsBase v) (z : Site)
    (hs : let u := v ++ [Digit.one]
      z - (CorrectedLQOppStd0.startU u true + evenOff u true true) ∈ oddTile v)
    (hp : let u := v ++ [Digit.one]
      z - CorrectedLQ.offQ (u ++ [Digit.three]) false ∈ evenTile u) :
    let u := v ++ [Digit.one]
    z - (CorrectedLQ.offQ (u ++ [Digit.three]) false + q0Off u .q1Plus) ∈ evenTile v := by
  have h := stem_opposite_even_copies v hv z hs hp
  exact h.resolve_right (stem_avoids_minus_even v z hs)

/-- The physical positive stem meets the opposite entry only on the
selected even-register piece. -/
theorem physical_stem_opposite_only_row (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    ∀ z ∈ (physicalStem f v).placed, z ∈ P.placed → z ∈ (physicalRow f v).placed := by
  dsimp only
  let u := v ++ [Digit.one]
  let w := u ++ [Digit.three]
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  have hvlen : v.length < w.length := by simp [u, w]
  have ho : (f v).tOdd.dom = oddTile v := by
    rw [(WeakStepAssembly.slice_domains D f v (hg v hvlen).1).1, hS]
    rfl
  have he : (f v).tEven.dom = evenTile v := CorrectedLQFam.tEven_dom D hS f v (hg v hvlen).1
  intro z hzS hzP
  have hc := physical_stem_opposite_even_copies D hS f v hv hg z hzS hzP
  rcases hc with h | h
  · exact h
  · have hs := JointRot.mem_placed.mp hzS
    change z - (CorrectedLQOppStd0.startU u true + evenOff u true true) ∈ (f v).tOdd.dom at hs
    rw [ho] at hs
    have hm := JointRot.mem_placed.mp h
    change z - (CorrectedLQ.offQ w false + q0Off u .q1Minus) ∈ (f v).tEven.dom at hm
    rw [he] at hm
    exact False.elim (stem_avoids_minus_even v z hs hm)

/-- On the full positive stem overlap the two actual entries differ by
one constant. -/
theorem physical_stem_value_comparison (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (f : Word → JSlice) (v : Word) (hv : ¬ IsBase v)
    (hg : GoodBelow D f (((v ++ [Digit.one]) ++ [Digit.three]).length)) :
    let u := v ++ [Digit.one]
    let w := u ++ [Digit.three]
    let L := outer f u true true
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    ∃ C : ℤ, ∀ z ∈ (physicalStem f v).placed, z ∈ P.placed →
      pieceVal L z - pieceVal P z = C := by
  obtain ⟨_, _, C, hC⟩ := stem_head_row_comparison D f v hv hg
  refine ⟨C, fun z hs hp => hC z ?_ (Or.inl hs)⟩
  exact physical_stem_opposite_only_row D hS f v hv hg z hs hp

end FLatticePaper.Tiles.LOppAltZeroExitOneCover
