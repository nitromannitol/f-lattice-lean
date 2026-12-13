import FLatticePaper.Tiles.CorrectedLQBaseHeadShort
import FLatticePaper.Tiles.CorrectedLQFam

/-! # The last even head at a `2^m 1` prefix

The overlap of the last elongated head with the adjacent alternate copy lies in the even tile.
-/

namespace FLatticePaper.Tiles.CorrectedLQBaseLastHead

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps LCorrecRecursion
open CorrectedLQBaseHeadShort CorrectedCellsBands CorrectedEvenPlacement
open FLatticePaper.Tiles.SiteStrings (halfTurn halfTurnCentre)

/-- A transverse lower face is nonnegative when the corresponding two probe values are nonnegative. -/
theorem cross_nonneg_of_band (a b z : Site) (hb : b.1 ≤ 0) (hb' : 0 ≤ b.2+2*b.1)
    (h : Band a b 0 0 z) : 0 ≤ cross z b := by
  have lower := h.2.2.1
  cases ho : oddSite z
  · simp only [allowances, ho, Bool.not_false, probe, if_true] at lower
    simp only [cross, mulI, Prod.fst_add, Prod.snd_add] at lower
    dsimp at lower
    linarith
  · simp only [allowances, ho, Bool.not_true, probe, Bool.false_eq_true, if_false] at lower
    split_ifs at lower <;> simp only [cross, mulI, Prod.fst_add, Prod.snd_add] at lower <;>
      dsimp at lower <;> linarith

/-- The upper transverse estimates at the last elongated index. -/
theorem transverse_upper_last (d n a b t : ℤ) (hd : 3 ≤ d) (hn : 1 ≤ n)
    (ha : a ≤ d+1) (hb : b ≤ 3*d-4) (ht : t ≤ d-3)
    (teq : t = d*(a-d-1)+b-d+1) :
    (2*(n+1)*t-2*(a-d-1)+4*n ≤ 2*(d-2+n*(d-1))) ∧
    (d%2=1 → t%2=1 →
      2*(n+1)*t-2*(a-d-1)+4*n ≤ 2*(n+1)*(d-4)+4*n+2) := by
  have h := transverse_upper d n (2*n-1) a b t hd hn (by omega) ha hb ht teq
  constructor
  · linarith [h.1]
  · intro hdodd htodd
    have h' := h.2 hdodd htodd
    linarith

/-- The adjacent translate forces the first coordinate of the base head to be at least `d`. -/
theorem first_coord_of_overlap (d n a b : ℤ) (hd : 3 ≤ d) (hn : 1 ≤ n)
    (hb : b ≤ 3*d-4)
    (hx : 0 ≤ 2*(n+1)*(d*(a-d-1)+b-d+1)-2*(a-d-1)+4*n-2) : d ≤ a := by
  by_contra h
  have ha : a ≤ d-1 := by omega
  let s : ℤ := d-a-1
  have hs : 0 ≤ s := by dsimp [s]; omega
  have ht : d*(a-d-1)+b-d+1 ≤ -3-d*s := by
    dsimp [s]
    nlinarith [hb]
  have hp : 0 ≤ 2*(n+1)*(-3-d*s-(d*(a-d-1)+b-d+1)) :=
    mul_nonneg (by omega) (by linarith)
  have hq : 0 ≤ (2*(n+1)*d-2)*s := by
    apply mul_nonneg _ hs
    have hdn := mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ d-3 by omega)
    nlinarith
  dsimp [s] at hp hq
  nlinarith [hp,hq,hx]

/-- Once the first coordinate is at least `d`, the upper horizontal face has the required margin. -/
theorem horizontal_upper_last (d n a b : ℤ) (hd : 3 ≤ d) (hn : 1 ≤ n)
    (ha : d ≤ a) (hb : b ≤ 3*d-4) :
    let p := d+n*(d+1)
    let q := d-2+n*(d-1)
    let c := d^2+d-2+n*(d^2+2*d-1)
    let h := p*(b-d+1)-q*(a-d-1)
    p+q ≤ 2*c-2*p-h := by
  dsimp only
  have hp : 0 ≤ d+n*(d+1) := by
    have h := mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ d+1 by omega)
    nlinarith
  have hq : 0 ≤ d-2+n*(d-1) := by
    have h := mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ d-1 by omega)
    nlinarith
  have hp' := mul_nonneg hp (show 0 ≤ 3*d-4-b by omega)
  have hq' := mul_nonneg hq (show 0 ≤ a-d by omega)
  nlinarith [hp',hq']

set_option maxHeartbeats 600000 in
/-- The last-head determinant inequalities when the adjacent translate has nonnegative transverse determinant. -/
theorem last_scalar_bounds (m : ℕ) (n : ℤ) (hn : 1 ≤ n) (z : Site)
    (hz : z ∈ altOddT (List.replicate m Digit.two))
    (overlap : let d : ℤ := 2*(m : ℤ)+3
      let t := d*(z.1-d-1)+z.2-d+1
      0 ≤ 2*(n+1)*t-2*(z.1-d-1)+4*n-2) :
    let d : ℤ := 2*(m : ℤ)+3
    let p := d+n*(d+1)
    let q := d-2+n*(d-1)
    let c := d^2+d-2+n*(d^2+2*d-1)
    let total := 2*(n+1)*c-2*p
    let h := p*(z.2-d+1)-q*(z.1-d-1)
    let t := d*(z.1-d-1)+z.2-d+1
    let horizontal := h+2*n*c
    let transverse := total+2*(n+1)*t-2*(z.1-d-1)+4*n
    0 ≤ horizontal ∧ horizontal ≤ total-q ∧ horizontal ≤ total-(p-q) ∧
      0 ≤ transverse ∧ p-q ≤ transverse ∧ (d=3 → 3*q-p ≤ transverse) ∧
      transverse ≤ total+2*q ∧
      (t%2=1 → transverse ≤ total+3*q-p) ∧
      (d=3 → t%2=1 → transverse ≤ total+p-q) := by
  dsimp only
  let d : ℤ := 2*(m : ℤ)+3
  have hd : 3 ≤ d := by dsimp [d]; omega
  have hdodd : d%2=1 := by dsimp [d]; omega
  have bounds := head_transverse_bounds m z hz
  have horiz := head_horizontal_bounds m n (by omega) z hz
  change -1 ≤ z.1 ∧ z.1 ≤ d+1 ∧ z.2 ≤ 3*d-4 ∧
    -(d^2+2*d-1) ≤ d*(z.1-d-1)+z.2-d+1 ∧
      d*(z.1-d-1)+z.2-d+1 ≤ d-3 at bounds
  change -4*d-4-2*(d+1)*n ≤
      (d+n*(d+1))*(z.2-d+1)-(d-2+n*(d-1))*(z.1-d-1) ∧
    (d+n*(d+1))*(z.2-d+1)-(d-2+n*(d-1))*(z.1-d-1) ≤
      2*d^2+2*d+(2*d^2+2*d-2)*n at horiz
  change 0 ≤ 2*(n+1)*(d*(z.1-d-1)+z.2-d+1)-2*(z.1-d-1)+4*n-2 at overlap
  obtain ⟨_, ha, hb, ht₀, ht₁⟩ := bounds
  have ha' := first_coord_of_overlap d n z.1 z.2 hd hn hb overlap
  have upperH := horizontal_upper_last d n z.1 z.2 hd hn ha' hb
  have lowerH := horizontal_bounds d n (2*n-1)
    ((d+n*(d+1))*(z.2-d+1)-(d-2+n*(d-1))*(z.1-d-1))
    hd hn (by omega) (by omega) horiz.1 horiz.2
  have lowerT := transverse_lower d n (2*n) z.1 (d*(z.1-d-1)+z.2-d+1)
    hd hn (by omega) ha ht₀
  have upperT := transverse_upper_last d n z.1 z.2 (d*(z.1-d-1)+z.2-d+1)
    hd hn ha hb ht₁ rfl
  have hc : 0 ≤ d^2+d-2+n*(d^2+2*d-1) := by
    have hp := mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ d^2+2*d-1 by nlinarith)
    nlinarith
  have hp : 0 ≤ d+n*(d+1) := by
    have h := mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ d+1 by omega)
    nlinarith
  have hq : 0 ≤ d-2+n*(d-1) := by
    have h := mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ d-1 by omega)
    nlinarith
  dsimp only at lowerH lowerT upperH
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [lowerH.1,hc]
  · nlinarith [upperH,hp,hq]
  · nlinarith [upperH,hp,hq]
  · nlinarith only [lowerT.1]
  · nlinarith only [lowerT.2.1]
  · intro he
    have h := lowerT.2.2 he
    nlinarith [h]
  · nlinarith [upperT.1]
  · intro ht
    have h := upperT.2 hdodd ht
    nlinarith [h]
  · intro he ht
    have h := upperT.2 hdodd ht
    have hmul : n*(d-3)=0 := by
      change d = 3 at he
      simp [he]
    nlinarith [h,hmul]

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
/-- At the last index, an adjacent translate in the full-tile band forces the head point into the band. -/
theorem last_scalar_band (m : ℕ) (n : ℤ) (hn : 1 ≤ n)
    (z : Site) (hz : z ∈ altOddT (List.replicate m Digit.two))
    (overlap : let d : ℤ := 2*(m : ℤ)+3
      let a : Site := (d+1,d-1)
      let b : Site := (-1,d)
      let u : Site := (d+n*(d+1), d-2+n*(d-1))
      let v : Site := (-2-2*n, 2*d-2+2*n*d)
      Band u v 0 0 (z-a+(2*n-1) • b)) :
    let d : ℤ := 2*(m : ℤ)+3
    let a : Site := (d+1,d-1)
    let b : Site := (-1,d)
    let u : Site := (d+n*(d+1), d-2+n*(d-1))
    let v : Site := (-2-2*n, 2*d-2+2*n*d)
    Band u v 0 0 (z+u-a+(2*n) • b) := by
  let j : ℤ := 2*n
  let d : ℤ := 2*(m : ℤ)+3
  let a : Site := (d+1,d-1)
  let b : Site := (-1,d)
  let u : Site := (d+n*(d+1), d-2+n*(d-1))
  let v : Site := (-2-2*n, 2*d-2+2*n*d)
  let y := z+u-a+j • b
  let p := d+n*(d+1)
  let q := d-2+n*(d-1)
  let c := d^2+d-2+n*(d^2+2*d-1)
  let total := 2*(n+1)*c-2*p
  let h := p*(z.2-d+1)-q*(z.1-d-1)
  let t := d*(z.1-d-1)+z.2-d+1
  change CorrectedCellsBands.Band u v 0 0 y
  have hd : 3 ≤ d := by dsimp [d]; omega
  change Band u v 0 0 (z-a+(2*n-1) • b) at overlap
  have hv₁ : v.1 ≤ 0 := by dsimp [v]; omega
  have hv₂ : 0 ≤ v.2+2*v.1 := by
    dsimp [v]
    have hp := mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ d-2 by omega)
    nlinarith
  have hcross := cross_nonneg_of_band u v (z-a+(2*n-1) • b) hv₁ hv₂ overlap
  have hcross_eq : cross (z-a+(2*n-1) • b) v =
      2*(n+1)*t-2*(z.1-d-1)+4*n-2 := by
    simp only [cross, v, a, b, t, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_mk, zsmul_eq_mul, Int.cast_id]
    ring
  rw [hcross_eq] at hcross
  have H := last_scalar_bounds m n hn z hz hcross
  change 0 ≤ h+2*n*c ∧ h+2*n*c ≤ total-q ∧ h+2*n*c ≤ total-(p-q) ∧
    0 ≤ total+2*(n+1)*t-2*(z.1-d-1)+4*n ∧
    p-q ≤ total+2*(n+1)*t-2*(z.1-d-1)+4*n ∧
    (d=3 → 3*q-p ≤ total+2*(n+1)*t-2*(z.1-d-1)+4*n) ∧
    total+2*(n+1)*t-2*(z.1-d-1)+4*n ≤ total+2*q ∧
    (t%2=1 → total+2*(n+1)*t-2*(z.1-d-1)+4*n ≤ total+3*q-p) ∧
    (d=3 → t%2=1 → total+2*(n+1)*t-2*(z.1-d-1)+4*n ≤ total+p-q) at H
  obtain ⟨hq₀,hq₁,hq₂,hl₀,hl₁,hl₃,hu,hodd,hodd₃⟩ := H
  have hcoord : y.1+y.2 = t+2*(-z.1*(m : ℤ)-z.1+j*(m : ℤ)+j+
      2*(m : ℤ)^2+2*(m : ℤ)*n+8*(m : ℤ)+3*n+6) := by
    dsimp [y,u,a,b,t,d]
    ring
  have parity : (y.1+y.2)%2=t%2 := by
    rw [hcoord, Int.add_emod, Int.mul_emod]
    simp
  have hsectorU : ¬ 3*u.2 ≤ u.1 := by
    dsimp [u]
    have hp := mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ 2*d-4 by omega)
    nlinarith
  have hp : 0 ≤ p := by
    dsimp [p]
    have hprod := mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ d+1 by omega)
    nlinarith
  have hq : 0 ≤ q := by
    dsimp [q]
    have hprod := mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ d-1 by omega)
    nlinarith
  by_cases ht : t%2=1
  · have ho : CorrectedCellsBands.oddSite y = true := by
      simp [CorrectedCellsBands.oddSite, parity, ht]
    have upper := hodd ht
    by_cases hm : m=0
    · have he : d=3 := by simp [d, hm]
      have lower := hl₃ he
      have upper' := hodd₃ he ht
      have hs : ¬ 3*(CorrectedCellsBands.transverse v).2 ≤ (CorrectedCellsBands.transverse v).1 := by
        dsimp [CorrectedCellsBands.transverse, v]
        rw [he]
        omega
      simp only [CorrectedCellsBands.Band, CorrectedCellsBands.allowances, ho, Bool.not_true]
      simp only [CorrectedCellsBands.probe, Bool.false_eq_true, if_false, if_true, hs]
      simp [CorrectedCellsBands.cross, mulI, u, v, y, a, b]
      dsimp only [p,q,c,total,h,t] at hp hq₀ hq₁ lower upper'
      refine ⟨?_, ?_, ?_, ?_⟩
      · nlinarith only [hp, hq₀]
      · nlinarith only [hq₁]
      · nlinarith only [lower]
      · nlinarith only [upper']
    · have hd5 : 5 ≤ d := by
        have hm' : (1 : ℤ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
        dsimp [d]
        omega
      have hs : 3*(CorrectedCellsBands.transverse v).2 ≤ (CorrectedCellsBands.transverse v).1 := by
        dsimp [CorrectedCellsBands.transverse, v]
        have hp' := mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ d-3 by omega)
        nlinarith
      simp only [CorrectedCellsBands.Band, CorrectedCellsBands.allowances, ho, Bool.not_true]
      simp only [CorrectedCellsBands.probe, Bool.false_eq_true, if_false, if_true, hs]
      simp [CorrectedCellsBands.cross, mulI, u, v, y, a, b]
      dsimp only [p,q,c,total,h,t] at hp hq₀ hq₁ hl₁ upper
      refine ⟨?_, ?_, ?_, ?_⟩
      · nlinarith only [hp, hq₀]
      · nlinarith only [hq₁]
      · nlinarith only [hl₁]
      · nlinarith only [upper]
  · have ho : CorrectedCellsBands.oddSite y = false := by
      simp [CorrectedCellsBands.oddSite, parity, ht]
    simp only [CorrectedCellsBands.Band, CorrectedCellsBands.allowances, ho, Bool.not_false]
    simp only [CorrectedCellsBands.probe, Bool.false_eq_true, if_false, if_true, hsectorU]
    simp [CorrectedCellsBands.cross, mulI, u, v, y, a, b]
    dsimp only [p,q,c,total,h,t] at hq hq₀ hq₂ hl₀ hu
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith only [hq, hq₀]
    · nlinarith only [hq₂]
    · nlinarith only [hl₀]
    · nlinarith only [hu]

/-- The positive adjacent offset is the full horizontal period plus the head step. -/
theorem adj_alt_plus (u : Word) (m : ℕ)
    (pre : stripTrailing Digit.three u = List.replicate m Digit.two ++ [Digit.one]) :
    CorrectedLQ.adjAlt (u ++ [Digit.three]) true = (periods u).fullU+(periods u).b := by
  have phase := (LBaseHeads.pre_facts u m pre).2.1
  have ev := JointRot.strip_append_replicate Digit.three u
  have ew : stripTrailing Digit.three u ++
      List.replicate (trailingCount Digit.three u+1) Digit.three = u ++ [Digit.three] := by
    rw [List.replicate_succ', ← List.append_assoc, ev]
  obtain ⟨_,b,c,_⟩ := ew ▸ CorrectedHeadColumn.three_periods
    (stripTrailing Digit.three u) (trailingCount Digit.three u+1)
  simp only [CorrectedLQ.adjAlt, ConnectedAltL.W1Odd_snoc_three, phase, if_true,
    SurgicalDict.altShifts, b, c]
  rfl

/-- The last positive head belongs to the even tile at every point of its adjacent overlap. -/
theorem positive_inside (u : Word) (m : ℕ)
    (pre : stripTrailing Digit.three u = List.replicate m Digit.two ++ [Digit.one])
    (y : Site) (hy : y ∈ (eHead u true (CorrectedLQFam.lastIdx u)).placed)
    (hx : y-CorrectedLQ.adjAlt (u ++ [Digit.three]) true ∈ evenTile u) :
    y ∈ evenTile u := by
  let d : ℤ := 2*(m : ℤ)+3
  let n : ℤ := (trailingCount Digit.three u : ℤ)+1
  let g := periods u
  let z := y-ConnectedAltL.eHeadPos u true (CorrectedLQFam.lastIdx u)
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hz : z ∈ altOddT (List.replicate m Digit.two) :=
    (mem_head_iff u m pre true (CorrectedLQFam.lastIdx u) y).mp hy
  have eq : y = z+g.fullU-g.a+(2*n) • g.b := by
    dsimp [z,g,periods,stemPrefix,CorrectedEvenPlacement.length,n]
    rw [positive_offset u m pre]
    simp only [CorrectedLQFam.lastIdx, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      add_smul, one_smul]
    ext <;> simp <;> ring
  have overlap_eq : y-(g.fullU+g.b) = z-g.a+(2*n-1) • g.b := by
    rw [eq]
    simp only [sub_smul, one_smul]
    abel
  have hx' := hx
  rw [adj_alt_plus u m pre] at hx'
  have band := (CorrectedPlacedSources.full_band u _).mp hx'
  change Band g.fullU g.fullV 0 0 (y-(g.fullU+g.b)) at band
  rw [overlap_eq] at band
  obtain ⟨a,b,c,e⟩ := LBaseHeads.pre_vecs u m pre
  have ga : g.a = (d+1,d-1) := by
    dsimp [g,periods,stemPrefix]
    rw [a]
    ext <;> simp [d] <;> ring
  have gb : g.b = (-1,d) := by
    dsimp [g,periods,stemPrefix]
    rw [b]
  have gu : g.fullU = (d+n*(d+1),d-2+n*(d-1)) := by
    change vQ1 (stripTrailing Digit.three u) + n • vP1 (stripTrailing Digit.three u) = _
    rw [c, a]
    apply Prod.ext <;>
      simp only [d, Prod.smul_mk, Prod.fst_add, Prod.snd_add, zsmul_eq_mul, Int.cast_id] <;> ring
  have gv : g.fullV = (-2-2*n,2*d-2+2*n*d) := by
    change vQ2 (stripTrailing Digit.three u) + (2*n) • vP2 (stripTrailing Digit.three u) = _
    rw [e, b]
    apply Prod.ext <;> simp [d, LBaseHeads.step, Prod.smul_mk] <;> ring
  rw [ga,gb,gu,gv] at band
  have H := last_scalar_band m n hn z hz band
  apply (CorrectedPlacedSources.full_band u y).mpr
  change Band g.fullU g.fullV 0 0 y
  rw [eq,ga,gb,gu,gv]
  exact H

private theorem centre_even (u : Word) :
    halfTurnCentre (evenTile u) = TileHalfTurnStd.cEven ((parentsAt u).current .even) := by
  rw [SiteHullEven.centre_even]
  ext <;> simp [SiteInduction.curE, TileHalfTurnStd.cEven, texV1Even, texV2]; ring

/-- The two adjacent offsets are opposite. -/
theorem adj_alt_false (u : Word) :
    CorrectedLQ.adjAlt (u ++ [Digit.three]) false = -CorrectedLQ.adjAlt (u ++ [Digit.three]) true := by
  simp only [CorrectedLQ.adjAlt, Bool.false_eq_true, if_false, if_true]

/-- The negative-sign last-head inclusion follows from the positive-sign inclusion. -/
theorem negative_of_positive (u : Word) (m : ℕ)
    (pre : stripTrailing Digit.three u = List.replicate m Digit.two ++ [Digit.one])
    (positive : ∀ y ∈ (eHead u true (CorrectedLQFam.lastIdx u)).placed,
      y-CorrectedLQ.adjAlt (u ++ [Digit.three]) true ∈ evenTile u → y ∈ evenTile u) :
    ∀ y ∈ (eHead u false (CorrectedLQFam.lastIdx u)).placed,
      y-CorrectedLQ.adjAlt (u ++ [Digit.three]) false ∈ evenTile u → y ∈ evenTile u := by
  intro y hy hx
  let c := TileHalfTurnStd.cEven ((parentsAt u).current .even)
  have hy' : c-y ∈ (eHead u true (CorrectedLQFam.lastIdx u)).placed :=
    head_reflect u m pre _ y hy
  have hx' := MarksIn.halfTurn_evenTile u _ hx
  have hxc : c-y-CorrectedLQ.adjAlt (u ++ [Digit.three]) true ∈ evenTile u := by
    have eq : halfTurn (evenTile u) (y-CorrectedLQ.adjAlt (u ++ [Digit.three]) false) =
        c-y-CorrectedLQ.adjAlt (u ++ [Digit.three]) true := by
      simp only [halfTurn, centre_even, adj_alt_false, c]
      ext <;> simp <;> ring
    rwa [eq] at hx'
  have h := positive (c-y) hy' hxc
  have h' := MarksIn.halfTurn_evenTile u _ h
  have eq : halfTurn (evenTile u) (c-y) = y := by
    simp only [halfTurn, centre_even, c]
    ext <;> simp
  rwa [eq] at h'

/-- The last elongated head lies in the even tile wherever it meets the adjacent alternate copy. -/
theorem last_head_inside (u : Word) (m : ℕ)
    (pre : stripTrailing Digit.three u = List.replicate m Digit.two ++ [Digit.one])
    (plus : Bool) (y : Site) (hy : y ∈ (eHead u plus (CorrectedLQFam.lastIdx u)).placed)
    (hx : y-CorrectedLQ.adjAlt (u ++ [Digit.three]) plus ∈ evenTile u) : y ∈ evenTile u := by
  cases plus
  · exact negative_of_positive u m pre (positive_inside u m pre) y hy hx
  · exact positive_inside u m pre y hy hx

end FLatticePaper.Tiles.CorrectedLQBaseLastHead
