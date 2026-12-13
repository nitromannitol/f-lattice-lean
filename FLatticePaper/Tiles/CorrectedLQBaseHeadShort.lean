import FLatticePaper.Tiles.LBaseHeads
import FLatticePaper.Tiles.LSlotShort
import FLatticePaper.Tiles.LPairBase

/-! # Base heads of the short even correction

The base alternate head is centrally symmetric.  At a prefix `2^m 1`, the placed heads are its translates,
and containment of the positive heads in the even tile implies containment of the negative heads.
-/

namespace FLatticePaper.Tiles.CorrectedLQBaseHeadShort

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps LCorrecRecursion
open FLatticePaper.Tiles.ConnectedAltL (eHeadPos)
open FLatticePaper.Tiles.SiteStrings (halfTurn halfTurnCentre)

abbrev eHead := JointRot.eHead cellData (fun v => domOdo (oddTile v))
  (fun v => domOdo (evenTile v)) (fun v => domOdo (altOddT v)) (fun v => domOdo (altEvenT v))

/-- The base alternate odd tile is invariant under its half-turn. -/
theorem head_half_turn (m : ℕ) (z : Site) (hz : z ∈ altOddT (List.replicate m Digit.two)) :
    altD (List.replicate m Digit.two) true - z ∈ altOddT (List.replicate m Digit.two) := by
  rw [BaseTileProps.altD_two_true]
  rw [LBaseHeads.mem_head] at hz ⊢
  obtain ⟨x,y⟩ := z
  dsimp only [Prod.fst_sub, Prod.snd_sub, AltRotBase.boxP, AltRotBase.nearP] at hz ⊢
  have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  obtain ⟨box, h⟩ := hz
  constructor
  · omega
  · rcases h with h | h | h | h | h | h
    all_goals omega

/-- Scalar bounds on a base head in the frame of its first parent vector. -/
theorem head_bounds (m : ℕ) (z : Site) (hz : z ∈ altOddT (List.replicate m Digit.two)) :
    let d : ℤ := (m : ℤ) + 2
    let x := z - ((2 * d, 2 * d - 4) : Site)
    let t : ℤ := (2 * d - 1) * x.1 + x.2
    0 ≤ x.2 - x.1 ∧ x.2 - x.1 ≤ 4 * d + 2 ∧
    0 ≤ 2 * d * x.2 - (2 * d - 2) * x.1 ∧
      2 * d * x.2 - (2 * d - 2) * x.1 ≤ 8 * d^2 - 2 ∧
    x.1 ≤ 0 ∧ t ≤ 2 * d - 2 ∧ (x.1 ≤ -3 → t ≤ 0) := by
  dsimp only
  have hs := LBaseHeads.head_strip m z hz
  have hl := LPairBase.lam_alt_twos m z hz
  have ht := LDisjointBase.head_s_twos m z hz
  rw [LDisjointBase.bO_twos] at ht
  have hm := (LBaseHeads.mem_head m z).1 hz
  have hn : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  obtain ⟨a,b⟩ := z
  simp only [Prod.fst_sub, Prod.snd_sub, CorrectedCellsBands.cross] at hs hl ht ⊢
  have hb : a ≤ 2 * (m : ℤ) + 4 ∧ b ≤ 6 * (m : ℤ) + 5 := by
    obtain ⟨_, h⟩ := hm
    dsimp only [AltRotBase.nearP] at h
    rcases h with h | h | h | h | h | h <;> omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · nlinarith [hl.1]
  constructor
  · nlinarith [hl.2]
  constructor
  · omega
  constructor
  · nlinarith [ht.2]
  · intro ha
    nlinarith [mul_nonneg (show 0 ≤ 2 * (m : ℤ) + 3 by omega)
      (show 0 ≤ -(a - (2 * ((m : ℤ) + 2))) - 3 by omega)]

/-- The transverse coordinate and the coordinate bounds of a base head. -/
theorem head_transverse_bounds (m : ℕ) (z : Site)
    (hz : z ∈ altOddT (List.replicate m Digit.two)) :
    let d : ℤ := 2 * (m : ℤ) + 3
    let t := d * (z.1 - d - 1) + z.2 - d + 1;
    -1 ≤ z.1 ∧ z.1 ≤ d + 1 ∧ z.2 ≤ 3 * d - 4 ∧
      -(d^2 + 2*d - 1) ≤ t ∧ t ≤ d - 3 := by
  dsimp only
  have hs := LDisjointBase.head_s_twos m z hz
  rw [LDisjointBase.bO_twos] at hs
  have hb := head_bounds m z hz
  have hm := (LBaseHeads.mem_head m z).1 hz
  have hn : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  obtain ⟨a,b⟩ := z
  simp only [CorrectedCellsBands.cross, Prod.fst_sub, Prod.snd_sub] at hs hb ⊢
  have coords : -1 ≤ a ∧ a ≤ 2 * (m : ℤ) + 4 ∧ b ≤ 3 * (2 * (m : ℤ) + 3) - 4 := by
    obtain ⟨_, h⟩ := hm
    dsimp only [AltRotBase.nearP] at h
    rcases h with h | h | h | h | h | h <;> omega
  rcases hb with ⟨_, _, _, _, _, ht, _⟩
  rcases coords with ⟨ha, ha', hb'⟩
  refine ⟨ha, ha', hb', ?_, ?_⟩ <;> nlinarith [hs.1, ht]

/-- The base head gives the horizontal determinant bounds before translation along the column. -/
theorem head_horizontal_bounds (m : ℕ) (n : ℤ) (hn : 0 ≤ n) (z : Site)
    (hz : z ∈ altOddT (List.replicate m Digit.two)) :
    let d : ℤ := 2 * (m : ℤ) + 3
    let h := (d+n*(d+1))*(z.2-d+1) - (d-2+n*(d-1))*(z.1-d-1);
    -4*d-4-2*(d+1)*n ≤ h ∧ h ≤ 2*d^2+2*d+(2*d^2+2*d-2)*n := by
  dsimp only
  have strip := LBaseHeads.head_strip m z hz
  have lam := LPairBase.lam_alt_twos m z hz
  have coords := head_transverse_bounds m z hz
  have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  obtain ⟨a,b⟩ := z
  simp only [CorrectedCellsBands.cross] at lam
  dsimp only at strip coords ⊢
  have lower_a : -(2*(2*(m : ℤ)+3)+2) ≤
      (2*(m : ℤ)+4)*b-(2*(m : ℤ)+2)*a := by nlinarith [lam.1]
  have upper_a : (2*(m : ℤ)+4)*b-(2*(m : ℤ)+2)*a ≤
      2*(2*(m : ℤ)+3)^2+2*(2*(m : ℤ)+3)-2 := by nlinarith [lam.2]
  have lower_mul := mul_nonneg hn (sub_nonneg.mpr lower_a)
  have upper_mul := mul_nonneg hn (sub_nonneg.mpr upper_a)
  have strip_lower := mul_nonneg (show 0 ≤ 2*(m : ℤ)+3 by omega)
    (show 0 ≤ b-a+4 by omega)
  have strip_upper := mul_nonneg (show 0 ≤ 2*(m : ℤ)+3 by omega)
    (show 0 ≤ 2*(2*(m : ℤ)+3)-(b-a) by omega)
  constructor <;> nlinarith [lower_mul, upper_mul, strip_lower, strip_upper, coords.1, coords.2.1]

/-- Upper transverse determinant estimates, including the parity improvement on odd sites. -/
theorem transverse_upper (d n j a b t : ℤ) (hd : 3 ≤ d) (hn : 1 ≤ n)
    (hj : j ≤ 2*n-1) (ha : a ≤ d+1) (hb : b ≤ 3*d-4)
    (ht : t ≤ d-3) (teq : t = d*(a-d-1)+b-d+1) :
    (2*(n+1)*t-2*(a-d-1)+2*j ≤ 2*(d-2+n*(d-1))-2) ∧
    (d%2=1 → t%2=1 →
      2*(n+1)*t-2*(a-d-1)+2*j ≤ 2*(n+1)*(d-4)+4*n) := by
  let s : ℤ := max 0 (d-a)
  have hs : 0 ≤ s := le_max_left 0 (d-a)
  have hsx : -(a-d-1) ≤ 1+s := by
    have h : d-a ≤ s := le_max_right 0 (d-a)
    omega
  have hs_bound : t ≤ d-3-d*s := by
    by_cases h : d ≤ a
    · have h0 : s = 0 := by simp [s, max_eq_left (show d-a ≤ 0 by omega)]
      rw [h0]
      simpa using ht
    · have h0 : s = d-a := by simp [s, max_eq_right (show 0 ≤ d-a by omega)]
      rw [h0]
      nlinarith [teq, hb]
  have hs_prod : 0 ≤ (d*(n+1)-1)*s := by
    apply mul_nonneg _ hs
    have hprod := mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ d-3 by omega)
    nlinarith
  have upper_prod : 0 ≤ (n+1)*(d-3-d*s-t) :=
    mul_nonneg (by omega) (by linarith)
  constructor
  · nlinarith [hsx, hs_prod, upper_prod]
  · intro hdodd htodd
    have hs_odd : t ≤ d-4-s := by
      by_cases h : s = 0
      · rw [h] at hs_bound ⊢
        have hde : (d-3)%2=0 := by omega
        omega
      · have hs1 : 1 ≤ s := by omega
        have hp : s+1 ≤ d*s := by nlinarith
        linarith
    have odd_prod : 0 ≤ (n+1)*(d-4-s-t) :=
      mul_nonneg (by omega) (by linarith)
    have hns : 0 ≤ n*s := mul_nonneg (by omega) hs
    nlinarith [hsx, odd_prod, hns]

/-- The two horizontal determinant faces for the short range of head indices. -/
theorem horizontal_bounds (d n j h : ℤ) (hd : 3 ≤ d) (hn : 1 ≤ n)
    (hj₀ : 1 ≤ j) (hj₁ : j ≤ 2*n-1)
    (hl : -4*d-4-2*(d+1)*n ≤ h)
    (hu : h ≤ 2*d^2+2*d+(2*d^2+2*d-2)*n) :
    let p := d+n*(d+1)
    let q := d-2+n*(d-1)
    let c := d^2+d-2+n*(d^2+2*d-1)
    let total := 2*(n+1)*c-2*p
    0 ≤ h+j*c ∧ h+j*c ≤ total-q ∧ h+j*c ≤ total-(p-q) := by
  dsimp only
  have dc : 0 ≤ d^2+2*d-1 := by nlinarith
  have nc : 0 ≤ (n-1)*(d^2+2*d-1) := mul_nonneg (by omega) dc
  have hc : 0 ≤ d^2+d-2+n*(d^2+2*d-1) := by nlinarith
  have hlow₀ : 0 ≤ (d-3)*(2*d+3) := mul_nonneg (by omega) (by omega)
  have hlow₁ : 0 ≤ (n-1)*(d^2-3) := mul_nonneg (by omega) (by nlinarith)
  have hhigh₀ : 0 ≤ (d-2)*(2*d+3) := mul_nonneg (by omega) (by omega)
  have hhigh₁ : 0 ≤ (n-1)*((d-1)*(d+2)) :=
    mul_nonneg (by omega) (mul_nonneg (by omega) (by omega))
  have hhigh₂ : 0 ≤ (d-3)*(2*d+7) := mul_nonneg (by omega) (by omega)
  have hhigh₃ : 0 ≤ (n-1)*(d^2+2*d-5) := mul_nonneg (by omega) (by nlinarith)
  have hp : 0 ≤ (j-1)*(d^2+d-2+n*(d^2+2*d-1)) := mul_nonneg (by omega) hc
  have hq : 0 ≤ (2*n-1-j)*(d^2+d-2+n*(d^2+2*d-1)) := mul_nonneg (by omega) hc
  constructor
  · nlinarith [hl, hp, hlow₀, hlow₁]
  constructor
  · nlinarith [hu, hq, hhigh₀, hhigh₁]
  · nlinarith [hu, hq, hhigh₂, hhigh₃]

/-- The lower transverse determinant face for both possible odd-site sectors. -/
theorem transverse_lower (d n j a t : ℤ) (hd : 3 ≤ d) (hn : 1 ≤ n)
    (hj : 1 ≤ j) (ha : a ≤ d+1) (ht : -(d^2+2*d-1) ≤ t) :
    let p := d+n*(d+1)
    let q := d-2+n*(d-1)
    let c := d^2+d-2+n*(d^2+2*d-1)
    let total := 2*(n+1)*c-2*p
    let value := total+2*(n+1)*t-2*(a-d-1)+2*j
    0 ≤ value ∧ p-q ≤ value ∧ (d=3 → 3*q-p ≤ value) := by
  dsimp only
  have hk : 0 ≤ d^2+2*d-1 := by nlinarith
  have hprod : 0 ≤ (n-1)*(d^2+2*d-1) := mul_nonneg (by omega) hk
  have hdprod : 0 ≤ (d-2)*(d+2) := mul_nonneg (by omega) (by omega)
  have hc : d+2 ≤ d^2+d-2+n*(d^2+2*d-1)-(d^2+2*d-1) := by
    nlinarith [hprod, hdprod]
  have hcprod := mul_nonneg (show 0 ≤ 2*(n+1) by omega) (sub_nonneg.mpr hc)
  have htprod := mul_nonneg (show 0 ≤ 2*(n+1) by omega) (show 0 ≤ t+(d^2+2*d-1) by omega)
  constructor
  · nlinarith [hcprod, htprod]
  constructor
  · nlinarith [hcprod, htprod]
  · intro he
    subst d
    nlinarith [hcprod, htprod]

/-- The determinant inequalities for a short positive head, including both odd transverse sectors. -/
theorem scalar_bounds (m : ℕ) (n j : ℤ) (hn : 1 ≤ n) (hj₀ : 1 ≤ j) (hj₁ : j ≤ 2*n-1)
    (z : Site) (hz : z ∈ altOddT (List.replicate m Digit.two)) :
    let d : ℤ := 2*(m : ℤ)+3
    let p := d+n*(d+1)
    let q := d-2+n*(d-1)
    let c := d^2+d-2+n*(d^2+2*d-1)
    let total := 2*(n+1)*c-2*p
    let h := p*(z.2-d+1)-q*(z.1-d-1)
    let t := d*(z.1-d-1)+z.2-d+1
    let horizontal := h+j*c
    let transverse := total+2*(n+1)*t-2*(z.1-d-1)+2*j
    0 ≤ horizontal ∧ horizontal ≤ total-q ∧ horizontal ≤ total-(p-q) ∧
      0 ≤ transverse ∧ p-q ≤ transverse ∧ (d=3 → 3*q-p ≤ transverse) ∧
      transverse ≤ total+2*q-2 ∧
      (t%2=1 → transverse ≤ total+3*q-p-2) ∧
      (d=3 → t%2=1 → transverse ≤ total+p-q-2) := by
  dsimp only
  let d : ℤ := 2*(m : ℤ)+3
  have hd : 3 ≤ d := by dsimp [d]; omega
  have hdodd : d%2=1 := by dsimp [d]; omega
  have hb := head_transverse_bounds m z hz
  have hh := head_horizontal_bounds m n (by omega) z hz
  change -1 ≤ z.1 ∧ z.1 ≤ d+1 ∧ z.2 ≤ 3*d-4 ∧
    -(d^2+2*d-1) ≤ d*(z.1-d-1)+z.2-d+1 ∧
      d*(z.1-d-1)+z.2-d+1 ≤ d-3 at hb
  change -4*d-4-2*(d+1)*n ≤
      (d+n*(d+1))*(z.2-d+1)-(d-2+n*(d-1))*(z.1-d-1) ∧
    (d+n*(d+1))*(z.2-d+1)-(d-2+n*(d-1))*(z.1-d-1) ≤
      2*d^2+2*d+(2*d^2+2*d-2)*n at hh
  obtain ⟨_, ha, hb, ht₀, ht₁⟩ := hb
  have hor := horizontal_bounds d n j
    ((d+n*(d+1))*(z.2-d+1)-(d-2+n*(d-1))*(z.1-d-1)) hd hn hj₀ hj₁ hh.1 hh.2
  have low := transverse_lower d n j z.1 (d*(z.1-d-1)+z.2-d+1) hd hn hj₀ ha ht₀
  have high := transverse_upper d n j z.1 z.2 (d*(z.1-d-1)+z.2-d+1)
    hd hn hj₁ ha hb ht₁ rfl
  dsimp only at hor low
  refine ⟨hor.1, hor.2.1, hor.2.2, low.1, low.2.1, low.2.2, ?_, ?_, ?_⟩
  · nlinarith [high.1]
  · intro hp
    have h := high.2 hdodd hp
    nlinarith [h]
  · intro he hp
    have h := high.2 hdodd hp
    have hmul : n*(d-3)=0 := by
      change d = 3 at he
      simp [he]
    nlinarith [h, hmul]

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
/-- The translated base head lies in the explicit full-tile band throughout the short range. -/
theorem scalar_band (m : ℕ) (n j : ℤ) (hn : 1 ≤ n) (hj₀ : 1 ≤ j) (hj₁ : j ≤ 2*n-1)
    (z : Site) (hz : z ∈ altOddT (List.replicate m Digit.two)) :
    let d : ℤ := 2*(m : ℤ)+3
    let a : Site := (d+1,d-1)
    let b : Site := (-1,d)
    let u : Site := (d+n*(d+1), d-2+n*(d-1))
    let v : Site := (-2-2*n, 2*d-2+2*n*d)
    CorrectedCellsBands.Band u v 0 0 (z+u-a+j • b) := by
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
  have H := scalar_bounds m n j hn hj₀ hj₁ z hz
  change 0 ≤ h+j*c ∧ h+j*c ≤ total-q ∧ h+j*c ≤ total-(p-q) ∧
    0 ≤ total+2*(n+1)*t-2*(z.1-d-1)+2*j ∧
    p-q ≤ total+2*(n+1)*t-2*(z.1-d-1)+2*j ∧
    (d=3 → 3*q-p ≤ total+2*(n+1)*t-2*(z.1-d-1)+2*j) ∧
    total+2*(n+1)*t-2*(z.1-d-1)+2*j ≤ total+2*q-2 ∧
    (t%2=1 → total+2*(n+1)*t-2*(z.1-d-1)+2*j ≤ total+3*q-p-2) ∧
    (d=3 → t%2=1 → total+2*(n+1)*t-2*(z.1-d-1)+2*j ≤ total+p-q-2) at H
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

/-- The positive head offset in the parent frame. -/
theorem positive_offset (u : Word) (m : ℕ)
    (pre : stripTrailing Digit.three u = List.replicate m Digit.two ++ [Digit.one]) (i : ℕ) :
    eHeadPos u true i = vQ1 (stripTrailing Digit.three u) +
      (trailingCount Digit.three u : ℤ) • vP1 (stripTrailing Digit.three u) +
      ((i : ℤ) + 1) • vP2 (stripTrailing Digit.three u) := by
  obtain ⟨_, ho, hs, _⟩ := LBaseHeads.pre_facts u m pre
  simp only [eHeadPos, evenLInitOff, q0Off, SurgicalDict.offsetQ0, ho, hs, evenKCoeff,
    Bool.false_eq_true, if_false, if_true, altOff, SurgicalAlt.coeffOff]
  ext <;> simp <;> ring

/-- A placed head is precisely the base alternate odd tile at its head offset. -/
theorem mem_head_iff (u : Word) (m : ℕ)
    (pre : stripTrailing Digit.three u = List.replicate m Digit.two ++ [Digit.one])
    (plus : Bool) (i : ℕ) (y : Site) :
    y ∈ (eHead u plus i).placed ↔ y - eHeadPos u plus i ∈ altOddT (List.replicate m Digit.two) := by
  have regs := (LBaseHeads.pre_facts u m pre).2.2.2
  rw [JointRot.mem_placed]
  change y - eHeadPos u plus i ∈ headE (stripTrailing Digit.three u) ↔ _
  simp only [headE, regs, SurgicalWeak.regOdo, domOdo]

private theorem centre_even (u : Word) :
    halfTurnCentre (evenTile u) = TileHalfTurnStd.cEven ((parentsAt u).current .even) := by
  rw [SiteHullEven.centre_even]
  ext <;> simp [SiteInduction.curE, TileHalfTurnStd.cEven, texV1Even, texV2]; ring

/-- Reflection exchanges the two placed heads at the same index. -/
theorem head_reflect (u : Word) (m : ℕ)
    (pre : stripTrailing Digit.three u = List.replicate m Digit.two ++ [Digit.one])
    (i : ℕ) (y : Site) (hy : y ∈ (eHead u false i).placed) :
    TileHalfTurnStd.cEven ((parentsAt u).current .even) - y ∈ (eHead u true i).placed := by
  rw [mem_head_iff u m pre] at hy ⊢
  have h := head_half_turn m (y - eHeadPos u false i) hy
  have off := TileHalfTurnL.eHead_rel u (List.replicate m Digit.two) Digit.one (by decide) pre i
  have eq : TileHalfTurnStd.cEven ((parentsAt u).current .even) - y - eHeadPos u true i =
      altD (List.replicate m Digit.two) true - (y - eHeadPos u false i) := by
    rw [off]
    abel
  rwa [eq]

/-- Containment of a positive head implies containment of the negative head at the same index. -/
theorem negative_inside_of_positive (u : Word) (m : ℕ)
    (pre : stripTrailing Digit.three u = List.replicate m Digit.two ++ [Digit.one]) (i : ℕ)
    (hplus : ∀ y ∈ (eHead u true i).placed, y ∈ evenTile u) :
    ∀ y ∈ (eHead u false i).placed, y ∈ evenTile u := by
  intro y hy
  have h := hplus _ (head_reflect u m pre i y hy)
  have h' := MarksIn.halfTurn_evenTile u _ h
  rw [show halfTurn (evenTile u) (TileHalfTurnStd.cEven ((parentsAt u).current .even) - y) = y from by
    simp only [halfTurn, centre_even]
    ext <;> simp] at h'
  exact h'

/-- A band containment for the translated base head gives physical positive-head containment. -/
theorem positive_inside_of_band (u : Word) (m : ℕ)
    (pre : stripTrailing Digit.three u = List.replicate m Digit.two ++ [Digit.one]) (i : ℕ)
    (band : ∀ z ∈ altOddT (List.replicate m Digit.two),
      let g := CorrectedEvenPlacement.periods u
      CorrectedCellsBands.Band g.fullU g.fullV 0 0
        (z+g.fullU-g.a+((i : ℤ)+1) • g.b)) :
    ∀ y ∈ (eHead u true i).placed, y ∈ evenTile u := by
  intro y hy
  let g := CorrectedEvenPlacement.periods u
  have hz : y-eHeadPos u true i ∈ altOddT (List.replicate m Digit.two) :=
    (mem_head_iff u m pre true i y).mp hy
  have hb := band (y-eHeadPos u true i) hz
  change CorrectedCellsBands.Band g.fullU g.fullV 0 0
    (y-eHeadPos u true i+g.fullU-g.a+((i : ℤ)+1) • g.b) at hb
  have eq : y-eHeadPos u true i+g.fullU-g.a+((i : ℤ)+1) • g.b = y := by
    rw [positive_offset u m pre i]
    dsimp only [g, CorrectedEvenPlacement.periods, CorrectedEvenPlacement.length,
      CorrectedEvenPlacement.stemPrefix]
    simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    abel
  rw [eq] at hb
  exact (CorrectedPlacedSources.full_band u y).mpr hb

/-- The same band containment gives both signs of the head at the same index. -/
theorem inside_of_band (u : Word) (m : ℕ)
    (pre : stripTrailing Digit.three u = List.replicate m Digit.two ++ [Digit.one]) (i : ℕ)
    (band : ∀ z ∈ altOddT (List.replicate m Digit.two),
      let g := CorrectedEvenPlacement.periods u
      CorrectedCellsBands.Band g.fullU g.fullV 0 0
        (z+g.fullU-g.a+((i : ℤ)+1) • g.b)) :
    ∀ plus : Bool, ∀ y ∈ (eHead u plus i).placed, y ∈ evenTile u := by
  intro plus
  cases plus
  · exact negative_inside_of_positive u m pre i (positive_inside_of_band u m pre i band)
  · exact positive_inside_of_band u m pre i band

/-- Every short head at a `2^m 1` prefix lies in the even tile, for either sign. -/
theorem short_inside (u : Word) (m : ℕ)
    (pre : stripTrailing Digit.three u = List.replicate m Digit.two ++ [Digit.one]) (i : ℕ)
    (hi : i < 2 * trailingCount Digit.three u + 1) (plus : Bool) :
    ∀ y ∈ (eHead u plus i).placed, y ∈ evenTile u := by
  apply inside_of_band u m pre i ?_ plus
  intro z hz
  let d : ℤ := 2*(m : ℤ)+3
  let n : ℤ := (trailingCount Digit.three u : ℤ)+1
  let j : ℤ := (i : ℤ)+1
  let g := CorrectedEvenPlacement.periods u
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hj₀ : 1 ≤ j := by dsimp [j]; omega
  have hj₁ : j ≤ 2*n-1 := by dsimp [j,n]; omega
  have H := scalar_band m n j hn hj₀ hj₁ z hz
  change CorrectedCellsBands.Band (d+n*(d+1),d-2+n*(d-1))
    (-2-2*n,2*d-2+2*n*d) 0 0
    (z+(d+n*(d+1),d-2+n*(d-1))-(d+1,d-1)+j • ((-1,d) : Site)) at H
  obtain ⟨a,b,c,e⟩ := LBaseHeads.pre_vecs u m pre
  have ga : g.a = (d+1,d-1) := by
    dsimp [g, CorrectedEvenPlacement.periods, CorrectedEvenPlacement.stemPrefix]
    rw [a]
    ext <;> simp [d] <;> ring
  have gb : g.b = (-1,d) := by
    dsimp [g, CorrectedEvenPlacement.periods, CorrectedEvenPlacement.stemPrefix]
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
  change CorrectedCellsBands.Band g.fullU g.fullV 0 0
    (z+g.fullU-g.a+((i : ℤ)+1) • g.b)
  rw [ga,gb,gu,gv]
  exact H

/-- The short heads at the word `2^m 1 3^k` are contained in its even tile. -/
theorem short_inside_replicate (m k i : ℕ) (hi : i < 2*k+1) (plus : Bool) :
    let u := List.replicate m Digit.two ++ [Digit.one] ++ List.replicate k Digit.three
    ∀ y ∈ (eHead u plus i).placed, y ∈ evenTile u := by
  let u := List.replicate m Digit.two ++ [Digit.one] ++ List.replicate k Digit.three
  have pre : stripTrailing Digit.three u = List.replicate m Digit.two ++ [Digit.one] :=
    JointRot.strip_of_defined Digit.three Digit.one (by decide) (List.replicate m Digit.two) k
  have count_rep (r : ℕ) :
      trailingCount Digit.three
        ((List.replicate m Digit.two ++ [Digit.one]) ++ List.replicate r Digit.three) = r := by
    induction r with
    | zero => simp [JointRot.trailingCount_snoc]
    | succ r ih =>
      rw [List.replicate_succ', ← List.append_assoc, JointRot.trailingCount_snoc, ih]
      simp
  have hk : trailingCount Digit.three u = k := count_rep k
  apply short_inside u m pre i _ plus
  rw [hk]
  exact hi

end FLatticePaper.Tiles.CorrectedLQBaseHeadShort
