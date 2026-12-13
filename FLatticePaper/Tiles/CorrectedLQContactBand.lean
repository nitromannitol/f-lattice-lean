import FLatticePaper.Tiles.CorrectedCellsBands
import FLatticePaper.Tiles.LDisjointArith

/-! # Sites for the contact of the last head with the adjacent even copy

These sites depend only on the even tile and its odd parent. The unit Farey
determinant gives the two possible transverse displacements. -/

namespace FLatticePaper.Tiles.CorrectedLQContactBand

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily CorrectedCellsBands

private theorem band_of_even_site (d n : ℤ) (hd : 0 ≤ n) (hnd : n ≤ d) (z : Site)
    (hz : oddSite z = false)
    (hlo : 0 ≤ cross (d,n) z)
    (hhi₁ : cross (d,n) z ≤ cross (d,n) (n-d,n+d) - 2*n)
    (hhi₂ : cross (d,n) z ≤ cross (d,n) (n-d,n+d) - (d-n))
    (hleft : 0 ≤ cross z (n-d,n+d))
    (hright : cross z (n-d,n+d) ≤ cross (d,n) (n-d,n+d) + 2*n) :
    Band (d,n) (n-d,n+d) 0 0 z := by
  unfold Band allowances
  rw [hz]
  simp only [probe, Bool.false_eq_true, if_false, Bool.not_false, if_true,
    Int.natCast_zero, zero_mul, add_zero]
  split_ifs
  all_goals simp only [cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, mulI,
    mul_zero, mul_one, sub_zero, add_zero, zero_mul] at *
  all_goals exact ⟨by nlinarith only [hnd, hd, hlo],
    by nlinarith only [hhi₁,hhi₂], by nlinarith only [hleft], by nlinarith only [hright]⟩

/-- The even tile contains the three sites used to produce the last-head contacts. -/
theorem contact_points (u : Word) (hp : 1 ≤ (parentsAt u).odd.num) :
    let U := texV1Even (SiteInduction.curE u)
    let B := vP2 u
    (W1Odd u = true → U+B ∈ evenTile u) ∧
    (W1Odd u = false → ((2 : ℤ) • B + (1,-1) ∈ evenTile u) ∧ (U+B+(1,-1) ∈ evenTile u)) := by
  let p := (parentsAt u).odd
  let r := (parentsAt u).even
  let q := SiteInduction.curE u
  let d := q.den
  let n := q.num
  let U : Site := (d,n)
  let B := texV2 p
  let V : Site := (n-d,n+d)
  let W := texV2 r
  let c : Site := (1,-1)
  let M := cross U V
  let s := cross U B
  let t := cross U W
  change (W1Odd u = true → U+B ∈ evenTile u) ∧
    (W1Odd u = false → ((2 : ℤ) • B + c ∈ evenTile u) ∧ (U+B+c ∈ evenTile u))
  have hp' := (parentsAt_valid u).odd_bounds
  have hr := (parentsAt_valid u).even_bounds
  have hrd : 0 < r.den := hr.1
  have hrn : 0 ≤ r.num := hr.2.1
  change 1 ≤ p.num at hp
  have ⟨hn, hnd⟩ := (parentsAt_valid u).current_interior .even
  change 0 < n at hn
  change n < d at hnd
  have hn2 : 2 ≤ n := by
    rw [show n = 2*p.num+r.num by simp [n,q,p,r,Parents.current,Parents.combine]]
    exact (by omega : 2 ≤ 2*p.num+r.num)
  have hb : 3 ≤ p.num+p.den := by
    have hpnd : p.num ≤ p.den := hp'.2.2
    have hlt : p.num < p.den := by
      by_contra hnot
      have he : p.num=p.den := by omega
      have hpar := (parentsAt_valid u).odd_parity
      change (p.num+p.den)%2=1 at hpar
      omega
    omega
  have hsStrong : d+n ≤ s := by
    simp only [s, cross, U, B, texV2]
    nlinarith only [mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ p.num+p.den-2 by omega),
      mul_nonneg hn.le (show 0 ≤ p.den-p.num from sub_nonneg.mpr hp'.2.2), hnd]
  have ht : 0 ≤ t := by
    simp only [t, cross, U, W, texV2]
    nlinarith only [mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ r.num+r.den by omega),
      mul_nonneg hn.le (sub_nonneg.mpr hr.2.2)]
  have hv : V = (2 : ℤ) • B + W := by
    apply Prod.ext <;>
      simp [V, d, n, q, p, r, B, W, texV2, Parents.current, Parents.combine] <;> ring
  have hM : M = 2*s+t := by
    dsimp only [M, s, t]
    rw [hv]
    simp [cross, zsmul_eq_mul]
    ring
  have hdet : cross B V = if W1Odd u then 2 else -2 := by
    have h : cross B V = 2 * p.det r := by
      simp [B,V,n,d,q,p,r,cross,texV2,Fraction.det,Parents.current,Parents.combine]
      ring
    rw [h, show p.det r = _ from LDisjointArith.det_u u]
    cases W1Odd u <;> decide
  have hpar : (d+n)%2=0 := by
    have h := SiteHullEven.curE_even u
    change (n+d)%2=0 at h
    omega
  have h₁ : oddSite (U+B) = false := by
    simp only [U, B, texV2, oddSite, Prod.fst_add, Prod.snd_add, decide_eq_false_iff_not]
    omega
  have h₂ : oddSite ((2 : ℤ) • B+c) = false := by
    have he : (2 : ℤ) • B+c = (2*(p.num-p.den)+1,2*(p.num+p.den)-1) := by
      apply Prod.ext <;> simp [B,c,texV2,sub_eq_add_neg]
    rw [he]
    simp only [oddSite, decide_eq_false_iff_not]
    omega
  have h₃ : oddSite (U+B+c) = false := by
    simp only [U, B, c, texV2, oddSite, Prod.fst_add, Prod.snd_add, decide_eq_false_iff_not]
    omega
  have hh₁ : cross U (U+B) = s := by simp [s, cross]; ring
  have hh₂ : cross U ((2 : ℤ) • B+c) = 2*s-(d+n) := by
    simp [s, U, c, cross, zsmul_eq_mul]
    ring
  have hh₃ : cross U (U+B+c) = s-(d+n) := by simp [s, U, c, cross]; ring
  have hv₁ : cross (U+B) V = M + cross B V := by simp [M, cross]; ring
  have hv₂ : cross ((2 : ℤ) • B+c) V = 2*(cross B V)+2*n := by
    simp [c,V,cross,zsmul_eq_mul]
    ring
  have hv₃ : cross (U+B+c) V = M + cross B V + 2*n := by simp [c,V,M,cross]; ring
  simp only [even_band]
  change (W1Odd u = true → Band U V 0 0 (U+B)) ∧
    (W1Odd u = false → Band U V 0 0 ((2 : ℤ) • B+c) ∧ Band U V 0 0 (U+B+c))
  have hM0 : 0 ≤ M := by omega
  constructor
  · intro ho
    have he : cross B V = 2 := by simpa [ho] using hdet
    apply band_of_even_site d n hn.le hnd.le _ h₁
    · rw [hh₁]; omega
    · change cross U (U+B) ≤ M-2*n
      rw [hh₁]; omega
    · change cross U (U+B) ≤ M-(d-n)
      rw [hh₁]; omega
    · rw [hv₁,he]; omega
    · change cross (U+B) V ≤ M+2*n
      rw [hv₁,he]; omega
  · intro ho
    have he : cross B V = -2 := by simpa [ho] using hdet
    constructor
    · apply band_of_even_site d n hn.le hnd.le _ h₂
      · rw [hh₂]; omega
      · change cross U ((2 : ℤ) • B+c) ≤ M-2*n
        rw [hh₂]; omega
      · change cross U ((2 : ℤ) • B+c) ≤ M-(d-n)
        rw [hh₂]; omega
      · rw [hv₂,he]; omega
      · change cross ((2 : ℤ) • B+c) V ≤ M+2*n
        rw [hv₂,he]; omega
    · apply band_of_even_site d n hn.le hnd.le _ h₃
      · rw [hh₃]; omega
      · change cross U (U+B+c) ≤ M-2*n
        rw [hh₃]; omega
      · change cross U (U+B+c) ≤ M-(d-n)
        rw [hh₃]; omega
      · rw [hv₃,he]; omega
      · change cross (U+B+c) V ≤ M+2*n
        rw [hv₃,he]; omega

end FLatticePaper.Tiles.CorrectedLQContactBand
