import FLatticePaper.Tiles.CorrectedCellsBands

/-! Determinant tests for adjacent even tiles in a two-prefix family. -/

namespace FLatticePaper.Tiles.CorrectedLQLastHeadSubArithmetic

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open CorrectedCellsBands

/-- Horizontal period of the even tile. -/
def horiz (d n : ℤ) : Site := (1 + 2*n*d, 1 + (2*d-2)*n)

/-- Vertical period of the even tile. -/
def vert (d n : ℤ) : Site := (-2*n, 2 + 2*n*(2*d-1))

/-- The area of the period parallelogram. -/
def area (d n : ℤ) : ℤ := 2 + 8*d*n + (8*d^2-4)*n^2

/-- The four faces of the even tile in the pure-two sector. -/
theorem band_iff (d n : ℤ) (hd : 2 ≤ d) (hn : 1 ≤ n) (a b : ℤ) :
    Band (horiz d n) (vert d n) 0 0 (a,b) ↔
    let q := b-a+n*(2*d*b-(2*d-2)*a)
    let t := (2*d-1)*a+b
    let v := 2*a+2*n*t
    let M := area d n
    if (a+b)%2=1 then
      -(1+2*n*d) ≤ q ∧ q ≤ M-(1+(2*d-2)*n) ∧
        2*n ≤ v ∧ v ≤ M+2+2*n*(2*d-3)
    else
      -2*(1+(2*d-2)*n) ≤ q ∧ q ≤ M-2*n ∧
        0 ≤ v ∧ v ≤ M+2+2*n*(2*d-2) := by
  have hs : ¬ 3*(1+(2*d-2)*n) ≤ 1+2*n*d := by
    have h := mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ 2*d-3 by omega)
    nlinarith
  have ht : 3*(2*n) ≤ 2+2*n*(2*d-1) := by
    have h := mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ d-2 by omega)
    nlinarith
  by_cases hp : (a+b)%2=1 <;>
    simp [Band, allowances, probe, oddSite, horiz, vert, cross, mulI, area, hp, hs, ht] <;>
    ring_nf <;> constructor <;> rintro ⟨h1,h2,h3,h4⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem left_face (n a t e : ℤ) (hn : 1 ≤ n)
    (hfar : a ≤ -3 → t ≤ 0) (he : e = 0 ∨ e = 1) (hpar : (t-e)%2=0)
    (hfull : 0 ≤ a+(n+1)*(t-e)) : 0 ≤ a+n*(t-e) := by
  by_cases hp : 0 < t-e
  · have ht : 2 ≤ t-e := by omega
    have ha' : -2 ≤ a := by
      by_contra! hh
      have := hfar (by omega)
      omega
    have hprod := mul_nonneg (show 0 ≤ n-1 by omega) (show 0 ≤ t-e-2 by omega)
    nlinarith
  · have hprod : 0 ≤ -(t-e) := by omega
    nlinarith

set_option maxHeartbeats 400000 in
/-- The smaller even band contains the portion of the larger band satisfying the head bounds. -/
theorem band_step (d n a b : ℤ) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hlo : 0 ≤ b-a) (hhi : b-a ≤ 4*d+2)
    (hpl : 0 ≤ 2*d*b-(2*d-2)*a)
    (hph : 2*d*b-(2*d-2)*a ≤ 8*d^2-2)
    (ha : a ≤ 0) (ht : (2*d-1)*a+b ≤ 2*d-2)
    (hfar : a ≤ -3 → (2*d-1)*a+b ≤ 0)
    (hfull : Band (horiz d (n+1)) (vert d (n+1)) 0 0 (a,b)) :
    Band (horiz d n) (vert d n) 0 0 (a,b) := by
  have nn : 0 ≤ n := by omega
  have hn2 : 0 ≤ n^2-n := by nlinarith
  have hd2 : 0 ≤ 8*d^2-4 := by nlinarith [sq_nonneg (d-2)]
  have hprod := mul_nonneg nn (sub_nonneg.mpr hph)
  have hprod' := mul_nonneg nn hpl
  have hsq := mul_nonneg hd2 hn2
  have hsq' := mul_nonneg hd2 (sq_nonneg n)
  have hdm := mul_nonneg nn (show 0 ≤ d-2 by omega)
  have hdt := mul_nonneg nn (show 0 ≤ 2*d-2-((2*d-1)*a+b) by omega)
  have hdu := mul_nonneg nn (show 0 ≤ 2*d-3 by omega)
  have hqlo : 0 ≤ b-a+n*(2*d*b-(2*d-2)*a) := by nlinarith
  have hqhi : b-a+n*(2*d*b-(2*d-2)*a) ≤ area d n-(1+(2*d-2)*n) := by
    dsimp [area]
    nlinarith
  have hqhi' : b-a+n*(2*d*b-(2*d-2)*a) ≤ area d n-2*n := by nlinarith
  have hvhi : 2*a+2*n*((2*d-1)*a+b) ≤ area d n := by
    dsimp [area]
    nlinarith
  have hpar : (((2*d-1)*a+b)-(a+b))%2=0 := by
    have e : ((2*d-1)*a+b)-(a+b)=2*((d-1)*a) := by ring
    rw [e, Int.mul_emod]
    simp
  rw [band_iff d (n+1) hd (by omega)] at hfull
  rw [band_iff d n hd hn]
  dsimp only at hfull ⊢
  by_cases hp : (a+b)%2=1
  · rw [if_pos hp] at hfull ⊢
    have he : (((2*d-1)*a+b)-1)%2=0 := by omega
    have hleft : 0 ≤ a+(n+1)*(((2*d-1)*a+b)-1) := by nlinarith [hfull.2.2.1]
    have hleft' := left_face n a ((2*d-1)*a+b) 1 hn hfar (Or.inr rfl) he hleft
    refine ⟨?_, hqhi, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
  · rw [if_neg hp] at hfull ⊢
    have he : ((2*d-1)*a+b)%2=0 := by omega
    have hleft : 0 ≤ a+(n+1)*((2*d-1)*a+b) := by nlinarith [hfull.2.2.1]
    have hleft' := left_face n a ((2*d-1)*a+b) 0 hn hfar (Or.inl rfl) (by simpa using he) (by simpa using hleft)
    refine ⟨?_, hqhi', ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith

end FLatticePaper.Tiles.CorrectedLQLastHeadSubArithmetic
