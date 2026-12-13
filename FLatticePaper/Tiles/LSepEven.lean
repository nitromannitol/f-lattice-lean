import FLatticePaper.Tiles.LSepOdd

/-! # The separations of the even L-corrections by the t-coordinate of the odd register

For `w = v s 3^k` (`s = 1, 2`, the even parent of `v` not `1/1`), in the coordinate `t = t_p`, `p = p₀(v)` the odd register of the
prefix: the stems are copies of `T(p)` at one level, the heads copies of `T̂(p)` (the odd alternate tile of `v`) stepping by `∓T_p`,
and the bridge a copy of `T(q)`. Margins `le_*` (positive polynomials in the parents of `v` and the head index), and the
separations `sepE_*`. -/

namespace FLatticePaper.Tiles.LSepEven

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.SiteInduction (InH tCo sCo tOf)
open FLatticePaper.Tiles.ConnectedAltL (eStemPos eHeadPos)
open FLatticePaper.Tiles.TileHalfTurnL (eBridgePos)
open FLatticePaper.Tiles.LSepOdd (tCo_altOff)

theorem tCo_pair (f : Fraction) (a b : ℤ) : tCo f (a, b) = f.num * a - f.den * b := rfl

theorem le_SkHi_t1t (np dp nq dq i : ℤ) (h1 : 0 ≤ np) (h2 : np + 1 ≤ dp) (h3 : 1 ≤ nq) (h4 : nq + 2 ≤ dq) (hi : 1 ≤ i) :
    0 ≤ dp^2*i + 2*dp*dq*i + 2*dp*i*np + 2*dp*i*nq + 2*dp*nq - 2*dp + dq^2*i + 2*dq*i*np + 2*dq*i*nq - 2*dq*np - 2*dq - i*np^2 - 2*i*np*nq - i*nq^2 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, np = (a : ℤ) := ⟨np.toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, dp = (a : ℤ) + 1 + (b : ℤ) := ⟨(dp - 1 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, nq = 1 + (c : ℤ) := ⟨(nq - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, dq = 1 + (c : ℤ) + 2 + (g : ℤ) := ⟨(dq - 3 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, i = 1 + (h : ℤ) := ⟨(i - 1).toNat, by omega⟩
  ring_nf; positivity

theorem le_BHi_t1t (np dp nq dq i : ℤ) (h1 : 0 ≤ np) (h2 : np + 1 ≤ dp) (h3 : 1 ≤ nq) (h4 : nq + 2 ≤ dq) (hi : 1 ≤ i) :
    0 ≤ 4*dp^4*i - 4*dp^4 + 12*dp^3*dq*i - 8*dp^3*dq + 16*dp^3*i*np + 12*dp^3*i*nq - 16*dp^3*np - 4*dp^3*nq - 8*dp^3 + 13*dp^2*dq^2*i - 5*dp^2*dq^2 + 36*dp^2*dq*i*np + 26*dp^2*dq*i*nq - 28*dp^2*dq*np - 6*dp^2*dq*nq - 16*dp^2*dq + 8*dp^2*i*np^2 + 12*dp^2*i*np*nq + 3*dp^2*i*nq^2 - 8*dp^2*np^2 - 16*dp^2*np + dp^2*nq^2 - 8*dp^2*nq - 2*dp^2 + 6*dp*dq^3*i - dp*dq^3 + 26*dp*dq^2*i*np + 18*dp*dq^2*i*nq - 14*dp*dq^2*np - 2*dp*dq^2*nq - 10*dp*dq^2 + 12*dp*dq*i*np^2 + 20*dp*dq*i*np*nq + 6*dp*dq*i*nq^2 - 16*dp*dq*np^2 - 4*dp*dq*np*nq - 24*dp*dq*np + dp*dq*nq^2 - 12*dp*dq*nq - dp*dq - 16*dp*i*np^3 - 36*dp*i*np^2*nq - 26*dp*i*np*nq^2 - 6*dp*i*nq^3 + 16*dp*np^3 + 20*dp*np^2*nq + 8*dp*np^2 + 6*dp*np*nq^2 + 8*dp*np*nq - 4*dp*np + 2*dp*nq^2 - dp*nq - 2*dp + dq^4*i + 6*dq^3*i*np + 4*dq^3*i*nq - 2*dq^3*np - 2*dq^3 + 3*dq^2*i*np^2 + 6*dq^2*i*np*nq + 2*dq^2*i*nq^2 - 7*dq^2*np^2 - 3*dq^2*np*nq - 8*dq^2*np - 4*dq^2*nq - 12*dq*i*np^3 - 26*dq*i*np^2*nq - 18*dq*i*np*nq^2 - 4*dq*i*nq^3 + 12*dq*np^3 + 14*dq*np^2*nq + 8*dq*np^2 + 4*dq*np*nq^2 + 8*dq*np*nq - dq*np + 2*dq*nq^2 - dq + 4*i*np^4 + 12*i*np^3*nq + 13*i*np^2*nq^2 + 6*i*np*nq^3 + i*nq^4 - 4*np^4 - 8*np^3*nq - 5*np^2*nq^2 + 2*np^2 - np*nq^3 + np*nq - 4*np - 2*nq - 1 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, np = (a : ℤ) := ⟨np.toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, dp = (a : ℤ) + 1 + (b : ℤ) := ⟨(dp - 1 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, nq = 1 + (c : ℤ) := ⟨(nq - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, dq = 1 + (c : ℤ) + 2 + (g : ℤ) := ⟨(dq - 3 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, i = 1 + (h : ℤ) := ⟨(i - 1).toNat, by omega⟩
  ring_nf; positivity

theorem le_HH2_t1 (np dp nq dq m : ℤ) (h1 : 0 ≤ np) (h2 : np + 1 ≤ dp) (h3 : 1 ≤ nq) (h4 : nq + 2 ≤ dq) (hm : 2 ≤ m) :
    0 ≤ dp^2*m - 2*dp^2 + 2*dp*dq*m - 3*dp*dq + 2*dp*m*np + 2*dp*m*nq - 4*dp*np - dp*nq - 3*dp + dq^2*m - dq^2 + 2*dq*m*np + 2*dq*m*nq - 5*dq*np - 2*dq*nq - 3*dq - m*np^2 - 2*m*np*nq - m*nq^2 + 2*np^2 + 3*np*nq + np + nq^2 + nq - 1 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, np = (a : ℤ) := ⟨np.toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, dp = (a : ℤ) + 1 + (b : ℤ) := ⟨(dp - 1 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, nq = 1 + (c : ℤ) := ⟨(nq - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, dq = 1 + (c : ℤ) + 2 + (g : ℤ) := ⟨(dq - 3 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, m = 2 + (h : ℤ) := ⟨(m - 2).toNat, by omega⟩
  ring_nf; positivity

theorem le_SkHi_t1f (np dp nq dq i : ℤ) (h1 : 0 ≤ np) (h2 : np + 1 ≤ dp) (h3 : 1 ≤ nq) (h4 : nq + 2 ≤ dq) (hi : 1 ≤ i) :
    0 ≤ dp^2*i + 2*dp*dq*i + 2*dp*i*np + 2*dp*i*nq + 2*dp*nq - 2*dp + dq^2*i + 2*dq*i*np + 2*dq*i*nq - 2*dq*np - 2*dq - i*np^2 - 2*i*np*nq - i*nq^2 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, np = (a : ℤ) := ⟨np.toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, dp = (a : ℤ) + 1 + (b : ℤ) := ⟨(dp - 1 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, nq = 1 + (c : ℤ) := ⟨(nq - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, dq = 1 + (c : ℤ) + 2 + (g : ℤ) := ⟨(dq - 3 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, i = 1 + (h : ℤ) := ⟨(i - 1).toNat, by omega⟩
  ring_nf; positivity

theorem le_BHi_t1f (np dp nq dq i : ℤ) (h1 : 0 ≤ np) (h2 : np + 1 ≤ dp) (h3 : 1 ≤ nq) (h4 : nq + 2 ≤ dq) (hi : 1 ≤ i) :
    0 ≤ 4*dp^4*i - 4*dp^4 + 12*dp^3*dq*i - 8*dp^3*dq + 16*dp^3*i*np + 12*dp^3*i*nq - 16*dp^3*np - 8*dp^3 + 13*dp^2*dq^2*i - 5*dp^2*dq^2 + 36*dp^2*dq*i*np + 26*dp^2*dq*i*nq - 32*dp^2*dq*np - 2*dp^2*dq*nq - 16*dp^2*dq + 8*dp^2*i*np^2 + 12*dp^2*i*np*nq + 3*dp^2*i*nq^2 - 8*dp^2*np^2 + 8*dp^2*np*nq - 16*dp^2*np + 5*dp^2*nq^2 - 8*dp^2*nq + 2*dp^2 + 6*dp*dq^3*i - dp*dq^3 + 26*dp*dq^2*i*np + 18*dp*dq^2*i*nq - 18*dp*dq^2*np - dp*dq^2*nq - 10*dp*dq^2 + 12*dp*dq*i*np^2 + 20*dp*dq*i*np*nq + 6*dp*dq*i*nq^2 - 24*dp*dq*np^2 - 4*dp*dq*np*nq - 24*dp*dq*np + 3*dp*dq*nq^2 - 12*dp*dq*nq + 3*dp*dq - 16*dp*i*np^3 - 36*dp*i*np^2*nq - 26*dp*i*np*nq^2 - 6*dp*i*nq^3 + 16*dp*np^3 + 16*dp*np^2*nq + 8*dp*np^2 + 2*dp*np*nq^2 + 12*dp*np*nq + 4*dp*np - dp*nq^3 + 4*dp*nq^2 + 3*dp*nq - 2*dp + dq^4*i + 6*dq^3*i*np + 4*dq^3*i*nq - 3*dq^3*np - 2*dq^3 + 3*dq^2*i*np^2 + 6*dq^2*i*np*nq + 2*dq^2*i*nq^2 - 11*dq^2*np^2 - 5*dq^2*np*nq - 8*dq^2*np - 4*dq^2*nq + dq^2 - 12*dq*i*np^3 - 26*dq*i*np^2*nq - 18*dq*i*np*nq^2 - 4*dq*i*nq^3 + 16*dq*np^3 + 18*dq*np^2*nq + 4*dq*np^2 + 5*dq*np*nq^2 + 6*dq*np*nq + 3*dq*np + 2*dq*nq^2 + 2*dq*nq - dq + 4*i*np^4 + 12*i*np^3*nq + 13*i*np^2*nq^2 + 6*i*np*nq^3 + i*nq^4 - 4*np^4 - 8*np^3*nq - 5*np^2*nq^2 - 2*np^2 - np*nq^3 - 3*np*nq - nq^2 - 1 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, np = (a : ℤ) := ⟨np.toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, dp = (a : ℤ) + 1 + (b : ℤ) := ⟨(dp - 1 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, nq = 1 + (c : ℤ) := ⟨(nq - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, dq = 1 + (c : ℤ) + 2 + (g : ℤ) := ⟨(dq - 3 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, i = 1 + (h : ℤ) := ⟨(i - 1).toNat, by omega⟩
  ring_nf; positivity

theorem le_SkHi_t2t (np dp nq dq i : ℤ) (h1 : 0 ≤ np) (h2 : np + 1 ≤ dp) (h3 : 1 ≤ nq) (h4 : nq + 2 ≤ dq) (hi : 1 ≤ i) :
    0 ≤ dp^2*i - dp^2 + 2*dp*dq*i - dp*dq + 2*dp*i*np + 2*dp*i*nq - 2*dp*np + dp*nq - 2*dp + dq^2*i + 2*dq*i*np + 2*dq*i*nq - 3*dq*np - 2*dq - i*np^2 - 2*i*np*nq - i*nq^2 + np^2 + np*nq := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, np = (a : ℤ) := ⟨np.toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, dp = (a : ℤ) + 1 + (b : ℤ) := ⟨(dp - 1 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, nq = 1 + (c : ℤ) := ⟨(nq - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, dq = 1 + (c : ℤ) + 2 + (g : ℤ) := ⟨(dq - 3 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, i = 1 + (h : ℤ) := ⟨(i - 1).toNat, by omega⟩
  ring_nf; positivity

theorem le_BHi_t2t (np dp nq dq i : ℤ) (h1 : 0 ≤ np) (h2 : np + 1 ≤ dp) (h3 : 1 ≤ nq) (h4 : nq + 2 ≤ dq) (hi : 1 ≤ i) :
    0 ≤ dp^2*dq^2*i + 2*dp^2*dq*i*nq - dp^2*i*nq^2 + 2*dp*dq^3*i + 2*dp*dq^2*i*np + 6*dp*dq^2*i*nq + 2*dp*dq^2*nq - 2*dp*dq^2 + 4*dp*dq*i*np*nq + 2*dp*dq*i*nq^2 + 4*dp*dq*nq^2 - 4*dp*dq*nq + dp*dq - 2*dp*i*np*nq^2 - 2*dp*i*nq^3 - 2*dp*nq^3 + 2*dp*nq^2 + dp*nq + dq^4*i + 2*dq^3*i*np + 4*dq^3*i*nq - 2*dq^3*np - 2*dq^3 - dq^2*i*np^2 + 2*dq^2*i*np*nq + 2*dq^2*i*nq^2 - 4*dq^2*np*nq - 4*dq^2*nq + dq^2 - 2*dq*i*np^2*nq - 6*dq*i*np*nq^2 - 4*dq*i*nq^3 + 2*dq*np*nq^2 + dq*np + 2*dq*nq^2 + 2*dq*nq - dq + i*np^2*nq^2 + 2*i*np*nq^3 + i*nq^4 - np*nq - nq^2 - 1 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, np = (a : ℤ) := ⟨np.toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, dp = (a : ℤ) + 1 + (b : ℤ) := ⟨(dp - 1 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, nq = 1 + (c : ℤ) := ⟨(nq - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, dq = 1 + (c : ℤ) + 2 + (g : ℤ) := ⟨(dq - 3 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, i = 1 + (h : ℤ) := ⟨(i - 1).toNat, by omega⟩
  ring_nf; positivity

theorem le_HH2_t2 (np dp nq dq m : ℤ) (h1 : 0 ≤ np) (h2 : np + 1 ≤ dp) (h3 : 1 ≤ nq) (h4 : nq + 2 ≤ dq) (hm : 2 ≤ m) :
    0 ≤ dp^2*m - 2*dp^2 + 2*dp*dq*m - 3*dp*dq + 2*dp*m*np + 2*dp*m*nq - 4*dp*np - dp*nq - 3*dp + dq^2*m - dq^2 + 2*dq*m*np + 2*dq*m*nq - 5*dq*np - 2*dq*nq - 3*dq - m*np^2 - 2*m*np*nq - m*nq^2 + 2*np^2 + 3*np*nq + np + nq^2 + nq - 1 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, np = (a : ℤ) := ⟨np.toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, dp = (a : ℤ) + 1 + (b : ℤ) := ⟨(dp - 1 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, nq = 1 + (c : ℤ) := ⟨(nq - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, dq = 1 + (c : ℤ) + 2 + (g : ℤ) := ⟨(dq - 3 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, m = 2 + (h : ℤ) := ⟨(m - 2).toNat, by omega⟩
  ring_nf; positivity

theorem le_SkHi_t2f (np dp nq dq i : ℤ) (h1 : 0 ≤ np) (h2 : np + 1 ≤ dp) (h3 : 1 ≤ nq) (h4 : nq + 2 ≤ dq) (hi : 1 ≤ i) :
    0 ≤ dp^2*i - dp^2 + 2*dp*dq*i - dp*dq + 2*dp*i*np + 2*dp*i*nq - 2*dp*np + dp*nq - 2*dp + dq^2*i + 2*dq*i*np + 2*dq*i*nq - 3*dq*np - 2*dq - i*np^2 - 2*i*np*nq - i*nq^2 + np^2 + np*nq := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, np = (a : ℤ) := ⟨np.toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, dp = (a : ℤ) + 1 + (b : ℤ) := ⟨(dp - 1 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, nq = 1 + (c : ℤ) := ⟨(nq - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, dq = 1 + (c : ℤ) + 2 + (g : ℤ) := ⟨(dq - 3 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, i = 1 + (h : ℤ) := ⟨(i - 1).toNat, by omega⟩
  ring_nf; positivity

theorem le_BHi_t2f (np dp nq dq i : ℤ) (h1 : 0 ≤ np) (h2 : np + 1 ≤ dp) (h3 : 1 ≤ nq) (h4 : nq + 2 ≤ dq) (hi : 1 ≤ i) :
    0 ≤ dp^2*dq^2*i + 2*dp^2*dq*i*nq - dp^2*i*nq^2 + 2*dp*dq^3*i + 2*dp*dq^2*i*np + 6*dp*dq^2*i*nq + dp*dq^2*nq - 2*dp*dq^2 + 4*dp*dq*i*np*nq + 2*dp*dq*i*nq^2 + 2*dp*dq*nq^2 - 4*dp*dq*nq + dp*dq - 2*dp*i*np*nq^2 - 2*dp*i*nq^3 - dp*nq^3 + dp*nq + dq^4*i + 2*dq^3*i*np + 4*dq^3*i*nq - dq^3*np - 2*dq^3 - dq^2*i*np^2 + 2*dq^2*i*np*nq + 2*dq^2*i*nq^2 - 2*dq^2*np*nq - 4*dq^2*nq - 2*dq*i*np^2*nq - 6*dq*i*np*nq^2 - 4*dq*i*nq^3 + dq*np*nq^2 + 2*dq*np*nq + dq*np + 2*dq*nq^2 - dq + i*np^2*nq^2 + 2*i*np*nq^3 + i*nq^4 - np*nq - 2*nq - 1 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, np = (a : ℤ) := ⟨np.toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, dp = (a : ℤ) + 1 + (b : ℤ) := ⟨(dp - 1 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, nq = 1 + (c : ℤ) := ⟨(nq - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, dq = 1 + (c : ℤ) + 2 + (g : ℤ) := ⟨(dq - 3 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, i = 1 + (h : ℤ) := ⟨(i - 1).toNat, by omega⟩
  ring_nf; positivity

theorem le_SkHi_f1t (np dp nq dq i : ℤ) (h1 : 0 ≤ np) (h2 : np + 1 ≤ dp) (h3 : 1 ≤ nq) (h4 : nq + 2 ≤ dq) (hi : 1 ≤ i) :
    0 ≤ dp^2*i + 2*dp*dq*i + 2*dp*i*np + 2*dp*i*nq - dp*nq - 2*dp + dq^2*i + 2*dq*i*np + 2*dq*i*nq + dq*np - 2*dq - i*np^2 - 2*i*np*nq - i*nq^2 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, np = (a : ℤ) := ⟨np.toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, dp = (a : ℤ) + 1 + (b : ℤ) := ⟨(dp - 1 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, nq = 1 + (c : ℤ) := ⟨(nq - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, dq = 1 + (c : ℤ) + 2 + (g : ℤ) := ⟨(dq - 3 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, i = 1 + (h : ℤ) := ⟨(i - 1).toNat, by omega⟩
  ring_nf; positivity

theorem le_BHi_f1t (np dp nq dq i : ℤ) (h1 : 0 ≤ np) (h2 : np + 1 ≤ dp) (h3 : 1 ≤ nq) (h4 : nq + 2 ≤ dq) (hi : 1 ≤ i) :
    0 ≤ 4*dp^4*i - 4*dp^4 + 12*dp^3*dq*i - 8*dp^3*dq + 16*dp^3*i*np + 12*dp^3*i*nq - 16*dp^3*np - 12*dp^3*nq - 8*dp^3 + 13*dp^2*dq^2*i - 5*dp^2*dq^2 + 36*dp^2*dq*i*np + 26*dp^2*dq*i*nq - 20*dp^2*dq*np - 14*dp^2*dq*nq - 16*dp^2*dq + 8*dp^2*i*np^2 + 12*dp^2*i*np*nq + 3*dp^2*i*nq^2 - 8*dp^2*np^2 - 16*dp^2*np*nq - 16*dp^2*np - 7*dp^2*nq^2 - 8*dp^2*nq + 2*dp^2 + 6*dp*dq^3*i - dp*dq^3 + 26*dp*dq^2*i*np + 18*dp*dq^2*i*nq - 6*dp*dq^2*np - 4*dp*dq^2*nq - 10*dp*dq^2 + 12*dp*dq*i*np^2 + 20*dp*dq*i*np*nq + 6*dp*dq*i*nq^2 - 4*dp*dq*np*nq - 24*dp*dq*np - 3*dp*dq*nq^2 - 12*dp*dq*nq + 3*dp*dq - 16*dp*i*np^3 - 36*dp*i*np^2*nq - 26*dp*i*np*nq^2 - 6*dp*i*nq^3 + 16*dp*np^3 + 28*dp*np^2*nq + 8*dp*np^2 + 14*dp*np*nq^2 + 8*dp*np*nq + 4*dp*np + 2*dp*nq^3 + 2*dp*nq^2 + 3*dp*nq - 2*dp + dq^4*i + 6*dq^3*i*np + 4*dq^3*i*nq - 2*dq^3 + 3*dq^2*i*np^2 + 6*dq^2*i*np*nq + 2*dq^2*i*nq^2 + dq^2*np^2 + dq^2*np*nq - 8*dq^2*np - 4*dq^2*nq + dq^2 - 12*dq*i*np^3 - 26*dq*i*np^2*nq - 18*dq*i*np*nq^2 - 4*dq*i*nq^3 + 4*dq*np^3 + 6*dq*np^2*nq + 8*dq*np^2 + 2*dq*np*nq^2 + 8*dq*np*nq + 3*dq*np + 2*dq*nq^2 + 2*dq*nq - dq + 4*i*np^4 + 12*i*np^3*nq + 13*i*np^2*nq^2 + 6*i*np*nq^3 + i*nq^4 - 4*np^4 - 8*np^3*nq - 5*np^2*nq^2 - 2*np^2 - np*nq^3 - 3*np*nq - nq^2 - 1 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, np = (a : ℤ) := ⟨np.toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, dp = (a : ℤ) + 1 + (b : ℤ) := ⟨(dp - 1 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, nq = 1 + (c : ℤ) := ⟨(nq - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, dq = 1 + (c : ℤ) + 2 + (g : ℤ) := ⟨(dq - 3 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, i = 1 + (h : ℤ) := ⟨(i - 1).toNat, by omega⟩
  ring_nf; positivity

theorem le_HH2_f1 (np dp nq dq m : ℤ) (h1 : 0 ≤ np) (h2 : np + 1 ≤ dp) (h3 : 1 ≤ nq) (h4 : nq + 2 ≤ dq) (hm : 2 ≤ m) :
    0 ≤ dp^2*m - 2*dp^2 + 2*dp*dq*m - 3*dp*dq + 2*dp*m*np + 2*dp*m*nq - 4*dp*np - 3*dp*nq - 3*dp + dq^2*m - dq^2 + 2*dq*m*np + 2*dq*m*nq - 3*dq*np - 2*dq*nq - 3*dq - m*np^2 - 2*m*np*nq - m*nq^2 + 2*np^2 + 3*np*nq + np + nq^2 + nq - 1 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, np = (a : ℤ) := ⟨np.toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, dp = (a : ℤ) + 1 + (b : ℤ) := ⟨(dp - 1 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, nq = 1 + (c : ℤ) := ⟨(nq - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, dq = 1 + (c : ℤ) + 2 + (g : ℤ) := ⟨(dq - 3 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, m = 2 + (h : ℤ) := ⟨(m - 2).toNat, by omega⟩
  ring_nf; positivity

theorem le_SkHi_f1f (np dp nq dq i : ℤ) (h1 : 0 ≤ np) (h2 : np + 1 ≤ dp) (h3 : 1 ≤ nq) (h4 : nq + 2 ≤ dq) (hi : 1 ≤ i) :
    0 ≤ dp^2*i + 2*dp*dq*i + 2*dp*i*np + 2*dp*i*nq - dp*nq - 2*dp + dq^2*i + 2*dq*i*np + 2*dq*i*nq + dq*np - 2*dq - i*np^2 - 2*i*np*nq - i*nq^2 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, np = (a : ℤ) := ⟨np.toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, dp = (a : ℤ) + 1 + (b : ℤ) := ⟨(dp - 1 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, nq = 1 + (c : ℤ) := ⟨(nq - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, dq = 1 + (c : ℤ) + 2 + (g : ℤ) := ⟨(dq - 3 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, i = 1 + (h : ℤ) := ⟨(i - 1).toNat, by omega⟩
  ring_nf; positivity

theorem le_BHi_f1f (np dp nq dq i : ℤ) (h1 : 0 ≤ np) (h2 : np + 1 ≤ dp) (h3 : 1 ≤ nq) (h4 : nq + 2 ≤ dq) (hi : 1 ≤ i) :
    0 ≤ 4*dp^4*i - 4*dp^4 + 12*dp^3*dq*i - 8*dp^3*dq + 16*dp^3*i*np + 12*dp^3*i*nq - 16*dp^3*np - 8*dp^3*nq - 8*dp^3 + 13*dp^2*dq^2*i - 5*dp^2*dq^2 + 36*dp^2*dq*i*np + 26*dp^2*dq*i*nq - 24*dp^2*dq*np - 10*dp^2*dq*nq - 16*dp^2*dq + 8*dp^2*i*np^2 + 12*dp^2*i*np*nq + 3*dp^2*i*nq^2 - 8*dp^2*np^2 - 8*dp^2*np*nq - 16*dp^2*np - 3*dp^2*nq^2 - 8*dp^2*nq - 2*dp^2 + 6*dp*dq^3*i - dp*dq^3 + 26*dp*dq^2*i*np + 18*dp*dq^2*i*nq - 10*dp*dq^2*np - 3*dp*dq^2*nq - 10*dp*dq^2 + 12*dp*dq*i*np^2 + 20*dp*dq*i*np*nq + 6*dp*dq*i*nq^2 - 8*dp*dq*np^2 - 4*dp*dq*np*nq - 24*dp*dq*np - dp*dq*nq^2 - 12*dp*dq*nq - dp*dq - 16*dp*i*np^3 - 36*dp*i*np^2*nq - 26*dp*i*np*nq^2 - 6*dp*i*nq^3 + 16*dp*np^3 + 24*dp*np^2*nq + 8*dp*np^2 + 10*dp*np*nq^2 + 12*dp*np*nq - 4*dp*np + dp*nq^3 + 4*dp*nq^2 - dp*nq - 2*dp + dq^4*i + 6*dq^3*i*np + 4*dq^3*i*nq - dq^3*np - 2*dq^3 + 3*dq^2*i*np^2 + 6*dq^2*i*np*nq + 2*dq^2*i*nq^2 - 3*dq^2*np^2 - dq^2*np*nq - 8*dq^2*np - 4*dq^2*nq - 12*dq*i*np^3 - 26*dq*i*np^2*nq - 18*dq*i*np*nq^2 - 4*dq*i*nq^3 + 8*dq*np^3 + 10*dq*np^2*nq + 4*dq*np^2 + 3*dq*np*nq^2 + 6*dq*np*nq - dq*np + 2*dq*nq^2 - dq + 4*i*np^4 + 12*i*np^3*nq + 13*i*np^2*nq^2 + 6*i*np*nq^3 + i*nq^4 - 4*np^4 - 8*np^3*nq - 5*np^2*nq^2 + 2*np^2 - np*nq^3 + np*nq - 4*np - 2*nq - 1 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, np = (a : ℤ) := ⟨np.toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, dp = (a : ℤ) + 1 + (b : ℤ) := ⟨(dp - 1 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, nq = 1 + (c : ℤ) := ⟨(nq - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, dq = 1 + (c : ℤ) + 2 + (g : ℤ) := ⟨(dq - 3 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, i = 1 + (h : ℤ) := ⟨(i - 1).toNat, by omega⟩
  ring_nf; positivity

theorem le_SkHi_f2t (np dp nq dq i : ℤ) (h1 : 0 ≤ np) (h2 : np + 1 ≤ dp) (h3 : 1 ≤ nq) (h4 : nq + 2 ≤ dq) (hi : 1 ≤ i) :
    0 ≤ dp^2*i - dp^2 + 2*dp*dq*i - dp*dq + 2*dp*i*np + 2*dp*i*nq - 2*dp*np - 2*dp*nq - 2*dp + dq^2*i + 2*dq*i*np + 2*dq*i*nq - 2*dq - i*np^2 - 2*i*np*nq - i*nq^2 + np^2 + np*nq := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, np = (a : ℤ) := ⟨np.toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, dp = (a : ℤ) + 1 + (b : ℤ) := ⟨(dp - 1 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, nq = 1 + (c : ℤ) := ⟨(nq - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, dq = 1 + (c : ℤ) + 2 + (g : ℤ) := ⟨(dq - 3 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, i = 1 + (h : ℤ) := ⟨(i - 1).toNat, by omega⟩
  ring_nf; positivity

theorem le_BHi_f2t (np dp nq dq i : ℤ) (h1 : 0 ≤ np) (h2 : np + 1 ≤ dp) (h3 : 1 ≤ nq) (h4 : nq + 2 ≤ dq) (hi : 1 ≤ i) :
    0 ≤ dp^2*dq^2*i + 2*dp^2*dq*i*nq - dp^2*i*nq^2 + 2*dp*dq^3*i + 2*dp*dq^2*i*np + 6*dp*dq^2*i*nq - 2*dp*dq^2 + 4*dp*dq*i*np*nq + 2*dp*dq*i*nq^2 - 4*dp*dq*nq + dp*dq - 2*dp*i*np*nq^2 - 2*dp*i*nq^3 + 2*dp*nq^2 + dp*nq + dq^4*i + 2*dq^3*i*np + 4*dq^3*i*nq - 2*dq^3 - dq^2*i*np^2 + 2*dq^2*i*np*nq + 2*dq^2*i*nq^2 - 4*dq^2*nq - 2*dq*i*np^2*nq - 6*dq*i*np*nq^2 - 4*dq*i*nq^3 + dq*np + 2*dq*nq^2 - dq + i*np^2*nq^2 + 2*i*np*nq^3 + i*nq^4 - np*nq - 2*nq - 1 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, np = (a : ℤ) := ⟨np.toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, dp = (a : ℤ) + 1 + (b : ℤ) := ⟨(dp - 1 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, nq = 1 + (c : ℤ) := ⟨(nq - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, dq = 1 + (c : ℤ) + 2 + (g : ℤ) := ⟨(dq - 3 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, i = 1 + (h : ℤ) := ⟨(i - 1).toNat, by omega⟩
  ring_nf; positivity

theorem le_HH2_f2 (np dp nq dq m : ℤ) (h1 : 0 ≤ np) (h2 : np + 1 ≤ dp) (h3 : 1 ≤ nq) (h4 : nq + 2 ≤ dq) (hm : 2 ≤ m) :
    0 ≤ dp^2*m - 2*dp^2 + 2*dp*dq*m - 3*dp*dq + 2*dp*m*np + 2*dp*m*nq - 4*dp*np - 3*dp*nq - 3*dp + dq^2*m - dq^2 + 2*dq*m*np + 2*dq*m*nq - 3*dq*np - 2*dq*nq - 3*dq - m*np^2 - 2*m*np*nq - m*nq^2 + 2*np^2 + 3*np*nq + np + nq^2 + nq - 1 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, np = (a : ℤ) := ⟨np.toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, dp = (a : ℤ) + 1 + (b : ℤ) := ⟨(dp - 1 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, nq = 1 + (c : ℤ) := ⟨(nq - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, dq = 1 + (c : ℤ) + 2 + (g : ℤ) := ⟨(dq - 3 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, m = 2 + (h : ℤ) := ⟨(m - 2).toNat, by omega⟩
  ring_nf; positivity

theorem le_SkHi_f2f (np dp nq dq i : ℤ) (h1 : 0 ≤ np) (h2 : np + 1 ≤ dp) (h3 : 1 ≤ nq) (h4 : nq + 2 ≤ dq) (hi : 1 ≤ i) :
    0 ≤ dp^2*i - dp^2 + 2*dp*dq*i - dp*dq + 2*dp*i*np + 2*dp*i*nq - 2*dp*np - 2*dp*nq - 2*dp + dq^2*i + 2*dq*i*np + 2*dq*i*nq - 2*dq - i*np^2 - 2*i*np*nq - i*nq^2 + np^2 + np*nq := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, np = (a : ℤ) := ⟨np.toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, dp = (a : ℤ) + 1 + (b : ℤ) := ⟨(dp - 1 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, nq = 1 + (c : ℤ) := ⟨(nq - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, dq = 1 + (c : ℤ) + 2 + (g : ℤ) := ⟨(dq - 3 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, i = 1 + (h : ℤ) := ⟨(i - 1).toNat, by omega⟩
  ring_nf; positivity

theorem le_BHi_f2f (np dp nq dq i : ℤ) (h1 : 0 ≤ np) (h2 : np + 1 ≤ dp) (h3 : 1 ≤ nq) (h4 : nq + 2 ≤ dq) (hi : 1 ≤ i) :
    0 ≤ dp^2*dq^2*i + 2*dp^2*dq*i*nq - dp^2*i*nq^2 + 2*dp*dq^3*i + 2*dp*dq^2*i*np + 6*dp*dq^2*i*nq - dp*dq^2*nq - 2*dp*dq^2 + 4*dp*dq*i*np*nq + 2*dp*dq*i*nq^2 - 2*dp*dq*nq^2 - 4*dp*dq*nq + dp*dq - 2*dp*i*np*nq^2 - 2*dp*i*nq^3 + dp*nq^3 + dp*nq + dq^4*i + 2*dq^3*i*np + 4*dq^3*i*nq + dq^3*np - 2*dq^3 - dq^2*i*np^2 + 2*dq^2*i*np*nq + 2*dq^2*i*nq^2 + 2*dq^2*np*nq - 4*dq^2*nq + dq^2 - 2*dq*i*np^2*nq - 6*dq*i*np*nq^2 - 4*dq*i*nq^3 - dq*np*nq^2 + 2*dq*np*nq + dq*np + 2*dq*nq^2 + 2*dq*nq - dq + i*np^2*nq^2 + 2*i*np*nq^3 + i*nq^4 - np*nq - nq^2 - 1 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, np = (a : ℤ) := ⟨np.toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, dp = (a : ℤ) + 1 + (b : ℤ) := ⟨(dp - 1 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, nq = 1 + (c : ℤ) := ⟨(nq - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, dq = 1 + (c : ℤ) + 2 + (g : ℤ) := ⟨(dq - 3 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, i = 1 + (h : ℤ) := ⟨(i - 1).toNat, by omega⟩
  ring_nf; positivity


set_option maxHeartbeats 400000 in
theorem sepE_SkHi_one (w v : Word) (plus : Bool) (hpre : stripTrailing Digit.three w = v ++ [Digit.one])
    (hp1 : 0 ≤ (parentsAt v).odd.num) (hp2 : (parentsAt v).odd.num + 1 ≤ (parentsAt v).odd.den)
    (hq1 : 1 ≤ (parentsAt v).even.num) (hq2 : (parentsAt v).even.num + 2 ≤ (parentsAt v).even.den)
    (i : ℕ) (hi : 1 ≤ i) (x : Site)
    (hS : 1 - tOf (SiteInduction.curO v) ≤ tCo (SiteInduction.curO v) (x - eStemPos w plus (trailingCount Digit.three w)) ∧ tCo (SiteInduction.curO v) (x - eStemPos w plus (trailingCount Digit.three w)) ≤ (SiteInduction.curO v).den + (SiteInduction.curO v).num - 1)
    (hH : tCo (SiteInduction.curO v) (x - eHeadPos w plus i) ≤ 2 * (SiteInduction.curO v).den ∧
      tCo (SiteInduction.curO v) (AltPieces.centreOdd (phase v == 1) (parentsAt v).odd (parentsAt v).even) - 2 * (SiteInduction.curO v).den ≤ tCo (SiteInduction.curO v) (x - eHeadPos w plus i)) : False := by
  have hW : W1Odd w = !W1Odd v := by rw [← ConnectedL.W1Odd_strip_three w, hpre, ConnectedAltL.W1Odd_snoc_one]
  have hP := HorizontalStep.par_one v
  have hlast : decide ((stripTrailing Digit.three w).getLast? = some Digit.two) = false := by rw [hpre]; simp
  have hdet := H3Data.eps_det v
  rw [AltShiftGeom.tCo_sub] at hS hH
  simp only [eStemPos, eHeadPos, AltShiftGeom.tCo_add, tCo_altOff, hpre] at hS hH
  rw [hpre] at hlast
  simp only [hlast] at hS hH
  rw [hW] at hS hH
  generalize hk : (trailingCount Digit.three w : ℤ) = k at *
  rcases Bool.eq_false_or_eq_true (W1Odd v) with h | h
  · cases plus
    · have hph : phase v = 1 := by simpa [W1Odd] using h
      rw [if_pos hph] at hdet
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, tOf, mul_zero, mul_one, mul_neg, zero_add, add_zero, SiteInduction.curO, 
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h, show (phase v == 1) = W1Odd v from rfl, if_true, if_false, Bool.false_eq_true,
        Bool.not_true] at hS hH
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      have mg := le_SkHi_t1f np dp nq dq (i : ℤ) hp1 hp2 hq1 hq2 (by exact_mod_cast hi)
      nlinarith [mg]
    · have hph : phase v = 1 := by simpa [W1Odd] using h
      rw [if_pos hph] at hdet
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, tOf, mul_zero, mul_one, mul_neg, zero_add, add_zero, SiteInduction.curO, 
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h, show (phase v == 1) = W1Odd v from rfl, if_true, if_false, Bool.false_eq_true,
        Bool.not_true] at hS hH
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      have mg := le_SkHi_t1t np dp nq dq (i : ℤ) hp1 hp2 hq1 hq2 (by exact_mod_cast hi)
      nlinarith [mg]
  · cases plus
    · have hph : ¬ phase v = 1 := by simpa [W1Odd] using h
      rw [if_neg hph] at hdet
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, tOf, mul_zero, mul_one, mul_neg, zero_add, add_zero, SiteInduction.curO, 
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h, show (phase v == 1) = W1Odd v from rfl, if_false, Bool.false_eq_true,
        Bool.not_false] at hS hH
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      have mg := le_SkHi_f1f np dp nq dq (i : ℤ) hp1 hp2 hq1 hq2 (by exact_mod_cast hi)
      nlinarith [mg]
    · have hph : ¬ phase v = 1 := by simpa [W1Odd] using h
      rw [if_neg hph] at hdet
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, tOf, mul_zero, mul_one, zero_add, add_zero, SiteInduction.curO, 
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h, show (phase v == 1) = W1Odd v from rfl, if_false, Bool.false_eq_true,
        Bool.not_false] at hS hH
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      have mg := le_SkHi_f1t np dp nq dq (i : ℤ) hp1 hp2 hq1 hq2 (by exact_mod_cast hi)
      nlinarith [mg]

set_option maxHeartbeats 400000 in
theorem sepE_SkHi_two (w v : Word) (plus : Bool) (hpre : stripTrailing Digit.three w = v ++ [Digit.two])
    (hp1 : 0 ≤ (parentsAt v).odd.num) (hp2 : (parentsAt v).odd.num + 1 ≤ (parentsAt v).odd.den)
    (hq1 : 1 ≤ (parentsAt v).even.num) (hq2 : (parentsAt v).even.num + 2 ≤ (parentsAt v).even.den)
    (i : ℕ) (hi : 1 ≤ i) (x : Site)
    (hS : 1 - tOf (SiteInduction.curO v) ≤ tCo (SiteInduction.curO v) (x - eStemPos w plus (trailingCount Digit.three w)) ∧ tCo (SiteInduction.curO v) (x - eStemPos w plus (trailingCount Digit.three w)) ≤ (SiteInduction.curO v).den + (SiteInduction.curO v).num - 1)
    (hH : tCo (SiteInduction.curO v) (x - eHeadPos w plus i) ≤ 2 * (SiteInduction.curO v).den ∧
      tCo (SiteInduction.curO v) (AltPieces.centreOdd (phase v == 1) (parentsAt v).odd (parentsAt v).even) - 2 * (SiteInduction.curO v).den ≤ tCo (SiteInduction.curO v) (x - eHeadPos w plus i)) : False := by
  have hW : W1Odd w = W1Odd v := by rw [← ConnectedL.W1Odd_strip_three w, hpre, ConnectedAltL.W1Odd_snoc_two]
  have hP := HorizontalStep.par_two v
  have hlast : decide ((stripTrailing Digit.three w).getLast? = some Digit.two) = true := by rw [hpre]; simp
  have hdet := H3Data.eps_det v
  rw [AltShiftGeom.tCo_sub] at hS hH
  simp only [eStemPos, eHeadPos, AltShiftGeom.tCo_add, tCo_altOff, hpre] at hS hH
  rw [hpre] at hlast
  simp only [hlast] at hS hH
  rw [hW] at hS hH
  generalize hk : (trailingCount Digit.three w : ℤ) = k at *
  rcases Bool.eq_false_or_eq_true (W1Odd v) with h | h
  · cases plus
    · have hph : phase v = 1 := by simpa [W1Odd] using h
      rw [if_pos hph] at hdet
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, tOf, mul_zero, mul_one, mul_neg, zero_add, add_zero, SiteInduction.curO, 
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h, show (phase v == 1) = W1Odd v from rfl, if_true] at hS hH
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      have mg := le_SkHi_t2f np dp nq dq (i : ℤ) hp1 hp2 hq1 hq2 (by exact_mod_cast hi)
      nlinarith [mg]
    · have hph : phase v = 1 := by simpa [W1Odd] using h
      rw [if_pos hph] at hdet
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, tOf, mul_zero, mul_one, zero_add, add_zero, SiteInduction.curO, 
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h, show (phase v == 1) = W1Odd v from rfl, if_true] at hS hH
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      have mg := le_SkHi_t2t np dp nq dq (i : ℤ) hp1 hp2 hq1 hq2 (by exact_mod_cast hi)
      nlinarith [mg]
  · cases plus
    · have hph : ¬ phase v = 1 := by simpa [W1Odd] using h
      rw [if_neg hph] at hdet
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, tOf, mul_zero, mul_one, mul_neg, zero_add, add_zero, SiteInduction.curO, 
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h, show (phase v == 1) = W1Odd v from rfl, if_true, if_false, Bool.false_eq_true] at hS hH
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      have mg := le_SkHi_f2f np dp nq dq (i : ℤ) hp1 hp2 hq1 hq2 (by exact_mod_cast hi)
      nlinarith [mg]
    · have hph : ¬ phase v = 1 := by simpa [W1Odd] using h
      rw [if_neg hph] at hdet
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, tOf, mul_zero, mul_one, mul_neg, zero_add, add_zero, SiteInduction.curO, 
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h, show (phase v == 1) = W1Odd v from rfl, if_true, if_false, Bool.false_eq_true] at hS hH
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      have mg := le_SkHi_f2t np dp nq dq (i : ℤ) hp1 hp2 hq1 hq2 (by exact_mod_cast hi)
      nlinarith [mg]

set_option maxHeartbeats 400000 in
theorem sepE_HH2_one (w v : Word) (plus : Bool) (hpre : stripTrailing Digit.three w = v ++ [Digit.one])
    (hp1 : 0 ≤ (parentsAt v).odd.num) (hp2 : (parentsAt v).odd.num + 1 ≤ (parentsAt v).odd.den)
    (hq1 : 1 ≤ (parentsAt v).even.num) (hq2 : (parentsAt v).even.num + 2 ≤ (parentsAt v).even.den)
    (i i' : ℕ) (hii : i + 2 ≤ i') (x : Site)
    (hH : tCo (SiteInduction.curO v) (x - eHeadPos w plus i) ≤ 2 * (SiteInduction.curO v).den ∧
      tCo (SiteInduction.curO v) (AltPieces.centreOdd (phase v == 1) (parentsAt v).odd (parentsAt v).even) - 2 * (SiteInduction.curO v).den ≤ tCo (SiteInduction.curO v) (x - eHeadPos w plus i))
    (hH2 : tCo (SiteInduction.curO v) (x - eHeadPos w plus i') ≤ 2 * (SiteInduction.curO v).den ∧
      tCo (SiteInduction.curO v) (AltPieces.centreOdd (phase v == 1) (parentsAt v).odd (parentsAt v).even) - 2 * (SiteInduction.curO v).den ≤ tCo (SiteInduction.curO v) (x - eHeadPos w plus i')) : False := by
  have hW : W1Odd w = !W1Odd v := by rw [← ConnectedL.W1Odd_strip_three w, hpre, ConnectedAltL.W1Odd_snoc_one]
  have hP := HorizontalStep.par_one v
  have hlast : decide ((stripTrailing Digit.three w).getLast? = some Digit.two) = false := by rw [hpre]; simp
  have hdet := H3Data.eps_det v
  rw [AltShiftGeom.tCo_sub] at hH hH2
  simp only [eHeadPos, AltShiftGeom.tCo_add, tCo_altOff, hpre] at hH hH2
  rw [hpre] at hlast
  simp only [hlast] at hH hH2
  rw [hW] at hH hH2
  generalize hk : (trailingCount Digit.three w : ℤ) = k at *
  rcases Bool.eq_false_or_eq_true (W1Odd v) with h | h
  · cases plus
    · have hph : phase v = 1 := by simpa [W1Odd] using h
      rw [if_pos hph] at hdet
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, mul_zero, mul_one, mul_neg, zero_add, add_zero, SiteInduction.curO, 
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h, show (phase v == 1) = W1Odd v from rfl, if_true, if_false, Bool.false_eq_true,
        Bool.not_true] at hH hH2
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      have mg := le_HH2_t1 np dp nq dq ((i' : ℤ) - (i : ℤ)) hp1 hp2 hq1 hq2 (by omega)
      nlinarith [mg]
    · have hph : phase v = 1 := by simpa [W1Odd] using h
      rw [if_pos hph] at hdet
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, mul_zero, mul_one, mul_neg, zero_add, add_zero, SiteInduction.curO, 
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h, show (phase v == 1) = W1Odd v from rfl, if_true, if_false, Bool.false_eq_true,
        Bool.not_true] at hH hH2
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      have mg := le_HH2_t1 np dp nq dq ((i' : ℤ) - (i : ℤ)) hp1 hp2 hq1 hq2 (by omega)
      nlinarith [mg]
  · cases plus
    · have hph : ¬ phase v = 1 := by simpa [W1Odd] using h
      rw [if_neg hph] at hdet
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, mul_zero, mul_one, mul_neg, zero_add, add_zero, SiteInduction.curO, 
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h, show (phase v == 1) = W1Odd v from rfl, if_false, Bool.false_eq_true,
        Bool.not_false] at hH hH2
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      have mg := le_HH2_f1 np dp nq dq ((i' : ℤ) - (i : ℤ)) hp1 hp2 hq1 hq2 (by omega)
      nlinarith [mg]
    · have hph : ¬ phase v = 1 := by simpa [W1Odd] using h
      rw [if_neg hph] at hdet
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, mul_zero, mul_one, zero_add, add_zero, SiteInduction.curO, 
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h, show (phase v == 1) = W1Odd v from rfl, if_false, Bool.false_eq_true,
        Bool.not_false] at hH hH2
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      have mg := le_HH2_f1 np dp nq dq ((i' : ℤ) - (i : ℤ)) hp1 hp2 hq1 hq2 (by omega)
      nlinarith [mg]

set_option maxHeartbeats 400000 in
theorem sepE_HH2_two (w v : Word) (plus : Bool) (hpre : stripTrailing Digit.three w = v ++ [Digit.two])
    (hp1 : 0 ≤ (parentsAt v).odd.num) (hp2 : (parentsAt v).odd.num + 1 ≤ (parentsAt v).odd.den)
    (hq1 : 1 ≤ (parentsAt v).even.num) (hq2 : (parentsAt v).even.num + 2 ≤ (parentsAt v).even.den)
    (i i' : ℕ) (hii : i + 2 ≤ i') (x : Site)
    (hH : tCo (SiteInduction.curO v) (x - eHeadPos w plus i) ≤ 2 * (SiteInduction.curO v).den ∧
      tCo (SiteInduction.curO v) (AltPieces.centreOdd (phase v == 1) (parentsAt v).odd (parentsAt v).even) - 2 * (SiteInduction.curO v).den ≤ tCo (SiteInduction.curO v) (x - eHeadPos w plus i))
    (hH2 : tCo (SiteInduction.curO v) (x - eHeadPos w plus i') ≤ 2 * (SiteInduction.curO v).den ∧
      tCo (SiteInduction.curO v) (AltPieces.centreOdd (phase v == 1) (parentsAt v).odd (parentsAt v).even) - 2 * (SiteInduction.curO v).den ≤ tCo (SiteInduction.curO v) (x - eHeadPos w plus i')) : False := by
  have hW : W1Odd w = W1Odd v := by rw [← ConnectedL.W1Odd_strip_three w, hpre, ConnectedAltL.W1Odd_snoc_two]
  have hP := HorizontalStep.par_two v
  have hlast : decide ((stripTrailing Digit.three w).getLast? = some Digit.two) = true := by rw [hpre]; simp
  have hdet := H3Data.eps_det v
  rw [AltShiftGeom.tCo_sub] at hH hH2
  simp only [eHeadPos, AltShiftGeom.tCo_add, tCo_altOff, hpre] at hH hH2
  rw [hpre] at hlast
  simp only [hlast] at hH hH2
  rw [hW] at hH hH2
  generalize hk : (trailingCount Digit.three w : ℤ) = k at *
  rcases Bool.eq_false_or_eq_true (W1Odd v) with h | h
  · cases plus
    · have hph : phase v = 1 := by simpa [W1Odd] using h
      rw [if_pos hph] at hdet
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, mul_zero, mul_one, mul_neg, zero_add, add_zero, SiteInduction.curO, 
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h, show (phase v == 1) = W1Odd v from rfl, if_true] at hH hH2
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      have mg := le_HH2_t2 np dp nq dq ((i' : ℤ) - (i : ℤ)) hp1 hp2 hq1 hq2 (by omega)
      nlinarith [mg]
    · have hph : phase v = 1 := by simpa [W1Odd] using h
      rw [if_pos hph] at hdet
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, mul_zero, mul_one, zero_add, add_zero, SiteInduction.curO, 
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h, show (phase v == 1) = W1Odd v from rfl, if_true] at hH hH2
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      have mg := le_HH2_t2 np dp nq dq ((i' : ℤ) - (i : ℤ)) hp1 hp2 hq1 hq2 (by omega)
      nlinarith [mg]
  · cases plus
    · have hph : ¬ phase v = 1 := by simpa [W1Odd] using h
      rw [if_neg hph] at hdet
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, mul_zero, mul_one, mul_neg, zero_add, add_zero, SiteInduction.curO, 
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h, show (phase v == 1) = W1Odd v from rfl, if_true, if_false, Bool.false_eq_true] at hH hH2
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      have mg := le_HH2_f2 np dp nq dq ((i' : ℤ) - (i : ℤ)) hp1 hp2 hq1 hq2 (by omega)
      nlinarith [mg]
    · have hph : ¬ phase v = 1 := by simpa [W1Odd] using h
      rw [if_neg hph] at hdet
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, mul_zero, mul_one, mul_neg, zero_add, add_zero, SiteInduction.curO, 
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h, show (phase v == 1) = W1Odd v from rfl, if_true, if_false, Bool.false_eq_true] at hH hH2
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      have mg := le_HH2_f2 np dp nq dq ((i' : ℤ) - (i : ℤ)) hp1 hp2 hq1 hq2 (by omega)
      nlinarith [mg]

set_option maxHeartbeats 400000 in
theorem sepE_BHi_one (w v : Word) (plus : Bool) (hpre : stripTrailing Digit.three w = v ++ [Digit.one])
    (hp1 : 0 ≤ (parentsAt v).odd.num) (hp2 : (parentsAt v).odd.num + 1 ≤ (parentsAt v).odd.den)
    (hq1 : 1 ≤ (parentsAt v).even.num) (hq2 : (parentsAt v).even.num + 2 ≤ (parentsAt v).even.den)
    (i : ℕ) (hi : 1 ≤ i) (x : Site)
    (hB : InH (parentsAt (stripTrailing Digit.three w)).even (x - eBridgePos w plus))
    (hH : tCo (SiteInduction.curO v) (x - eHeadPos w plus i) ≤ 2 * (SiteInduction.curO v).den ∧
      tCo (SiteInduction.curO v) (AltPieces.centreOdd (phase v == 1) (parentsAt v).odd (parentsAt v).even) - 2 * (SiteInduction.curO v).den ≤
        tCo (SiteInduction.curO v) (x - eHeadPos w plus i)) : False := by
  have hW : W1Odd w = !W1Odd v := by rw [← ConnectedL.W1Odd_strip_three w, hpre, ConnectedAltL.W1Odd_snoc_one]
  have hWp : W1Odd (stripTrailing Digit.three w) = !W1Odd v := by rw [ConnectedL.W1Odd_strip_three, hW]
  have hP := HorizontalStep.par_one v
  have hlast : decide ((stripTrailing Digit.three w).getLast? = some Digit.two) = false := by rw [hpre]; simp
  have hdet := H3Data.eps_det v
  have hdpre := H3Data.eps_det (stripTrailing Digit.three w)
  have hpq : (parentsAt (stripTrailing Digit.three w)).odd = (SiteInduction.curO v) := by rw [hpre]; exact hP.1
  have hqq : (parentsAt (stripTrailing Digit.three w)).even = (parentsAt v).current .even := by rw [hpre]; exact hP.2
  have hqf : 1 ≤ (parentsAt (stripTrailing Digit.three w)).even.num ∧ (parentsAt (stripTrailing Digit.three w)).even.num + 1 ≤ (parentsAt (stripTrailing Digit.three w)).even.den := by
    rw [hqq]; simp only [Parents.current, Parents.combine]; omega
  have hpf : 0 ≤ (SiteInduction.curO v).num ∧ (SiteInduction.curO v).num ≤ (SiteInduction.curO v).den := by
    simp only [SiteInduction.curO, Parents.current, Parents.combine]; omega
  rw [hpq] at hdpre
  have he : (parentsAt (stripTrailing Digit.three w)).even.num * (SiteInduction.curO v).den - (SiteInduction.curO v).num * (parentsAt (stripTrailing Digit.three w)).even.den = 1 ∨
      (parentsAt (stripTrailing Digit.three w)).even.num * (SiteInduction.curO v).den - (SiteInduction.curO v).num * (parentsAt (stripTrailing Digit.three w)).even.den = -1 := by
    split_ifs at hdpre
    · right; linarith
    · left; linarith
  have cb := LSepBounds.cross_bounds _ _ hqf hpf he _ hB
  have hmq : SiteInduction.muOf (parentsAt (stripTrailing Digit.three w)).even = 1 := by
    rw [hqq]; exact H3Data.muOf_of_even _ (parentsAt_valid v).current_even_parity
  rw [hmq] at cb
  have hT : 0 ≤ tOf (parentsAt (stripTrailing Digit.three w)).even := by
    rw [hqq]; simp only [tOf, Parents.current, Parents.combine]; nlinarith
  have p1 := mul_le_mul_of_nonneg_left hH.1 hT
  have p2 := mul_le_mul_of_nonneg_left hH.2 hT
  clear hH
  rw [AltShiftGeom.tCo_sub] at p1 p2 cb
  rw [hqq] at p1 p2 cb hdpre
  simp only [eHeadPos, TileHalfTurnL.eBridgePos, AltShiftGeom.tCo_add, tCo_altOff, hpre] at p1 p2 cb
  rw [hpre] at hlast
  simp only [hlast] at p1 p2 cb
  rw [hW] at p1 p2 cb
  generalize tCo (SiteInduction.curO v) x = X at p1 p2 cb
  generalize tCo (SiteInduction.curO v) (evenLInitOff w plus) = Y at p1 p2 cb
  generalize hk : (trailingCount Digit.three w : ℤ) = k at *
  rcases Bool.eq_false_or_eq_true (W1Odd v) with h | h
  · cases plus
    · have hph : phase v = 1 := by simpa [W1Odd] using h
      have hphp : ¬ phase (stripTrailing Digit.three w) = 1 := by have e := hWp; rw [h] at e; simpa [W1Odd] using e
      rw [if_pos hph] at hdet
      rw [if_neg hphp] at hdpre
      obtain ⟨cb1, cb2⟩ := (cb.1) (by linarith)
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo_pair, tOf, mul_zero, mul_one, mul_neg, zero_add, add_zero, SiteInduction.curO,
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h,
        show (phase v == 1) = W1Odd v from rfl, if_true, if_false, Bool.false_eq_true, Bool.not_true] at p1 p2 cb1 cb2 hdpre
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      have mg := le_BHi_t1f np dp nq dq (i : ℤ) hp1 hp2 hq1 hq2 (by exact_mod_cast hi)
      have hde : ((2 * dp + dq) ^ 2 + 2 * (2 * dp + dq) * (2 * np + nq) - (2 * np + nq) ^ 2) * (np * dq - nq * dp) = ((2 * dp + dq) ^ 2 + 2 * (2 * dp + dq) * (2 * np + nq) - (2 * np + nq) ^ 2) * 1 := by rw [hdet]
      linarith [mg, hde]
    · have hph : phase v = 1 := by simpa [W1Odd] using h
      have hphp : ¬ phase (stripTrailing Digit.three w) = 1 := by have e := hWp; rw [h] at e; simpa [W1Odd] using e
      rw [if_pos hph] at hdet
      rw [if_neg hphp] at hdpre
      obtain ⟨cb1, cb2⟩ := (cb.1) (by linarith)
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo_pair, tOf, mul_zero, mul_one, mul_neg, zero_add, add_zero, SiteInduction.curO,
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h,
        show (phase v == 1) = W1Odd v from rfl, if_true, if_false, Bool.false_eq_true, Bool.not_true] at p1 p2 cb1 cb2 hdpre
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      have mg := le_BHi_t1t np dp nq dq (i : ℤ) hp1 hp2 hq1 hq2 (by exact_mod_cast hi)
      have hde : ((2 * dp + dq) ^ 2 + 2 * (2 * dp + dq) * (2 * np + nq) - (2 * np + nq) ^ 2) * (np * dq - nq * dp) = ((2 * dp + dq) ^ 2 + 2 * (2 * dp + dq) * (2 * np + nq) - (2 * np + nq) ^ 2) * 1 := by rw [hdet]
      linarith [mg, hde]
  · cases plus
    · have hph : ¬ phase v = 1 := by simpa [W1Odd] using h
      have hphp : phase (stripTrailing Digit.three w) = 1 := by have e := hWp; rw [h] at e; simpa [W1Odd] using e
      rw [if_neg hph] at hdet
      rw [if_pos hphp] at hdpre
      obtain ⟨cb1, cb2⟩ := (cb.2) (by linarith)
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo_pair, tOf, mul_zero, mul_one, mul_neg, zero_add, add_zero, SiteInduction.curO,
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h,
        show (phase v == 1) = W1Odd v from rfl, if_false, Bool.false_eq_true, Bool.not_false] at p1 p2 cb1 cb2 hdpre
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      have mg := le_BHi_f1f np dp nq dq (i : ℤ) hp1 hp2 hq1 hq2 (by exact_mod_cast hi)
      have hde : ((2 * dp + dq) ^ 2 + 2 * (2 * dp + dq) * (2 * np + nq) - (2 * np + nq) ^ 2) * (np * dq - nq * dp) = ((2 * dp + dq) ^ 2 + 2 * (2 * dp + dq) * (2 * np + nq) - (2 * np + nq) ^ 2) * (-1) := by rw [hdet]
      linarith [mg, hde]
    · have hph : ¬ phase v = 1 := by simpa [W1Odd] using h
      have hphp : phase (stripTrailing Digit.three w) = 1 := by have e := hWp; rw [h] at e; simpa [W1Odd] using e
      rw [if_neg hph] at hdet
      rw [if_pos hphp] at hdpre
      obtain ⟨cb1, cb2⟩ := (cb.2) (by linarith)
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo_pair, tOf, mul_zero, mul_one, zero_add, add_zero, SiteInduction.curO,
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h,
        show (phase v == 1) = W1Odd v from rfl, if_false, Bool.false_eq_true, Bool.not_false] at p1 p2 cb1 cb2 hdpre
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      have mg := le_BHi_f1t np dp nq dq (i : ℤ) hp1 hp2 hq1 hq2 (by exact_mod_cast hi)
      have hde : ((2 * dp + dq) ^ 2 + 2 * (2 * dp + dq) * (2 * np + nq) - (2 * np + nq) ^ 2) * (np * dq - nq * dp) = ((2 * dp + dq) ^ 2 + 2 * (2 * dp + dq) * (2 * np + nq) - (2 * np + nq) ^ 2) * (-1) := by rw [hdet]
      linarith [mg, hde]

set_option maxHeartbeats 400000 in
theorem sepE_BHi_two (w v : Word) (plus : Bool) (hpre : stripTrailing Digit.three w = v ++ [Digit.two])
    (hp1 : 0 ≤ (parentsAt v).odd.num) (hp2 : (parentsAt v).odd.num + 1 ≤ (parentsAt v).odd.den)
    (hq1 : 1 ≤ (parentsAt v).even.num) (hq2 : (parentsAt v).even.num + 2 ≤ (parentsAt v).even.den)
    (i : ℕ) (hi : 1 ≤ i) (x : Site)
    (hB : InH (parentsAt (stripTrailing Digit.three w)).even (x - eBridgePos w plus))
    (hH : tCo (SiteInduction.curO v) (x - eHeadPos w plus i) ≤ 2 * (SiteInduction.curO v).den ∧
      tCo (SiteInduction.curO v) (AltPieces.centreOdd (phase v == 1) (parentsAt v).odd (parentsAt v).even) - 2 * (SiteInduction.curO v).den ≤
        tCo (SiteInduction.curO v) (x - eHeadPos w plus i)) : False := by
  have hW : W1Odd w = W1Odd v := by rw [← ConnectedL.W1Odd_strip_three w, hpre, ConnectedAltL.W1Odd_snoc_two]
  have hWp : W1Odd (stripTrailing Digit.three w) = W1Odd v := by rw [ConnectedL.W1Odd_strip_three, hW]
  have hP := HorizontalStep.par_two v
  have hlast : decide ((stripTrailing Digit.three w).getLast? = some Digit.two) = true := by rw [hpre]; simp
  have hdet := H3Data.eps_det v
  have hdpre := H3Data.eps_det (stripTrailing Digit.three w)
  have hpq : (parentsAt (stripTrailing Digit.three w)).odd = (SiteInduction.curO v) := by rw [hpre]; exact hP.1
  have hqq : (parentsAt (stripTrailing Digit.three w)).even = (parentsAt v).even := by rw [hpre]; exact hP.2
  have hqf : 1 ≤ (parentsAt (stripTrailing Digit.three w)).even.num ∧ (parentsAt (stripTrailing Digit.three w)).even.num + 1 ≤ (parentsAt (stripTrailing Digit.three w)).even.den := by
    rw [hqq]; omega
  have hpf : 0 ≤ (SiteInduction.curO v).num ∧ (SiteInduction.curO v).num ≤ (SiteInduction.curO v).den := by
    simp only [SiteInduction.curO, Parents.current, Parents.combine]; omega
  rw [hpq] at hdpre
  have he : (parentsAt (stripTrailing Digit.three w)).even.num * (SiteInduction.curO v).den - (SiteInduction.curO v).num * (parentsAt (stripTrailing Digit.three w)).even.den = 1 ∨
      (parentsAt (stripTrailing Digit.three w)).even.num * (SiteInduction.curO v).den - (SiteInduction.curO v).num * (parentsAt (stripTrailing Digit.three w)).even.den = -1 := by
    split_ifs at hdpre
    · right; linarith
    · left; linarith
  have cb := LSepBounds.cross_bounds _ _ hqf hpf he _ hB
  have hmq : SiteInduction.muOf (parentsAt (stripTrailing Digit.three w)).even = 1 := by
    rw [hqq]; exact H3Data.muOf_of_even _ (parentsAt_valid v).even_parity
  rw [hmq] at cb
  have hT : 0 ≤ tOf (parentsAt (stripTrailing Digit.three w)).even := by
    rw [hqq]; simp only [tOf]; nlinarith
  have p1 := mul_le_mul_of_nonneg_left hH.1 hT
  have p2 := mul_le_mul_of_nonneg_left hH.2 hT
  clear hH
  rw [AltShiftGeom.tCo_sub] at p1 p2 cb
  rw [hqq] at p1 p2 cb hdpre
  simp only [eHeadPos, TileHalfTurnL.eBridgePos, AltShiftGeom.tCo_add, tCo_altOff, hpre] at p1 p2 cb
  rw [hpre] at hlast
  simp only [hlast] at p1 p2 cb
  rw [hW] at p1 p2 cb
  generalize tCo (SiteInduction.curO v) x = X at p1 p2 cb
  generalize tCo (SiteInduction.curO v) (evenLInitOff w plus) = Y at p1 p2 cb
  generalize hk : (trailingCount Digit.three w : ℤ) = k at *
  rcases Bool.eq_false_or_eq_true (W1Odd v) with h | h
  · cases plus
    · have hph : phase v = 1 := by simpa [W1Odd] using h
      have hphp : phase (stripTrailing Digit.three w) = 1 := by have e := hWp; rw [h] at e; simpa [W1Odd] using e
      rw [if_pos hph] at hdet
      rw [if_pos hphp] at hdpre
      obtain ⟨cb1, cb2⟩ := (cb.2) (by linarith)
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo_pair, tOf, mul_zero, mul_one, mul_neg, zero_add, add_zero, SiteInduction.curO,
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h,
        show (phase v == 1) = W1Odd v from rfl, if_true] at p1 p2 cb1 cb2 hdpre
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      have mg := le_BHi_t2f np dp nq dq (i : ℤ) hp1 hp2 hq1 hq2 (by exact_mod_cast hi)
      have hde : (dq ^ 2 + 2 * dq * nq - nq ^ 2) * (np * dq - nq * dp) = (dq ^ 2 + 2 * dq * nq - nq ^ 2) * 1 := by rw [hdet]
      linarith [mg, hde]
    · have hph : phase v = 1 := by simpa [W1Odd] using h
      have hphp : phase (stripTrailing Digit.three w) = 1 := by have e := hWp; rw [h] at e; simpa [W1Odd] using e
      rw [if_pos hph] at hdet
      rw [if_pos hphp] at hdpre
      obtain ⟨cb1, cb2⟩ := (cb.2) (by linarith)
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo_pair, tOf, mul_zero, mul_one, zero_add, add_zero, SiteInduction.curO,
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h,
        show (phase v == 1) = W1Odd v from rfl, if_true] at p1 p2 cb1 cb2 hdpre
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      have mg := le_BHi_t2t np dp nq dq (i : ℤ) hp1 hp2 hq1 hq2 (by exact_mod_cast hi)
      have hde : (dq ^ 2 + 2 * dq * nq - nq ^ 2) * (np * dq - nq * dp) = (dq ^ 2 + 2 * dq * nq - nq ^ 2) * 1 := by rw [hdet]
      linarith [mg, hde]
  · cases plus
    · have hph : ¬ phase v = 1 := by simpa [W1Odd] using h
      have hphp : ¬ phase (stripTrailing Digit.three w) = 1 := by have e := hWp; rw [h] at e; simpa [W1Odd] using e
      rw [if_neg hph] at hdet
      rw [if_neg hphp] at hdpre
      obtain ⟨cb1, cb2⟩ := (cb.1) (by linarith)
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo_pair, tOf, mul_zero, mul_one, mul_neg, zero_add, add_zero, SiteInduction.curO,
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h,
        show (phase v == 1) = W1Odd v from rfl, if_true, if_false, Bool.false_eq_true] at p1 p2 cb1 cb2 hdpre
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      have mg := le_BHi_f2f np dp nq dq (i : ℤ) hp1 hp2 hq1 hq2 (by exact_mod_cast hi)
      have hde : (dq ^ 2 + 2 * dq * nq - nq ^ 2) * (np * dq - nq * dp) = (dq ^ 2 + 2 * dq * nq - nq ^ 2) * (-1) := by rw [hdet]
      linarith [mg, hde]
    · have hph : ¬ phase v = 1 := by simpa [W1Odd] using h
      have hphp : ¬ phase (stripTrailing Digit.three w) = 1 := by have e := hWp; rw [h] at e; simpa [W1Odd] using e
      rw [if_neg hph] at hdet
      rw [if_neg hphp] at hdpre
      obtain ⟨cb1, cb2⟩ := (cb.1) (by linarith)
      simp only [evenKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo_pair, tOf, mul_zero, mul_one, mul_neg, zero_add, add_zero, SiteInduction.curO,
        Parents.current, Parents.combine, AltPieces.centreOdd, hP.1, hP.2, h,
        show (phase v == 1) = W1Odd v from rfl, if_true, if_false, Bool.false_eq_true] at p1 p2 cb1 cb2 hdpre
      generalize (parentsAt v).odd.num = np at *
      generalize (parentsAt v).odd.den = dp at *
      generalize (parentsAt v).even.num = nq at *
      generalize (parentsAt v).even.den = dq at *
      have mg := le_BHi_f2t np dp nq dq (i : ℤ) hp1 hp2 hq1 hq2 (by exact_mod_cast hi)
      have hde : (dq ^ 2 + 2 * dq * nq - nq ^ 2) * (np * dq - nq * dp) = (dq ^ 2 + 2 * dq * nq - nq ^ 2) * (-1) := by rw [hdet]
      linarith [mg, hde]

end FLatticePaper.Tiles.LSepEven
