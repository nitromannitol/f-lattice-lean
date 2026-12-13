import FLatticePaper.Tiles.LSepBounds
import FLatticePaper.Tiles.LPiecesGeneric

/-! # The separations of the odd L-corrections by the t-coordinate of the even register

For `w = pre 2^k` (`pre` not a base word, parents `p`, `q`), in the coordinate `t = t_q`: the stems are copies of `T(q)` stepping by
`∓T_q`, the bridge a copy of `T(p)` and the heads copies of `T̂(q)` all at one level, and the stems below `k` lie on the far side of
the last stem. Margins `lo_*` (positive polynomials in the parents and `m = k - j`), and the separations `sepO_*`. -/

namespace FLatticePaper.Tiles.LSepOdd

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.SiteInduction (InH tCo sCo tOf)
open FLatticePaper.Tiles.ConnectedAltL (oStemPos oHeadPos)
open FLatticePaper.Tiles.TileHalfTurnL (oBridgePos)

theorem tCo_altOff (r : Fraction) (v : Word) (c : SurgicalAlt.AltCoeff) :
    tCo r (altOff v c) = c.1 * tCo r (vP1 v) + c.2.1 * tCo r (vP2 v) + c.2.2.1 * tCo r (vQ1 v) + c.2.2.2 * tCo r (vQ2 v) := by
  simp only [altOff, SurgicalAlt.coeffOff, tCo]; ring

theorem lo_SjH_tt (n1 d1 n2 d2 m : ℤ) (h1 : 1 ≤ n1) (h2 : n1 + 1 ≤ d1) (h3 : 1 ≤ n2) (h4 : n2 + 1 ≤ d2) (hm : 1 ≤ m) :
    0 ≤ d1*d2 + d1*n2 + d2^2*m - d2^2 + 2*d2*m*n2 + d2*n1 - 2*d2*n2 - 2*d2 - m*n2^2 - n1*n2 + n2^2 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, n1 = 1 + (a : ℤ) := ⟨(n1 - 1).toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, d1 = 1 + (a : ℤ) + 1 + (b : ℤ) := ⟨(d1 - 2 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, n2 = 1 + (c : ℤ) := ⟨(n2 - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, d2 = 1 + (c : ℤ) + 1 + (g : ℤ) := ⟨(d2 - 2 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, m = 1 + (h : ℤ) := ⟨(m - 1).toNat, by omega⟩
  ring_nf; positivity

theorem lo_SjB_tt (n1 d1 n2 d2 m : ℤ) (h1 : 1 ≤ n1) (h2 : n1 + 1 ≤ d1) (h3 : 1 ≤ n2) (h4 : n2 + 1 ≤ d2) (hm : 1 ≤ m) :
    0 ≤ d1^2*d2^2*m + 2*d1^2*d2*m*n2 - d1^2*d2 - d1^2*m*n2^2 - d1^2*n2 - d1^2 + 2*d1*d2^2*m*n1 + 4*d1*d2*m*n1*n2 - 2*d1*d2*n1 + d1*d2 - 2*d1*m*n1*n2^2 - 2*d1*n1 + d1*n2 - d1 - d2^2*m*n1^2 - 2*d2*m*n1^2*n2 - d2*n1^2 + d2*n1 + m*n1^2*n2^2 + n1^2*n2 + n1^2 - n1*n2 - 1 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, n1 = 1 + (a : ℤ) := ⟨(n1 - 1).toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, d1 = 1 + (a : ℤ) + 1 + (b : ℤ) := ⟨(d1 - 2 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, n2 = 1 + (c : ℤ) := ⟨(n2 - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, d2 = 1 + (c : ℤ) + 1 + (g : ℤ) := ⟨(d2 - 2 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, m = 1 + (h : ℤ) := ⟨(m - 1).toNat, by omega⟩
  ring_nf; positivity

theorem lo_SjH_tf (n1 d1 n2 d2 m : ℤ) (h1 : 1 ≤ n1) (h2 : n1 + 1 ≤ d1) (h3 : 1 ≤ n2) (h4 : n2 + 1 ≤ d2) (hm : 1 ≤ m) :
    0 ≤ d1*d2 + d1*n2 + d2^2*m - d2^2 + 2*d2*m*n2 + d2*n1 - 2*d2*n2 - 2*d2 - m*n2^2 - n1*n2 + n2^2 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, n1 = 1 + (a : ℤ) := ⟨(n1 - 1).toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, d1 = 1 + (a : ℤ) + 1 + (b : ℤ) := ⟨(d1 - 2 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, n2 = 1 + (c : ℤ) := ⟨(n2 - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, d2 = 1 + (c : ℤ) + 1 + (g : ℤ) := ⟨(d2 - 2 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, m = 1 + (h : ℤ) := ⟨(m - 1).toNat, by omega⟩
  ring_nf; positivity

theorem lo_SjB_tf (n1 d1 n2 d2 m : ℤ) (h1 : 1 ≤ n1) (h2 : n1 + 1 ≤ d1) (h3 : 1 ≤ n2) (h4 : n2 + 1 ≤ d2) (hm : 1 ≤ m) :
    0 ≤ d1^2*d2^2*m + 2*d1^2*d2*m*n2 - d1^2*d2 - d1^2*m*n2^2 - d1^2*n2 - d1^2 + 2*d1*d2^2*m*n1 + 4*d1*d2*m*n1*n2 - 2*d1*d2*n1 + d1*d2 - 2*d1*m*n1*n2^2 - 2*d1*n1*n2 - 2*d1*n1 + d1*n2 - d1 - d2^2*m*n1^2 - 2*d2*m*n1^2*n2 + d2*n1^2 + d2*n1 + m*n1^2*n2^2 + n1^2*n2 + n1^2 - n1*n2 - 2*n1 - 1 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, n1 = 1 + (a : ℤ) := ⟨(n1 - 1).toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, d1 = 1 + (a : ℤ) + 1 + (b : ℤ) := ⟨(d1 - 2 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, n2 = 1 + (c : ℤ) := ⟨(n2 - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, d2 = 1 + (c : ℤ) + 1 + (g : ℤ) := ⟨(d2 - 2 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, m = 1 + (h : ℤ) := ⟨(m - 1).toNat, by omega⟩
  ring_nf; positivity

theorem lo_SjH_ft (n1 d1 n2 d2 m : ℤ) (h1 : 1 ≤ n1) (h2 : n1 + 1 ≤ d1) (h3 : 1 ≤ n2) (h4 : n2 + 1 ≤ d2) (hm : 1 ≤ m) :
    0 ≤ d1*d2 + d1*n2 + d2^2*m - d2^2 + 2*d2*m*n2 + d2*n1 - 2*d2*n2 - 2*d2 - m*n2^2 - n1*n2 + n2^2 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, n1 = 1 + (a : ℤ) := ⟨(n1 - 1).toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, d1 = 1 + (a : ℤ) + 1 + (b : ℤ) := ⟨(d1 - 2 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, n2 = 1 + (c : ℤ) := ⟨(n2 - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, d2 = 1 + (c : ℤ) + 1 + (g : ℤ) := ⟨(d2 - 2 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, m = 1 + (h : ℤ) := ⟨(m - 1).toNat, by omega⟩
  ring_nf; positivity

theorem lo_SjB_ft (n1 d1 n2 d2 m : ℤ) (h1 : 1 ≤ n1) (h2 : n1 + 1 ≤ d1) (h3 : 1 ≤ n2) (h4 : n2 + 1 ≤ d2) (hm : 1 ≤ m) :
    0 ≤ d1^2*d2^2*m + 2*d1^2*d2*m*n2 - d1^2*d2 - d1^2*m*n2^2 - d1^2*n2 - d1^2 + 2*d1*d2^2*m*n1 + 4*d1*d2*m*n1*n2 - 2*d1*d2*n1 + d1*d2 - 2*d1*m*n1*n2^2 - 2*d1*n1 + d1*n2 - d1 - d2^2*m*n1^2 - 2*d2*m*n1^2*n2 - d2*n1^2 + d2*n1 + m*n1^2*n2^2 + n1^2*n2 + n1^2 - n1*n2 - 2*n1 - 1 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, n1 = 1 + (a : ℤ) := ⟨(n1 - 1).toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, d1 = 1 + (a : ℤ) + 1 + (b : ℤ) := ⟨(d1 - 2 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, n2 = 1 + (c : ℤ) := ⟨(n2 - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, d2 = 1 + (c : ℤ) + 1 + (g : ℤ) := ⟨(d2 - 2 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, m = 1 + (h : ℤ) := ⟨(m - 1).toNat, by omega⟩
  ring_nf; positivity

theorem lo_SjH_ff (n1 d1 n2 d2 m : ℤ) (h1 : 1 ≤ n1) (h2 : n1 + 1 ≤ d1) (h3 : 1 ≤ n2) (h4 : n2 + 1 ≤ d2) (hm : 1 ≤ m) :
    0 ≤ d1*d2 + d1*n2 + d2^2*m - d2^2 + 2*d2*m*n2 + d2*n1 - 2*d2*n2 - 2*d2 - m*n2^2 - n1*n2 + n2^2 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, n1 = 1 + (a : ℤ) := ⟨(n1 - 1).toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, d1 = 1 + (a : ℤ) + 1 + (b : ℤ) := ⟨(d1 - 2 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, n2 = 1 + (c : ℤ) := ⟨(n2 - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, d2 = 1 + (c : ℤ) + 1 + (g : ℤ) := ⟨(d2 - 2 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, m = 1 + (h : ℤ) := ⟨(m - 1).toNat, by omega⟩
  ring_nf; positivity

theorem lo_SjB_ff (n1 d1 n2 d2 m : ℤ) (h1 : 1 ≤ n1) (h2 : n1 + 1 ≤ d1) (h3 : 1 ≤ n2) (h4 : n2 + 1 ≤ d2) (hm : 1 ≤ m) :
    0 ≤ d1^2*d2^2*m + 2*d1^2*d2*m*n2 - d1^2*d2 - d1^2*m*n2^2 - d1^2*n2 - d1^2 + 2*d1*d2^2*m*n1 + 4*d1*d2*m*n1*n2 - 2*d1*d2*n1 + d1*d2 - 2*d1*m*n1*n2^2 - 2*d1*n1*n2 - 2*d1*n1 + d1*n2 - d1 - d2^2*m*n1^2 - 2*d2*m*n1^2*n2 + d2*n1^2 + d2*n1 + m*n1^2*n2^2 + n1^2*n2 + n1^2 - n1*n2 - 1 := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, n1 = 1 + (a : ℤ) := ⟨(n1 - 1).toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, d1 = 1 + (a : ℤ) + 1 + (b : ℤ) := ⟨(d1 - 2 - a).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, n2 = 1 + (c : ℤ) := ⟨(n2 - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, d2 = 1 + (c : ℤ) + 1 + (g : ℤ) := ⟨(d2 - 2 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, m = 1 + (h : ℤ) := ⟨(m - 1).toNat, by omega⟩
  ring_nf; positivity


theorem lo_SS2 (n2 d2 m : ℤ) (h3 : 1 ≤ n2) (h4 : n2 + 1 ≤ d2) (hm : 2 ≤ m) :
    0 ≤ (m - 1) * (d2 ^ 2 + 2 * d2 * n2 - n2 ^ 2) - d2 - n2 := by
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, n2 = 1 + (c : ℤ) := ⟨(n2 - 1).toNat, by omega⟩
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, d2 = 1 + (c : ℤ) + 1 + (g : ℤ) := ⟨(d2 - 2 - c).toNat, by omega⟩
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, m = 2 + (h : ℤ) := ⟨(m - 2).toNat, by omega⟩
  ring_nf; positivity

set_option maxHeartbeats 400000 in
/-- **An early stem misses every head** (odd L-correction), from the bounds of the two pieces. -/
theorem sepO_SjH_core (w : Word) (plus : Bool) (hpre : ¬ Standard.IsBase (stripTrailing Digit.two w)) (j i : ℕ)
    (hj : j < trailingCount Digit.two w) (x : Site)
    (hS : 1 - tOf (parentsAt (stripTrailing Digit.two w)).even ≤
        tCo (parentsAt (stripTrailing Digit.two w)).even (x - oStemPos w plus j) ∧
      tCo (parentsAt (stripTrailing Digit.two w)).even (x - oStemPos w plus j) ≤
        (parentsAt (stripTrailing Digit.two w)).even.den + (parentsAt (stripTrailing Digit.two w)).even.num - 1)
    (hH : (parentsAt (stripTrailing Digit.two w)).even.num - (parentsAt (stripTrailing Digit.two w)).even.den -
        tOf (parentsAt (stripTrailing Digit.two w)).even + 2 ≤
        tCo (parentsAt (stripTrailing Digit.two w)).even (x - oHeadPos w plus i) ∧
      tCo (parentsAt (stripTrailing Digit.two w)).even (x - oHeadPos w plus i) ≤
        2 * (parentsAt (stripTrailing Digit.two w)).even.den) : False := by
  obtain ⟨h1, h2, h3, h4, -, -, hdet⟩ := AltPieces.parents_facts hpre
  have hW : W1Odd w = W1Odd (stripTrailing Digit.two w) := (ConnectedL.W1Odd_strip_two w).symm
  have hm : (1 : ℤ) ≤ (trailingCount Digit.two w : ℤ) - (j : ℤ) := by omega
  rw [AltShiftGeom.tCo_sub] at hS hH
  simp only [oStemPos, oHeadPos, AltShiftGeom.tCo_add, tCo_altOff] at hS hH
  generalize hk : (trailingCount Digit.two w : ℤ) = k at *
  rcases Bool.eq_false_or_eq_true (W1Odd (stripTrailing Digit.two w)) with ho | ho <;> rw [hW, ho] at hS hH
  · cases plus
    · have hph : phase (stripTrailing Digit.two w) = 1 := by simpa [W1Odd] using ho
      rw [if_pos hph] at hdet
      simp only [oddKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, tOf, mul_zero, mul_one, mul_neg, zero_add, add_zero] at hS hH
      generalize (parentsAt (stripTrailing Digit.two w)).odd.num = n1 at *
      generalize (parentsAt (stripTrailing Digit.two w)).odd.den = d1 at *
      generalize (parentsAt (stripTrailing Digit.two w)).even.num = n2 at *
      generalize (parentsAt (stripTrailing Digit.two w)).even.den = d2 at *
      have mg := lo_SjH_tf n1 d1 n2 d2 (k - j) h1 (by omega) h3 (by omega) hm
      nlinarith [mg]
    · have hph : phase (stripTrailing Digit.two w) = 1 := by simpa [W1Odd] using ho
      rw [if_pos hph] at hdet
      simp only [oddKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, tOf, mul_zero, mul_one, mul_neg, zero_add, add_zero] at hS hH
      generalize (parentsAt (stripTrailing Digit.two w)).odd.num = n1 at *
      generalize (parentsAt (stripTrailing Digit.two w)).odd.den = d1 at *
      generalize (parentsAt (stripTrailing Digit.two w)).even.num = n2 at *
      generalize (parentsAt (stripTrailing Digit.two w)).even.den = d2 at *
      have mg := lo_SjH_tt n1 d1 n2 d2 (k - j) h1 (by omega) h3 (by omega) hm
      nlinarith [mg]
  · cases plus
    · have hph : ¬ phase (stripTrailing Digit.two w) = 1 := by simpa [W1Odd] using ho
      rw [if_neg hph] at hdet
      simp only [oddKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, tOf, mul_zero, mul_one, mul_neg, zero_add, add_zero] at hS hH
      generalize (parentsAt (stripTrailing Digit.two w)).odd.num = n1 at *
      generalize (parentsAt (stripTrailing Digit.two w)).odd.den = d1 at *
      generalize (parentsAt (stripTrailing Digit.two w)).even.num = n2 at *
      generalize (parentsAt (stripTrailing Digit.two w)).even.den = d2 at *
      have mg := lo_SjH_ff n1 d1 n2 d2 (k - j) h1 (by omega) h3 (by omega) hm
      nlinarith [mg]
    · have hph : ¬ phase (stripTrailing Digit.two w) = 1 := by simpa [W1Odd] using ho
      rw [if_neg hph] at hdet
      simp only [oddKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, tOf, mul_zero, mul_one, zero_add, add_zero] at hS hH
      generalize (parentsAt (stripTrailing Digit.two w)).odd.num = n1 at *
      generalize (parentsAt (stripTrailing Digit.two w)).odd.den = d1 at *
      generalize (parentsAt (stripTrailing Digit.two w)).even.num = n2 at *
      generalize (parentsAt (stripTrailing Digit.two w)).even.den = d2 at *
      have mg := lo_SjH_ft n1 d1 n2 d2 (k - j) h1 (by omega) h3 (by omega) hm
      nlinarith [mg]

set_option maxHeartbeats 400000 in
/-- **An early stem misses the bridge** (odd L-correction). -/
theorem sepO_SjB_core (w : Word) (plus : Bool) (hpre : ¬ Standard.IsBase (stripTrailing Digit.two w)) (j : ℕ)
    (hj : j < trailingCount Digit.two w) (x : Site)
    (hS : 1 - tOf (parentsAt (stripTrailing Digit.two w)).even ≤ tCo (parentsAt (stripTrailing Digit.two w)).even (x - oStemPos w plus j) ∧
      tCo (parentsAt (stripTrailing Digit.two w)).even (x - oStemPos w plus j) ≤ (parentsAt (stripTrailing Digit.two w)).even.den + (parentsAt (stripTrailing Digit.two w)).even.num - 1)
    (hB : InH (parentsAt (stripTrailing Digit.two w)).odd (x - oBridgePos w plus)) : False := by
  obtain ⟨h1, h2, h3, h4, -, -, hdet⟩ := AltPieces.parents_facts hpre
  obtain ⟨-, -, hmp, -⟩ := AltItem5.parent_hyps hpre
  have hW : W1Odd w = W1Odd (stripTrailing Digit.two w) := (ConnectedL.W1Odd_strip_two w).symm
  have hm : (1 : ℤ) ≤ (trailingCount Digit.two w : ℤ) - (j : ℤ) := by omega
  have hT : 0 ≤ tOf (parentsAt (stripTrailing Digit.two w)).odd := by simp only [tOf]; nlinarith
  have he : (parentsAt (stripTrailing Digit.two w)).odd.num * (parentsAt (stripTrailing Digit.two w)).even.den - (parentsAt (stripTrailing Digit.two w)).even.num * (parentsAt (stripTrailing Digit.two w)).odd.den = 1 ∨
      (parentsAt (stripTrailing Digit.two w)).odd.num * (parentsAt (stripTrailing Digit.two w)).even.den - (parentsAt (stripTrailing Digit.two w)).even.num * (parentsAt (stripTrailing Digit.two w)).odd.den = -1 := by
    rw [hdet]; split_ifs <;> simp
  have cb := LSepBounds.cross_bounds _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ he _ hB
  rw [hmp] at cb
  have p1 := mul_le_mul_of_nonneg_left hS.1 hT
  have p2 := mul_le_mul_of_nonneg_left hS.2 hT
  clear hS
  rw [AltShiftGeom.tCo_sub] at p1 p2 cb
  simp only [oStemPos, TileHalfTurnL.oBridgePos, AltShiftGeom.tCo_add, tCo_altOff] at p1 p2 cb
  generalize hk : (trailingCount Digit.two w : ℤ) = k at *
  rcases Bool.eq_false_or_eq_true (W1Odd (stripTrailing Digit.two w)) with ho | ho <;> rw [hW, ho] at p1 p2 cb
  · cases plus
    · have hph : phase (stripTrailing Digit.two w) = 1 := by simpa [W1Odd] using ho
      rw [if_pos hph] at hdet
      obtain ⟨cb1, cb2⟩ := (cb.1) hdet
      simp only [oddKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, tOf, mul_zero, mul_one, mul_neg, zero_add, add_zero] at p1 p2 cb1 cb2
      generalize (parentsAt (stripTrailing Digit.two w)).odd.num = n1 at *
      generalize (parentsAt (stripTrailing Digit.two w)).odd.den = d1 at *
      generalize (parentsAt (stripTrailing Digit.two w)).even.num = n2 at *
      generalize (parentsAt (stripTrailing Digit.two w)).even.den = d2 at *
      have mg := lo_SjB_tf n1 d1 n2 d2 (k - j) h1 (by omega) h3 (by omega) hm
      have hde : (d1 ^ 2 + 2 * d1 * n1 - n1 ^ 2) * (n1 * d2 - n2 * d1) = (d1 ^ 2 + 2 * d1 * n1 - n1 ^ 2) * 1 := by rw [hdet]
      nlinarith [mg, hde]
    · have hph : phase (stripTrailing Digit.two w) = 1 := by simpa [W1Odd] using ho
      rw [if_pos hph] at hdet
      obtain ⟨cb1, cb2⟩ := (cb.1) hdet
      simp only [oddKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, tOf, mul_zero, mul_one, zero_add, add_zero] at p1 p2 cb1 cb2
      generalize (parentsAt (stripTrailing Digit.two w)).odd.num = n1 at *
      generalize (parentsAt (stripTrailing Digit.two w)).odd.den = d1 at *
      generalize (parentsAt (stripTrailing Digit.two w)).even.num = n2 at *
      generalize (parentsAt (stripTrailing Digit.two w)).even.den = d2 at *
      have mg := lo_SjB_tt n1 d1 n2 d2 (k - j) h1 (by omega) h3 (by omega) hm
      have hde : (d1 ^ 2 + 2 * d1 * n1 - n1 ^ 2) * (n1 * d2 - n2 * d1) = (d1 ^ 2 + 2 * d1 * n1 - n1 ^ 2) * 1 := by rw [hdet]
      nlinarith [mg, hde]
  · cases plus
    · have hph : ¬ phase (stripTrailing Digit.two w) = 1 := by simpa [W1Odd] using ho
      rw [if_neg hph] at hdet
      obtain ⟨cb1, cb2⟩ := (cb.2) hdet
      simp only [oddKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, tOf, mul_zero, mul_one, mul_neg, zero_add, add_zero] at p1 p2 cb1 cb2
      generalize (parentsAt (stripTrailing Digit.two w)).odd.num = n1 at *
      generalize (parentsAt (stripTrailing Digit.two w)).odd.den = d1 at *
      generalize (parentsAt (stripTrailing Digit.two w)).even.num = n2 at *
      generalize (parentsAt (stripTrailing Digit.two w)).even.den = d2 at *
      have mg := lo_SjB_ff n1 d1 n2 d2 (k - j) h1 (by omega) h3 (by omega) hm
      have hde : (d1 ^ 2 + 2 * d1 * n1 - n1 ^ 2) * (n1 * d2 - n2 * d1) = (d1 ^ 2 + 2 * d1 * n1 - n1 ^ 2) * (-1) := by rw [hdet]
      nlinarith [mg, hde]
    · have hph : ¬ phase (stripTrailing Digit.two w) = 1 := by simpa [W1Odd] using ho
      rw [if_neg hph] at hdet
      obtain ⟨cb1, cb2⟩ := (cb.2) hdet
      simp only [oddKCoeff, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, tOf, mul_zero, mul_one, add_zero] at p1 p2 cb1 cb2
      generalize (parentsAt (stripTrailing Digit.two w)).odd.num = n1 at *
      generalize (parentsAt (stripTrailing Digit.two w)).odd.den = d1 at *
      generalize (parentsAt (stripTrailing Digit.two w)).even.num = n2 at *
      generalize (parentsAt (stripTrailing Digit.two w)).even.den = d2 at *
      have mg := lo_SjB_ft n1 d1 n2 d2 (k - j) h1 (by omega) h3 (by omega) hm
      have hde : (d1 ^ 2 + 2 * d1 * n1 - n1 ^ 2) * (n1 * d2 - n2 * d1) = (d1 ^ 2 + 2 * d1 * n1 - n1 ^ 2) * (-1) := by rw [hdet]
      nlinarith [mg, hde]

set_option maxHeartbeats 400000 in
/-- **Two stems at least two apart do not meet** (odd L-correction). -/
theorem sepO_SS2_core (w : Word) (plus : Bool) (hpre : ¬ Standard.IsBase (stripTrailing Digit.two w)) (j j' : ℕ)
    (hjj : j + 2 ≤ j') (x : Site)
    (hS : 1 - tOf (parentsAt (stripTrailing Digit.two w)).even ≤ tCo (parentsAt (stripTrailing Digit.two w)).even (x - oStemPos w plus j) ∧
      tCo (parentsAt (stripTrailing Digit.two w)).even (x - oStemPos w plus j) ≤ (parentsAt (stripTrailing Digit.two w)).even.den + (parentsAt (stripTrailing Digit.two w)).even.num - 1)
    (hS2 : 1 - tOf (parentsAt (stripTrailing Digit.two w)).even ≤ tCo (parentsAt (stripTrailing Digit.two w)).even (x - oStemPos w plus j') ∧
      tCo (parentsAt (stripTrailing Digit.two w)).even (x - oStemPos w plus j') ≤ (parentsAt (stripTrailing Digit.two w)).even.den + (parentsAt (stripTrailing Digit.two w)).even.num - 1) : False := by
  obtain ⟨h1, h2, h3, h4, -, -, -⟩ := AltPieces.parents_facts hpre
  have hW : W1Odd w = W1Odd (stripTrailing Digit.two w) := (ConnectedL.W1Odd_strip_two w).symm
  rw [AltShiftGeom.tCo_sub] at hS hS2
  simp only [oStemPos, AltShiftGeom.tCo_add, tCo_altOff] at hS hS2
  rcases Bool.eq_false_or_eq_true (W1Odd (stripTrailing Digit.two w)) with ho | ho <;> rw [hW, ho] at hS hS2
  · cases plus
    · have hph : phase (stripTrailing Digit.two w) = 1 := by simpa [W1Odd] using ho
      simp only [oddKCoeff, Prod.smul_mk, smul_eq_mul, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, tOf, mul_zero, mul_one, mul_neg] at hS hS2
      generalize (parentsAt (stripTrailing Digit.two w)).odd.num = n1 at *
      generalize (parentsAt (stripTrailing Digit.two w)).odd.den = d1 at *
      generalize (parentsAt (stripTrailing Digit.two w)).even.num = n2 at *
      generalize (parentsAt (stripTrailing Digit.two w)).even.den = d2 at *
      have mg := lo_SS2 n2 d2 ((j' : ℤ) - (j : ℤ)) h3 (by omega) (by omega)
      nlinarith [mg]
    · have hph : phase (stripTrailing Digit.two w) = 1 := by simpa [W1Odd] using ho
      simp only [oddKCoeff, Prod.smul_mk, smul_eq_mul, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, tOf, mul_zero, mul_one] at hS hS2
      generalize (parentsAt (stripTrailing Digit.two w)).odd.num = n1 at *
      generalize (parentsAt (stripTrailing Digit.two w)).odd.den = d1 at *
      generalize (parentsAt (stripTrailing Digit.two w)).even.num = n2 at *
      generalize (parentsAt (stripTrailing Digit.two w)).even.den = d2 at *
      have mg := lo_SS2 n2 d2 ((j' : ℤ) - (j : ℤ)) h3 (by omega) (by omega)
      nlinarith [mg]
  · cases plus
    · have hph : ¬ phase (stripTrailing Digit.two w) = 1 := by simpa [W1Odd] using ho
      simp only [oddKCoeff, Prod.smul_mk, smul_eq_mul, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, tOf, mul_zero, mul_one, mul_neg] at hS hS2
      generalize (parentsAt (stripTrailing Digit.two w)).odd.num = n1 at *
      generalize (parentsAt (stripTrailing Digit.two w)).odd.den = d1 at *
      generalize (parentsAt (stripTrailing Digit.two w)).even.num = n2 at *
      generalize (parentsAt (stripTrailing Digit.two w)).even.den = d2 at *
      have mg := lo_SS2 n2 d2 ((j' : ℤ) - (j : ℤ)) h3 (by omega) (by omega)
      nlinarith [mg]
    · have hph : ¬ phase (stripTrailing Digit.two w) = 1 := by simpa [W1Odd] using ho
      simp only [oddKCoeff, Prod.smul_mk, smul_eq_mul, vP1, vP2, vQ1, vQ2, texV1Odd,
        texV1Even, texV2, tCo, tOf, mul_zero, mul_one] at hS hS2
      generalize (parentsAt (stripTrailing Digit.two w)).odd.num = n1 at *
      generalize (parentsAt (stripTrailing Digit.two w)).odd.den = d1 at *
      generalize (parentsAt (stripTrailing Digit.two w)).even.num = n2 at *
      generalize (parentsAt (stripTrailing Digit.two w)).even.den = d2 at *
      have mg := lo_SS2 n2 d2 ((j' : ℤ) - (j : ℤ)) h3 (by omega) (by omega)
      nlinarith [mg]

end FLatticePaper.Tiles.LSepOdd
