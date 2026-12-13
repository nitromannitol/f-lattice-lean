/-! The integer arithmetic of the near-q prices.

Each near-q price is a sum `H + 2k - l` (the W0 competing gap) or `Ĥ + 2k + l` (the W1 price), with `l ∈ {0,1}` and
`k` the number of the dispatched source. The inputs are bounds on the gap functions `H` and `Ĥ` over the whole of
`E_Z`:

* saved3, W0: `H ≥ 0` on `E_Z` (the whole-E_Z three-case theorem), with `k ≥ 1` for a dispatched saved3 odd;
* saved1, W0: `H ≥ 1` on `E_Z` (the intrinsic-chain maximum), with `k ≥ 0`;
* saved3, W1: `Ĥ ≥ -1` on `E_Z`, with `k ≥ 1`;
* saved1, W1: `Ĥ ≥ 0` on `E_Z` (from `max_E Φ⁺ ≤ c0 + 2` and the birth identity `Ψ = c0 + 2 - Φ⁺`), with `k ≥ 0`.

The lemmas below state only this arithmetic. The bounds on `H` and `Ĥ` are hypotheses here; they are not proved in Lean. -/

namespace FLatticePaper.Construction.NearQPrices

/-- W0, saved3: the normalized competing gap `H + 2k - l` is nonnegative. -/
theorem w0_gap_saved3 {H k l : Int} (hl : l = 0 ∨ l = 1) (hH : 0 ≤ H) (hk : 1 ≤ k) :
    0 ≤ H + 2 * k - l := by
  rcases hl with rfl | rfl <;> omega

/-- W0, saved1: the normalized competing gap `H + 2k - l` is nonnegative, even for `k = 0`. -/
theorem w0_gap_saved1 {H k l : Int} (hl : l = 0 ∨ l = 1) (hH : 1 ≤ H) (hk : 0 ≤ k) :
    0 ≤ H + 2 * k - l := by
  rcases hl with rfl | rfl <;> omega

/-- W1, saved3: the W1 price `Ĥ + 2k + l` is at least one. -/
theorem w1_price_saved3 {H k l : Int} (hl : l = 0 ∨ l = 1) (hH : -1 ≤ H) (hk : 1 ≤ k) :
    1 ≤ H + 2 * k + l := by
  rcases hl with rfl | rfl <;> omega

/-- W1, saved1: the W1 price `Ĥ + 2k + l` is nonnegative. -/
theorem w1_price_saved1 {H k l : Int} (hl : l = 0 ∨ l = 1) (hH : 0 ≤ H) (hk : 0 ≤ k) :
    0 ≤ H + 2 * k + l := by
  rcases hl with rfl | rfl <;> omega

end FLatticePaper.Construction.NearQPrices
