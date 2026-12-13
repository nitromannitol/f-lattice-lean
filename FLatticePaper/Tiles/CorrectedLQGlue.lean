import FLatticePaper.Tiles.CorrectedLQ

/-! # One constant on an overlap from two routes

Two entries `L`, `Q` of a decomposition differ by one constant on their overlap when the overlap is covered by a part `P`, on
which they differ by one constant, and by the good part of a third entry `M` that is compatible with both; one common point of
the three entries in `P` ties the two constants. Used for the L entries of the even alternate decomposition after a `3` against
the copies of `T(q_1)` opposite to them: `P` is the part of the overlap where both are translates of the even alternate odometer
one level down, `M` the other L entry. -/

namespace FLatticePaper.Tiles.CorrectedLQGlue

open FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointGlue (pieceVal)
open FLatticePaper.Tiles.TileCompatInputs (PairCompat)

/-- **One constant on the overlap of two entries**, from a part where they differ by one constant and a third entry compatible
with both, tied at one common point. -/
theorem pairCompat_glue {rs : List Piece} {iL iQ : ℕ} (iM : ℕ) (P : ℤ × ℤ → Prop)
    (hA : ∃ cA : ℤ, ∀ p q, rs[iL]? = some p → rs[iQ]? = some q → ∀ x ∈ p.placed, x ∈ q.placed → x ∉ p.exc →
      x ∉ q.exc → P x → pieceVal p x - pieceVal q x = cA)
    (hLM : PairCompat rs iL iM) (hMQ : PairCompat rs iM iQ)
    (hcov : ∀ p q, rs[iL]? = some p → rs[iQ]? = some q → ∀ x ∈ p.placed, x ∈ q.placed → x ∉ p.exc → x ∉ q.exc →
      P x ∨ ∃ r, rs[iM]? = some r ∧ x ∈ r.placed ∧ x ∉ r.exc)
    (tie : ∃ p q r, rs[iL]? = some p ∧ rs[iQ]? = some q ∧ rs[iM]? = some r ∧
      ∃ x ∈ p.placed, x ∈ q.placed ∧ x ∈ r.placed ∧ x ∉ p.exc ∧ x ∉ q.exc ∧ x ∉ r.exc ∧ P x) :
    PairCompat rs iL iQ := by
  intro p q hp hq
  obtain ⟨cA, hcA⟩ := hA
  obtain ⟨p0, q0, r0, hp0, hq0, hr0, x0, hx0p, hx0q, hx0r, hx0p', hx0q', hx0r', hx0P⟩ := tie
  rw [hp] at hp0
  rw [hq] at hq0
  obtain rfl := Option.some.inj hp0
  obtain rfl := Option.some.inj hq0
  obtain ⟨c1, h1⟩ := hLM p r0 hp hr0
  obtain ⟨c2, h2⟩ := hMQ r0 q hr0 hq
  have tie' : c1 + c2 = cA := by
    have a := h1 x0 hx0p hx0r hx0p' hx0r'
    have b := h2 x0 hx0r hx0q hx0r' hx0q'
    have c := hcA p q hp hq x0 hx0p hx0q hx0p' hx0q' hx0P
    linarith
  refine ⟨cA, fun x hxp hxq hxp' hxq' => ?_⟩
  rcases hcov p q hp hq x hxp hxq hxp' hxq' with hP | ⟨r, hr, hxr, hxr'⟩
  · exact hcA p q hp hq x hxp hxq hxp' hxq' hP
  · rw [hr0] at hr
    obtain rfl := Option.some.inj hr
    have a := h1 x hxp hxr hxp' hxr'
    have b := h2 x hxr hxq hxr' hxq'
    linarith

/-- **One constant on the overlap through a third entry**: two entries whose overlap lies in the good part of a third entry
compatible with both. -/
theorem pairCompat_trans {rs : List Piece} {iL iQ : ℕ} (iM : ℕ) (hLM : PairCompat rs iL iM) (hMQ : PairCompat rs iM iQ)
    (hcov : ∀ p q, rs[iL]? = some p → rs[iQ]? = some q → ∀ x ∈ p.placed, x ∈ q.placed → x ∉ p.exc → x ∉ q.exc →
      ∃ r, rs[iM]? = some r ∧ x ∈ r.placed ∧ x ∉ r.exc) :
    PairCompat rs iL iQ := by
  intro p q hp hq
  by_cases hr : ∃ r, rs[iM]? = some r
  · obtain ⟨r, hr⟩ := hr
    obtain ⟨c1, h1⟩ := hLM p r hp hr
    obtain ⟨c2, h2⟩ := hMQ r q hr hq
    refine ⟨c1 + c2, fun x hxp hxq hxp' hxq' => ?_⟩
    obtain ⟨r', hr', hxr, hxr'⟩ := hcov p q hp hq x hxp hxq hxp' hxq'
    rw [hr] at hr'
    obtain rfl := Option.some.inj hr'
    have a := h1 x hxp hxr hxp' hxr'
    have b := h2 x hxr hxq hxr' hxq'
    linarith
  · refine ⟨0, fun x hxp hxq hxp' hxq' => ?_⟩
    obtain ⟨r, hr', -⟩ := hcov p q hp hq x hxp hxq hxp' hxq'
    exact absurd ⟨r, hr'⟩ hr

end FLatticePaper.Tiles.CorrectedLQGlue
