import FLatticePaper.Tiles.JointGlue

/-! # Pieces translated from a respected decomposition

If an odometer `o` respects a decomposition, a piece with the same odometer as one of its pieces, placed at the offset translated
by `t` and with the affine factor increased by `Δa`, is `o(· - t) + Δaᵀ·` up to a constant on its placed domain (`transport_val`).
Pieces translated by the same `t` and `Δa` from pieces of one respected decomposition therefore agree with constants on their
overlaps (`transport_agree`): the pairs and the triangle of the L-corrected decompositions that occur in the alternate
decompositions of the prefix. -/

namespace FLatticePaper.Tiles.LTransport

open FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily
open FLatticePaper.Tiles.JointGlue (pieceVal)

theorem mem_placed_sub (p : Piece) (t y : Site) :
    y ∈ { p with off := p.off + t }.placed ↔ y - t ∈ p.placed := by
  simp only [Piece.placed, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by abel⟩
  · rintro ⟨x, hx, hxy⟩; exact ⟨x, hx, by rw [← add_assoc, hxy]; abel⟩

/-- **A translated piece.** -/
theorem transport_val (o : PartialOdometer) (ps : List Piece) (hR : RespectsPieces o ps) (p : Piece) (hp : p ∈ ps)
    (hexc : p.exc = ∅) (t da : Site) :
    ∃ c : ℤ, ∀ y, y - t ∈ p.placed →
      pieceVal { p with off := p.off + t, aff := p.aff + da } y + c = o.val (y - t) + dotS da y := by
  obtain ⟨b, hb⟩ := hR.2 p hp
  refine ⟨b - dotS p.aff t, fun y hy => ?_⟩
  have e := hb (y - t) hy (by rw [hexc]; exact Set.notMem_empty _)
  have e2 : y - (p.off + t) = y - t - p.off := by abel
  simp only [pieceVal, e2]
  rw [e]
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  ring

/-- **Translated pieces agree.** Two pieces of a respected decomposition (with no exceptional points), translated by the same
`t` with the same increase `Δa` of the affine factor, agree with constants on the overlap of the translates. -/
theorem transport_agree (o : PartialOdometer) (ps : List Piece) (hR : RespectsPieces o ps) (p q : Piece) (hp : p ∈ ps)
    (hq : q ∈ ps) (hpe : p.exc = ∅) (hqe : q.exc = ∅) (t da : Site) :
    ∃ cp cq : ℤ, ∀ y, y - t ∈ p.placed → y - t ∈ q.placed →
      pieceVal { p with off := p.off + t, aff := p.aff + da } y + cp =
        pieceVal { q with off := q.off + t, aff := q.aff + da } y + cq := by
  obtain ⟨cp, hcp⟩ := transport_val o ps hR p hp hpe t da
  obtain ⟨cq, hcq⟩ := transport_val o ps hR q hq hqe t da
  exact ⟨cp, cq, fun y h1 h2 => by rw [hcp y h1, hcq y h2]⟩

theorem mem_placed_std (R : PartialOdometer) (o a y : Site) : y ∈ (stdPiece R o a).placed ↔ y - o ∈ R.dom := by
  simp only [Piece.placed, stdPiece, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h; exact ⟨y - o, h, by abel⟩

/-- **Consecutive copies of a lattice compatible odometer.** If `R(x + v) - R(x) - bᵀx = c` wherever both points lie in its domain,
the copies at `o` (affine factor `a`) and at `o + v` (affine factor `a + b`) agree on their overlap with the constants
`0` and `c - bᵀ(o + v)`. -/
theorem chain_agree (R : PartialOdometer) (o a v b : Site) (c : ℤ)
    (hc : ∀ x, x ∈ R.dom → x + v ∈ R.dom → R.val (x + v) - R.val x - dotS b x = c) (y : Site)
    (h1 : y ∈ (stdPiece R o a).placed) (h2 : y ∈ (stdPiece R (o + v) (a + b)).placed) :
    pieceVal (stdPiece R o a) y = pieceVal (stdPiece R (o + v) (a + b)) y + (c - dotS b (o + v)) := by
  rw [mem_placed_std] at h1 h2
  have e : y - (o + v) + v = y - o := by abel
  have hx := hc (y - (o + v)) h2 (by rw [e]; exact h1)
  rw [e] at hx
  simp only [pieceVal, stdPiece] at hx ⊢
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at hx ⊢
  linarith

/-- A piece moved by `t`, with its affine factor increased by `Δa` and its exceptional set translated by `t`. -/
def mvx (t da : Site) (p : Piece) : Piece := { p with off := p.off + t, aff := p.aff + da, exc := {y | y - t ∈ p.exc} }

theorem mem_placed_mvx (p : Piece) (t da y : Site) : y ∈ (mvx t da p).placed ↔ y - t ∈ p.placed :=
  mem_placed_sub p t y

theorem mem_exc_mvx (p : Piece) (t da y : Site) : y ∈ (mvx t da p).exc ↔ y - t ∈ p.exc := Iff.rfl

/-- **A translated piece with exceptional points**: on the placed domain of the translate, outside the translated exceptional
set, the translate is `o(· - t) + Δaᵀ·` up to a constant. -/
theorem transport_val_exc (o : PartialOdometer) (ps : List Piece) (hR : RespectsPieces o ps) (p : Piece) (hp : p ∈ ps)
    (t da : Site) :
    ∃ c : ℤ, ∀ y, y ∈ (mvx t da p).placed → y ∉ (mvx t da p).exc → pieceVal (mvx t da p) y + c = o.val (y - t) + dotS da y := by
  obtain ⟨b, hb⟩ := hR.2 p hp
  refine ⟨b - dotS p.aff t, fun y hy hye => ?_⟩
  have e := hb (y - t) ((mem_placed_mvx p t da y).1 hy) hye
  have e2 : y - (p.off + t) = y - t - p.off := by abel
  simp only [pieceVal, mvx, e2]
  rw [e]
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  ring

/-- **Translated pieces with exceptional points agree** outside their translated exceptional sets. -/
theorem transport_agree_exc (o : PartialOdometer) (ps : List Piece) (hR : RespectsPieces o ps) (p q : Piece) (hp : p ∈ ps)
    (hq : q ∈ ps) (t da : Site) :
    ∃ cp cq : ℤ, ∀ y, y ∈ (mvx t da p).placed → y ∈ (mvx t da q).placed → y ∉ (mvx t da p).exc → y ∉ (mvx t da q).exc →
      pieceVal (mvx t da p) y + cp = pieceVal (mvx t da q) y + cq := by
  obtain ⟨cp, hcp⟩ := transport_val_exc o ps hR p hp t da
  obtain ⟨cq, hcq⟩ := transport_val_exc o ps hR q hq t da
  exact ⟨cp, cq, fun y h1 h2 h3 h4 => by rw [hcp y h1 h3, hcq y h2 h4]⟩

end FLatticePaper.Tiles.LTransport
