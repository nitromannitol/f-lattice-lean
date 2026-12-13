import FLatticePaper.Tiles.CorrectedWalkZero

/-! # An L-correction against the adjacent copy of the odd register: the gluing

In a corrected decomposition after a `3`, an L-correction entry `o` (placed at `offL` with affine factor `affL`) and the
adjacent copy of `T(p_1)` (`oP` placed at `offP` with `affP`) are compared through the short L-correction of the child: every
piece of the decomposition of `o`, placed with the entry, is a piece of that short L-correction up to one translation `t` and
one affine shift `α`, and so is the copy of `T(p_1)`. The pieces of the short L-correction agree with constants `κ`, the
pieces of `o` are covered and their overlap graph is connected, so `o` and `oP` differ by one constant on their overlap. The
matching of the pieces is the hypothesis `hemb`. -/

namespace FLatticePaper.Tiles.CorrectedLAdjacentGlue

open FLatticePaper.Tiles FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointGlue
open FLatticePaper.Tiles.TileCompatInputs (PairCompat)

theorem mem_placed_iff (p : Piece) (x : ℤ × ℤ) : x ∈ p.placed ↔ x - p.off ∈ p.odo.dom := by
  simp only [Piece.placed, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa using hz
  · intro h
    exact ⟨_, h, sub_add_cancel _ _⟩

/-- **An L-correction entry and the adjacent copy differ by one constant** when both embed into a decomposition whose
pieces agree. -/
theorem pairCompat_of_embedding {rs ps qs : List Piece} {o oP : PartialOdometer} {κ : ℕ → ℤ} {σ : ℕ → ℕ}
    {offL affL offP affP t α : ℤ × ℤ} {iL iP jP : ℕ}
    (hL : rs[iL]? = some (stdPiece o offL affL)) (hP : rs[iP]? = some (stdPiece oP offP affP))
    (hR : RespectsPieces o ps) (hcov : PiecesCovered ps) (hconn : (overlapGraph (goodPart ps)).Connected)
    (hag : PiecesAgree qs κ)
    (hemb : ∀ i (hi : i < ps.length), ∃ q, qs[σ i]? = some q ∧ q.odo = (ps.get ⟨i, hi⟩).odo ∧
      q.off = (ps.get ⟨i, hi⟩).off + offL + t ∧ q.aff = (ps.get ⟨i, hi⟩).aff + affL + α ∧
      ∀ y, y + offL + t ∈ q.exc → y ∈ (ps.get ⟨i, hi⟩).exc)
    (hPq : ∃ q, qs[jP]? = some q ∧ q.odo = oP ∧ q.off = offP + t ∧ q.aff = affP + α ∧ q.exc = ∅) :
    PairCompat rs iL iP := by
  intro p q hp hq
  rw [hL] at hp
  rw [hP] at hq
  obtain rfl := Option.some.inj hp
  obtain rfl := Option.some.inj hq
  choose b hb using hR.2
  choose qe hqe using hemb
  obtain ⟨qP, hqP, hPo, hPoff, hPaff, hPexc⟩ := hPq
  have hq' : ∀ i : Fin ps.length, qs[σ i]? = some (qe i i.2) ∧ (qe i i.2).odo = (ps.get i).odo ∧
      (qe i i.2).off = (ps.get i).off + offL + t ∧ (qe i i.2).aff = (ps.get i).aff + affL + α ∧
      ∀ y, y + offL + t ∈ (qe i i.2).exc → y ∈ (ps.get i).exc := fun i => hqe i i.2
  -- a point of a piece of `o`, read in the matched piece
  have read : ∀ (i : Fin ps.length) (y : ℤ × ℤ), y ∈ (ps.get i).placed → y ∉ (ps.get i).exc →
      y + offL + t ∈ (qe i i.2).placed ∧ y + offL + t ∉ (qe i i.2).exc ∧
      pieceVal (qe i i.2) (y + offL + t) = o.val y - b (ps.get i) (List.get_mem ps i) - dotS (ps.get i).aff y +
        dotS ((ps.get i).aff + affL + α) (y + offL + t) := by
    intro i y hy hy'
    obtain ⟨-, ho, hoff, haff, hexc⟩ := hq' i
    have e := hb _ (List.get_mem ps i) y hy hy'
    have hy0 := (mem_placed_iff _ y).1 hy
    have ey : y + offL + t - (qe i i.2).off = y - (ps.get i).off := by rw [hoff]; abel
    refine ⟨(mem_placed_iff _ _).2 (by rw [ey, ho]; exact hy0), fun h => hy' (hexc y h), ?_⟩
    simp only [pieceVal]
    rw [ey, ho, haff]
    linarith
  -- the constant of a piece
  let d : Fin ps.length → ℤ := fun i =>
    b (ps.get i) (List.get_mem ps i) - κ (σ i) - dotS (ps.get i).aff (offL + t)
  have hadj : ∀ i j, (overlapGraph (goodPart ps)).Adj i j → d i = d j := by
    intro i j h
    obtain ⟨-, x, hxi, hxj⟩ := h
    obtain ⟨mi, ni, vi⟩ := read i x.1 hxi.1 hxi.2
    obtain ⟨mj, nj, vj⟩ := read j x.1 hxj.1 hxj.2
    have a := hag _ _ _ _ (hq' i).1 (hq' j).1 _ mi mj ni nj
    simp only [d, dotS, Prod.fst_add, Prod.snd_add] at vi vj a ⊢
    linarith
  have hreach : ∀ i j, (overlapGraph (goodPart ps)).Reachable i j → d i = d j := by
    intro i j ⟨w⟩
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  obtain ⟨i0⟩ := hconn.nonempty
  refine ⟨κ jP + d i0 + dotS affP t - dotS affL t, fun x hx hx' _ _ => ?_⟩
  have hy : x - offL ∈ o.dom := JointRot.mem_placed.1 hx
  have hxP : x - offP ∈ oP.dom := JointRot.mem_placed.1 hx'
  rw [hR.1] at hy
  obtain ⟨i, p0, hp0, hyp, hye⟩ := hcov _ hy
  obtain ⟨hi, ep⟩ := CorrectedWalkZero.get_of hp0
  subst ep
  set j : Fin ps.length := ⟨i, hi⟩
  obtain ⟨mi, ni, vi⟩ := read j (x - offL) hyp hye
  have ex : x - offL + offL + t = x + t := by abel
  rw [ex] at mi ni vi
  have mP : x + t ∈ qP.placed := (mem_placed_iff _ _).2 (by rw [hPoff, hPo]; simpa using hxP)
  have nP : x + t ∉ qP.exc := by rw [hPexc]; simp
  have a := hag _ _ _ _ (hq' j).1 hqP _ mi mP ni nP
  have dj := hreach i0 j (hconn.preconnected i0 j)
  have vP : pieceVal qP (x + t) = oP.val (x - offP) + dotS (affP + α) (x + t) := by
    simp only [pieceVal]
    rw [hPoff, hPo, hPaff, show x + t - (offP + t) = x - offP by abel]
  simp only [pieceVal, stdPiece]
  simp only [d, dotS, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at vi vP a dj ⊢
  linarith

end FLatticePaper.Tiles.CorrectedLAdjacentGlue
