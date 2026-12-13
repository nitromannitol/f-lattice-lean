import FLatticePaper.Tiles.CorrectedLQOppStd

/-! # Gluing a connected middle to two endpoint pieces

A translated connected decomposition determines a common constant. Two good
contacts extend it to endpoint pieces, while an additional exceptional set may
be removed from the final endpoint. -/

namespace FLatticePaper.Tiles.CorrectedRunGlue

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open JointFamily

/-- Membership in a moved piece, read in its original frame. -/
theorem mem_moved (p : Piece) (s a y : Site) :
    y ∈ (CorrectedLAdjacentP.moved s a p).placed ↔ y - s ∈ p.placed := by
  change y ∈ { p with off := p.off + s }.placed ↔ y - s ∈ p.placed
  exact LTransport.mem_placed_sub p s y

/-- The original exceptional set of a moved piece is translated with it. -/
theorem not_mem_moved_exc (p : Piece) (s a y : Site) :
    y ∉ (CorrectedLAdjacentP.moved s a p).exc ↔ y - s ∉ p.exc := by
  rfl

/-- A function constant on a connected middle has the same constant on each
endpoint when the endpoints have good contacts with the translated middle. -/
theorem const_with_endpoints (prior : List Piece) (p q : Piece) (s : Site) (E : Set Site)
    (hconn : (overlapGraph (JointGlue.goodPart prior)).Connected)
    (hcov : JointGlue.PiecesCovered prior) (F : Site → ℤ)
    (hprior : ∀ v ∈ prior, ∃ c : ℤ, ∀ x ∈ v.placed, x ∉ v.exc → F (x + s) = c)
    (hfirst : ∃ c : ℤ, ∀ x ∈ p.placed, x ∉ p.exc → F x = c)
    (hlast : ∃ c : ℤ, ∀ x ∈ q.placed, x ∉ q.exc → x ∉ E → F x = c)
    (hfirst_contact : ∃ x ∈ p.placed, x ∉ p.exc ∧ x - s ∈ pieceUnion prior)
    (hlast_contact : ∃ x ∈ q.placed, x ∉ q.exc ∧ x ∉ E ∧ x - s ∈ pieceUnion prior) :
    ∃ c : ℤ, (∀ x, x - s ∈ pieceUnion prior → F x = c) ∧
      (∀ x ∈ p.placed, x ∉ p.exc → F x = c) ∧
      (∀ x ∈ q.placed, x ∉ q.exc → x ∉ E → F x = c) := by
  obtain ⟨c, hc⟩ := CorrectedLQ.const_of_pieces prior hconn hcov (fun x => F (x + s)) hprior
  have hmiddle : ∀ x, x - s ∈ pieceUnion prior → F x = c := by
    intro x hx
    simpa only [sub_add_cancel] using hc (x - s) hx
  obtain ⟨cp, hp⟩ := hfirst
  obtain ⟨cq, hq⟩ := hlast
  obtain ⟨xp, hxp, hxpe, hxpm⟩ := hfirst_contact
  obtain ⟨xq, hxq, hxqe, hxqE, hxqm⟩ := hlast_contact
  have hp_eq : cp = c := (hp xp hxp hxpe).symm.trans (hmiddle xp hxpm)
  have hq_eq : cq = c := (hq xq hxq hxqe hxqE).symm.trans (hmiddle xq hxqm)
  refine ⟨c, hmiddle, ?_, ?_⟩
  · intro x hx hxe
    rw [hp_eq] at hp
    exact hp x hx hxe
  · intro x hx hxe hxE
    rw [hq_eq] at hq
    exact hq x hx hxe hxE

/-- Glue pointwise domain membership and a common value from a connected middle
and two endpoint pieces. Only the final endpoint requires the additional
exceptional set to be avoided. -/
theorem glue_with_endpoints (prior : List Piece) (p q : Piece) (s a : Site) (E : Set Site)
    (hconn : (overlapGraph (JointGlue.goodPart prior)).Connected)
    (hprior_cov : JointGlue.PiecesCovered prior)
    (hfull_cov : JointGlue.PiecesCovered (p :: (prior.map (CorrectedLAdjacentP.moved s a) ++ [q])))
    (F : Site → ℤ) (D : Site → Prop)
    (hprior : ∀ v ∈ prior, ∃ c : ℤ, ∀ x ∈ (CorrectedLAdjacentP.moved s a v).placed,
      x ∉ (CorrectedLAdjacentP.moved s a v).exc → D x ∧ F x = c)
    (hfirst : ∃ c : ℤ, ∀ x ∈ p.placed, x ∉ p.exc → D x ∧ F x = c)
    (hlast : ∃ c : ℤ, ∀ x ∈ q.placed, x ∉ q.exc → x ∉ E → D x ∧ F x = c)
    (hfirst_contact : ∃ x ∈ p.placed, x ∉ p.exc ∧ x - s ∈ pieceUnion prior)
    (hlast_contact : ∃ x ∈ q.placed, x ∉ q.exc ∧ x ∉ E ∧ x - s ∈ pieceUnion prior) :
    ∃ c : ℤ, ∀ x ∈ pieceUnion (p :: (prior.map (CorrectedLAdjacentP.moved s a) ++ [q])),
      x ∉ E → D x ∧ F x = c := by
  have hm : ∀ v ∈ prior, ∃ c : ℤ, ∀ x ∈ v.placed, x ∉ v.exc → F (x + s) = c := by
    intro v hv
    obtain ⟨c, hc⟩ := hprior v hv
    refine ⟨c, fun x hx he => ?_⟩
    have hp : x + s ∈ (CorrectedLAdjacentP.moved s a v).placed := (mem_moved v s a (x + s)).2 (by simpa using hx)
    have hpe : x + s ∉ (CorrectedLAdjacentP.moved s a v).exc := (not_mem_moved_exc v s a (x + s)).2 (by simpa using he)
    exact (hc (x + s) hp hpe).2
  obtain ⟨cp, hp⟩ := hfirst
  obtain ⟨cq, hq⟩ := hlast
  obtain ⟨c, hc, hpc, hqc⟩ := const_with_endpoints prior p q s E hconn hprior_cov F hm
    ⟨cp, fun x hx he => (hp x hx he).2⟩ ⟨cq, fun x hx he hE => (hq x hx he hE).2⟩
    hfirst_contact hlast_contact
  refine ⟨c, fun x hx hE => ?_⟩
  obtain ⟨i, v, hi, hv, hve⟩ := hfull_cov x hx
  have hmem := List.mem_of_getElem? hi
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | ⟨v, hpriorv, rfl⟩ | rfl
  · exact ⟨(hp x hv hve).1, hpc x hv hve⟩
  · obtain ⟨_, hcv⟩ := hprior v hpriorv
    have hshift : x - s ∈ v.placed := (mem_moved v s a x).1 hv
    exact ⟨(hcv x hv hve).1, hc x (JointGlue.mem_pieceUnion.mpr ⟨v, hpriorv, hshift⟩)⟩
  · exact ⟨(hq x hv hve hE).1, hqc x hv hve hE⟩

private theorem local_difference (o G : PartialOdometer) (p : Piece) (t α : Site) (E : Set Site)
    (ho : ∃ b : ℤ, ∀ x ∈ p.placed, x ∉ p.exc → o.val x = JointGlue.pieceVal p x + b)
    (hG : ∃ κ : ℤ, ∀ x ∈ p.placed, x ∉ p.exc → x ∉ E →
      x - t ∈ G.dom ∧ G.val (x - t) = JointGlue.pieceVal p x + dotS α x + κ) :
    ∃ c : ℤ, ∀ x ∈ p.placed, x ∉ p.exc → x ∉ E →
      x - t ∈ G.dom ∧ G.val (x - t) - o.val x - dotS α x = c := by
  obtain ⟨b, hb⟩ := ho
  obtain ⟨κ, hκ⟩ := hG
  refine ⟨κ - b, fun x hx he hE => ?_⟩
  obtain ⟨hd, hv⟩ := hκ x hx he hE
  refine ⟨hd, ?_⟩
  have hv' := hb x hx he
  linarith

/-- Extend an odometer comparison from a connected translated middle to two
endpoint pieces, off the additional exceptions of the final endpoint. -/
theorem common_ext_with_endpoints (o G : PartialOdometer) (prior : List Piece) (p q : Piece)
    (s a t α : Site) (E : Set Site)
    (hR : RespectsPieces o (p :: (prior.map (CorrectedLAdjacentP.moved s a) ++ [q])))
    (hconn : (overlapGraph (JointGlue.goodPart prior)).Connected)
    (hprior_cov : JointGlue.PiecesCovered prior)
    (hfull_cov : JointGlue.PiecesCovered (p :: (prior.map (CorrectedLAdjacentP.moved s a) ++ [q])))
    (hprior : ∀ v ∈ prior, ∃ κ : ℤ, ∀ x ∈ (CorrectedLAdjacentP.moved s a v).placed,
      x ∉ (CorrectedLAdjacentP.moved s a v).exc → x - t ∈ G.dom ∧
        G.val (x - t) = JointGlue.pieceVal (CorrectedLAdjacentP.moved s a v) x + dotS α x + κ)
    (hfirst : ∃ κ : ℤ, ∀ x ∈ p.placed, x ∉ p.exc →
      x - t ∈ G.dom ∧ G.val (x - t) = JointGlue.pieceVal p x + dotS α x + κ)
    (hlast : ∃ κ : ℤ, ∀ x ∈ q.placed, x ∉ q.exc → x ∉ E →
      x - t ∈ G.dom ∧ G.val (x - t) = JointGlue.pieceVal q x + dotS α x + κ)
    (hfirst_contact : ∃ x ∈ p.placed, x ∉ p.exc ∧ x - s ∈ pieceUnion prior)
    (hlast_contact : ∃ x ∈ q.placed, x ∉ q.exc ∧ x ∉ E ∧ x - s ∈ pieceUnion prior) :
    ∃ c : ℤ, ∀ x ∈ o.dom, x ∉ E → x - t ∈ G.dom ∧
      G.val (x - t) = o.val x + dotS α x + c := by
  let F : Site → ℤ := fun x => G.val (x - t) - o.val x - dotS α x
  have hm : ∀ v ∈ prior, ∃ c : ℤ, ∀ x ∈ (CorrectedLAdjacentP.moved s a v).placed,
      x ∉ (CorrectedLAdjacentP.moved s a v).exc → x - t ∈ G.dom ∧ F x = c := by
    intro v hv
    have hmem : CorrectedLAdjacentP.moved s a v ∈ p :: (prior.map (CorrectedLAdjacentP.moved s a) ++ [q]) := by
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false]
      exact Or.inr (Or.inl ⟨v, hv, rfl⟩)
    have ho : ∃ b : ℤ, ∀ x ∈ (CorrectedLAdjacentP.moved s a v).placed, x ∉ (CorrectedLAdjacentP.moved s a v).exc →
        o.val x = JointGlue.pieceVal (CorrectedLAdjacentP.moved s a v) x + b := hR.2 _ hmem
    obtain ⟨κ, hκ⟩ := hprior v hv
    have hg : ∃ κ : ℤ, ∀ x ∈ (CorrectedLAdjacentP.moved s a v).placed, x ∉ (CorrectedLAdjacentP.moved s a v).exc →
        x ∉ (∅ : Set Site) → x - t ∈ G.dom ∧
          G.val (x - t) = JointGlue.pieceVal (CorrectedLAdjacentP.moved s a v) x + dotS α x + κ :=
      ⟨κ, fun x hx he _ => hκ x hx he⟩
    obtain ⟨c, hc⟩ := local_difference o G (CorrectedLAdjacentP.moved s a v) t α ∅ ho hg
    exact ⟨c, fun x hx he => hc x hx he (Set.notMem_empty _)⟩
  have hp : ∃ c : ℤ, ∀ x ∈ p.placed, x ∉ p.exc → x - t ∈ G.dom ∧ F x = c := by
    have hmem : p ∈ p :: (prior.map (CorrectedLAdjacentP.moved s a) ++ [q]) := by simp
    have ho : ∃ b : ℤ, ∀ x ∈ p.placed, x ∉ p.exc → o.val x = JointGlue.pieceVal p x + b := hR.2 _ hmem
    obtain ⟨κ, hκ⟩ := hfirst
    have hg : ∃ κ : ℤ, ∀ x ∈ p.placed, x ∉ p.exc → x ∉ (∅ : Set Site) →
        x - t ∈ G.dom ∧ G.val (x - t) = JointGlue.pieceVal p x + dotS α x + κ :=
      ⟨κ, fun x hx he _ => hκ x hx he⟩
    obtain ⟨c, hc⟩ := local_difference o G p t α ∅ ho hg
    exact ⟨c, fun x hx he => hc x hx he (Set.notMem_empty _)⟩
  have hq : ∃ c : ℤ, ∀ x ∈ q.placed, x ∉ q.exc → x ∉ E → x - t ∈ G.dom ∧ F x = c := by
    have hmem : q ∈ p :: (prior.map (CorrectedLAdjacentP.moved s a) ++ [q]) := by simp
    have ho : ∃ b : ℤ, ∀ x ∈ q.placed, x ∉ q.exc → o.val x = JointGlue.pieceVal q x + b := hR.2 _ hmem
    exact local_difference o G q t α E ho hlast
  obtain ⟨c, hc⟩ := glue_with_endpoints prior p q s a E hconn hprior_cov hfull_cov F
    (fun x => x - t ∈ G.dom) hm hp hq hfirst_contact hlast_contact
  refine ⟨c, fun x hx hE => ?_⟩
  rw [hR.1] at hx
  obtain ⟨hd, he⟩ := hc x hx hE
  refine ⟨hd, ?_⟩
  dsimp only [F] at he
  linarith

end FLatticePaper.Tiles.CorrectedRunGlue
