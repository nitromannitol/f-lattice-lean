import FLatticePaper.Tiles.LOppAltZeroAffine
import FLatticePaper.Tiles.LTransport

/-! # Register copies inside the standard opposite entry

The surviving copies of the first and third rows are read in the actual
standard decomposition, then placed in the opposite alternate entry. -/

namespace FLatticePaper.Tiles.LOppAltZeroRegister

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause JointFamily JointInduction JointGlue SurgicalWeak SurgicalDict SiteStrings
open TileStepAssembly

/-- The even-register copy in the first row at zero run length. -/
def rowOne (f : Word → JSlice) (u q : Word) : Piece :=
  stdPiece (f q).tEven (q0Off u .q1Plus) (q0Aff u .q1Plus)

/-- The full odd-register copy at the second position of the third row. -/
def rowThree (f : Word → JSlice) (u v : Word) : Piece :=
  stdPiece (f v).tOdd (q0Off u .p1DMinus + vP2 u) (q0Aff u .p1DMinus + aP2 u)

/-- Exit `1` takes its even register from `v`; exit `2` retains the previous
even register. -/
theorem even_register_exits (v : Word) :
    (regsAt (v ++ [Digit.one])).2 = some v ∧
      (regsAt (v ++ [Digit.two])).2 = (regsAt v).2 := by
  constructor
  · simpa using congrArg Prod.snd (ConnectedAltL.regs_snoc_one v)
  · rw [WeakStepPaper.regsAt_snoc]
    rfl

/-- At a zero-run exit the first and third rows are actual entries of the
standard even decomposition. At a `2` exit its index 2 is the corrected odd
L-piece; index 3 remains the full odd-register copy. -/
theorem register_entries (D : JointData) (f : Word → JSlice) (v : Word) (s : Digit)
    (hs : s ≠ Digit.three) (q : Word) (hq : (regsAt (v ++ [s])).2 = some q) :
    let u := v ++ [s]
    (tEP D f u)[4]? = some (rowOne f u q) ∧
      (tEP D f u)[3]? = some (rowThree f u v) ∧
      (tEP D f u)[2]? = some (stdPiece
        (if s = Digit.two then (f v).lOdd true false else (f v).tOdd)
        (q0Off u .p1DMinus) (q0Aff u .p1DMinus)) := by
  let u := v ++ [s]
  have hp : (regsAt u).1 = some v := ConnectedAltL.regs_pre_fst v s hs
  have hv : v.length < u.length := by simp [u]
  have hqv : q.length < u.length := regsAt_lt u q (Or.inr hq)
  have ev : below f u v = f v := JointRot.below_of_lt f u v hv
  have eq : below f u q = f q := JointRot.below_of_lt f u q hqv
  dsimp only [u] at hp ev eq ⊢
  simp [tEP, tileEvenPieces, hp, hq, regOdo, ev, eq, rowOne, rowThree]

/-- The first-row offset is at the origin in the paper's normalized frame in
either phase. -/
theorem row_one_normalized (u : Word) :
    q0Off u .q1Plus - (if W1Odd u then vP1 u else 0) = 0 := by
  cases h : W1Odd u <;> simp [q0Off, offsetQ0, h]

/-- The third-row full copies start at the stated transverse offset in the
same normalized frame. The second position is translated by `vP2`. -/
theorem row_three_normalized (u : Word) :
    q0Off u .p1DMinus - (if W1Odd u then vP1 u else 0) =
      (if W1Odd u then vQ1 u + vQ2 u - vP1 u else vQ2 u) := by
  cases h : W1Odd u <;> simp [q0Off, offsetQ0, h]

/-- The local quarter-turn coordinate of the row-one register differs from
the opposite entry's coordinate by this vector. -/
def rowOneChartOffset (u q : Word) : Site :=
  JointRot.rotR ((texV1Even (fracEven u) - ((0 : ℤ), (1 : ℤ))) -
    q0Off u .q1Plus - (texV1Even (fracEven q) - ((0 : ℤ), (1 : ℤ))))

/-- The register chart and the opposite-entry chart give the same physical
point, with the actual outer offset retained. -/
theorem row_one_chart_site (u q : Word) (x : Site) :
    mulI (x + rowOneChartOffset u q) +
        (texV1Even (fracEven q) - ((0 : ℤ), (1 : ℤ))) + q0Off u .q1Plus +
        CorrectedLQ.offQ (u ++ [Digit.three]) false =
      mulI x + LOppAltZeroHeadTrace.oppositeOrigin u := by
  ext <;> simp [rowOneChartOffset, LOppAltZeroHeadTrace.oppositeOrigin,
    mulI, JointRot.rotR] <;> ring

/-- The first-row register copy, transported into the actual opposite entry,
has its own single value constant on its placed domain. -/
theorem row_one_placed (D : JointData) (f : Word → JSlice) (v : Word) (s : Digit)
    (hs : s ≠ Digit.three) (hn : ¬ IsBase v) (q : Word)
    (hq : (regsAt (v ++ [s])).2 = some q)
    (hg : GoodBelow D f (((v ++ [s]) ++ [Digit.three]).length)) :
    let u := v ++ [s]
    let w := u ++ [Digit.three]
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := stdPiece (f q).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
    (aEP D f w)[2]? = some P ∧
      ∃ C : ℤ, ∀ z ∈ Q.placed, pieceVal P z = pieceVal Q z + C := by
  let u := v ++ [s]
  let w := u ++ [Digit.three]
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := stdPiece (f q).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
  have hu : u.length < w.length := by simp [w]
  have hnb : ¬ IsBase u := CorrectedLDisjoint.not_base_snoc v s hn
  have hnbw : ¬ IsBase w := CorrectedLDisjoint.not_base_snoc u Digit.three hnb
  have hr2 : (regsAt w).2 = some u := ConnectedAltL.regs_snoc_three u
  obtain ⟨⟨u1, hr1⟩, -⟩ := JointRot.regs_some w hnbw
  have hr : regsAt w = (some u1, some u) := Prod.ext hr1 hr2
  have hl1 : u1.length < w.length := regsAt_lt w u1 (Or.inl hr1)
  have he : (aEP D f w)[2]? = some P := by
    simpa only [w, P, Bool.false_eq_true, if_false] using
      (CorrectedLQ.aEP_entries D f u u1 hr hl1 false).2
  have hJ := (hg u hu).1
  have hR := ((hJ.2.2.1.2.1 hnb).2.1 : RespectsPieces (f u).tEven (tEP D f u))
  have hQ : rowOne f u q ∈ tEP D f u :=
    List.mem_of_getElem? (register_entries D f v s hs q hq).1
  obtain ⟨C, hC⟩ := LTransport.transport_val (f u).tEven (tEP D f u) hR
    (rowOne f u q) hQ rfl P.off P.aff
  refine ⟨he, C, fun z hz => ?_⟩
  have hz' : z - P.off ∈ (rowOne f u q).placed := by
    rw [LTransport.mem_placed_std] at hz
    rw [rowOne, LTransport.mem_placed_std]
    change z - (q0Off u .q1Plus + P.off) ∈ (f q).tEven.dom at hz
    rwa [show z - P.off - q0Off u .q1Plus = z - (q0Off u .q1Plus + P.off) by abel]
  have ht := hC z hz'
  change pieceVal Q z + C = pieceVal P z at ht
  exact ht.symm

/-- The row-one register has its own top-edge trace in the opposite entry's
physical chart. Membership in that named register edge is an explicit input;
the geometric identification of the head overlap with this edge is separate. -/
theorem row_one_top_trace (D : JointData) (hS : D.S = WeakStepPaper.paperS)
    (hA : D.altBase = SurgicalAlt.PaperAltBaseCond) (f : Word → JSlice)
    (v : Word) (s : Digit) (hs : s ≠ Digit.three) (hn : ¬ IsBase v)
    (q : Word) (hq : (regsAt (v ++ [s])).2 = some q)
    (hg : GoodBelow D f (((v ++ [s]) ++ [Digit.three]).length)) :
    let u := v ++ [s]
    let w := u ++ [Digit.three]
    let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
    let Q := stdPiece (f q).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
    (aEP D f w)[2]? = some P ∧
    ∃ C : ℤ, ∀ x : Site,
      let y := x + rowOneChartOffset u q
      let z := mulI x + LOppAltZeroHeadTrace.oppositeOrigin u
      y ∈ (f (swapW q)).tOdd.dom →
      MixedCompatEdges.edge (hWordOf (swapW q) false) (hWordOf (swapW (swapW q)) true)
        (texV1Odd (fracOdd (swapW q))) (texV2 (fracOdd (swapW q))) .hMinus y →
      z ∈ Q.placed ∧ pieceVal P z - h0 x =
        dotS ((fracOdd (swapW q)).num, -(fracOdd (swapW q)).den) y +
          h0 y - h0 x + dotS Q.aff z + C := by
  let u := v ++ [s]
  let w := u ++ [Digit.three]
  let P := stdPiece (f u).tEven (CorrectedLQ.offQ w false) (CorrectedLQ.affQ w false)
  let Q := stdPiece (f q).tEven (q0Off u .q1Plus + P.off) (q0Aff u .q1Plus + P.aff)
  let cq := texV1Even (fracEven q) - ((0 : ℤ), (1 : ℤ))
  have hu : u.length < w.length := by simp [w]
  have hqv : q.length < u.length := regsAt_lt u q (Or.inr hq)
  have hq' : q.length < w.length := hqv.trans hu
  have hqr : (swapW q).length < w.length := by rwa [JointRot.length_swapW]
  have sl (k : Word) (hk : k.length < w.length) :=
    JointRot.family_slopes D f k.length (fun l hl => (hg l (lt_of_le_of_lt hl hk)).1)
      (JointRot.baseSlopes_paper D hS hA) k le_rfl
  have hrot := JointRot.rawRot_of_tileRotation_slopes (f q).tEven (f (swapW q)).tOdd
    (texV1Even (fracEven q)) (hg q hq').2.2.2.1.2.1 (sl q hq').2.1 (sl (swapW q) hqr).1
  obtain ⟨R, hR⟩ := hrot
  obtain ⟨K, hK⟩ := LOppAltZeroPlacedTrace.odd_top_trace D hS hA f (swapW q) w.length hg hqr
  obtain ⟨he, T, hT⟩ := row_one_placed D f v s hs hn q hq hg
  refine ⟨he, K - R + T, fun x => ?_⟩
  dsimp only
  intro hy hedge
  let y := x + rowOneChartOffset u q
  let z := mulI x + LOppAltZeroHeadTrace.oppositeOrigin u
  obtain ⟨hm, hr⟩ := hR y hy
  have ht := hK y hy hedge
  have hc : mulI y + cq + q0Off u .q1Plus + P.off = z := row_one_chart_site u q x
  have hsub : z - Q.off = mulI y + cq := by
    dsimp only [Q, stdPiece]
    rw [← hc]
    abel
  have hz : z ∈ Q.placed := by
    rw [JointRot.mem_placed]
    change z - Q.off ∈ (f q).tEven.dom
    rw [hsub]
    exact hm
  refine ⟨hz, ?_⟩
  have hp := hT z hz
  change pieceVal P z = (f q).tEven.val (z - Q.off) + dotS Q.aff z + T at hp
  rw [hsub] at hp
  simp only [dotS, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at hr
  linarith only [hp, hr, ht]

end FLatticePaper.Tiles.LOppAltZeroRegister
