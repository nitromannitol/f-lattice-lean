import FLatticePaper.Tiles.LOpp2Frame
import Mathlib.Tactic.ClearExcept

/-! The register contradictions for the pieces of the short L entry of sign `+` at a `2` exit: a piece and the opposite
full copy against a face of each of the two sub-copies (generated from the integer-set cuts). -/

namespace FLatticePaper.Tiles.LOpp2TestsPlus

open FLatticePaper.Farey CorrectedRegisterDiagram CorrectedLevelTests LOpp2Frame Lean

private abbrev Yes (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) :=
  ∀ j, (shape r false prev (decide (orientation false prev ≠ 1)) true i).bounds r par sec j true
private abbrev No (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) (j : Fin 4) :=
  (shape r false prev (decide (orientation false prev ≠ 1)) true i).bounds r par sec j false

private structure Frame (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) : Prop where
  regular : Regular r false sec
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 7, (shape r false prev (decide (orientation false prev ≠ 1)) true i.val).lattice r (orientation false prev) par sec

private abbrev gap {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r prev par sec)
    (i : Fin 7) (j : Fin 4) (l t k : ℤ) :=
  Shape.gap (h.lattice i) (show 0≤r.M by have := h.regular.scale; omega) h.multiple j l t k

set_option hygiene false in
local macro "use_bounds" "[" xs:term,* "]" : tactic => do
  let facts := xs.getElems
  let ns := facts.mapIdx fun i _ => mkIdent (Name.mkSimple s!"bound{i}")
  let steps ← (ns.zip facts).mapM fun (n,f) => `(tactic| have $n := $f)
  `(tactic| (
    $[$steps:tactic]*
    clear * - $ns:ident*
    norm_num [shape,LSlotFrame.shape,corrected,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
      oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,mulI] at $ns:ident*
    all_goals first
      | omega
      | (rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
         rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
         omega)))

private theorem valid {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r prev par sec)
    (sign : prev=1 ∨ prev= -1) (i : Fin 7) (j : Fin 4) : ((shape r false prev (decide (orientation false prev ≠ 1)) true i.val).line r par sec j).valid := by
  have p := h.regular.oddSize
  have q := h.regular.evenSize
  have n := h.regular.num
  have d := h.regular.den
  have s := h.regular.run
  have m := h.regular.scale
  rcases sign with rfl|rfl <;> fin_cases i <;> fin_cases j
  all_goals norm_num [shape,LSlotFrame.shape,corrected,orientation,Shape.line,Shape.probe,Probe.line,Line.valid] at p q s m ⊢ <;> omega

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_00 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 0) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenX, h.regular.evenY, h.regular.oddDiff, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, h.regular.run, gap h 0 1 (-1) 0 1, gap h 5 0 1 (-1) 1, gap h 5 3 (-1) 0 0, gap h 5 3 0 0 0, n 6, n 7, q 1 0, q 3 0, p 0 5, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_01 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 0) (m : No r 1 false 0 6 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, n 0, m 0, q 1 0, q 2 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_02 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 0) (m : No r 1 false 0 6 2) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddY, h.regular.run, n 6, m 0, q 3 0, p 0 5, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_03 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 0) (m : No r 1 false 0 6 3) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenX, h.regular.num, h.regular.oddDiff, h.regular.oddParity, h.regular.oddSize, h.regular.oddY, h.regular.scale, h.regular.scaleParity, gap h 0 1 (-1) 0 1, gap h 5 0 1 (-1) 1, gap h 5 3 0 0 0, n 6, n 7, m 0, q 0 0, q 1 0, q 3 0, p 0 0, p 0 1, p 0 5, p 1 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_10 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 5 1) (m : No r 1 false 0 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddX, h.regular.run, n 0, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_11 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (m : No r 1 false 0 6 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddY, h.regular.scaleParity, m 0, q 1 0, q 2 0, q 3 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_12 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddX, h.regular.run, n 0, q 1 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_13 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 5 1) (m : No r 1 false 0 6 3) : False := by
  use_bounds [h.regular.scale, n 0, m 0, q 1 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_20 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 2) (m : No r 1 false 0 6 0) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddParity, h.regular.oddY, h.regular.scaleParity, n 5, m 0, q 0 0, q 1 0, q 2 0, q 3 0, p 0 0, p 2 3, p 2 4, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_22 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.evenY, h.regular.oddDiff, h.regular.oddParity, h.regular.oddY, h.regular.scaleParity, n 5, q 0 0, q 1 0, q 2 0, q 3 0, p 0 0, p 2 3, p 2 4, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_23 {r : Register} (h : Frame r 1 false 0) (n : No r 1 false 0 5 2) (m : No r 1 false 0 6 3) : False := by
  use_bounds [h.regular.num, h.regular.scale, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_30 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 3) : False := by
  use_bounds [h.regular.evenX, h.regular.num, h.regular.oddDiff, h.regular.oddY, n 5, q 3 0, p 0 5, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_32 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 3) (m : No r 1 false 0 6 2) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, h.regular.run, n 0, m 0, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_00 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 4) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_01 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (m : No r 1 false 0 6 1) : False := by
  use_bounds [h.regular.run, h.regular.scale, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_03 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (m : No r 1 false 0 6 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, m 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_10 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 1) (m : No r 1 false 0 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSize, n 0, m 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_13 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 1) (m : No r 1 false 0 6 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, m 0, q 3 0, p 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_23 {r : Register} (h : Frame r 1 false 0) (n : No r 1 false 0 5 2) (m : No r 1 false 0 6 3) : False := by
  use_bounds [h.regular.num, h.regular.scale, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_30 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 3) (m : No r 1 false 0 6 0) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, m 0, q 2 0, q 3 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_33 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 3) (m : No r 1 false 0 6 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, m 0, q 3 0, p 0 0, p 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_00 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 4) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_01 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (m : No r 1 false 0 6 1) : False := by
  use_bounds [h.regular.scale, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_10 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 1) (m : No r 1 false 0 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, n 0, m 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_23 {r : Register} (h : Frame r 1 false 0) (n : No r 1 false 0 5 2) (m : No r 1 false 0 6 3) : False := by
  use_bounds [h.regular.num, h.regular.scale, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_00 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 0) (m : No r 1 false 0 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddDiff, h.regular.oddSector.1, h.regular.oddY, h.regular.run, n 6, m 0, q 2 0, q 3 0, p 0 5, p 1 0, p 2 0, p 2 1, p 2 2, p 2 3, p 2 4, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_01 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (m : No r 1 false 0 6 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_02 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 0) (m : No r 1 false 0 6 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddDiff, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, h.regular.run, h.regular.scaleParity, n 6, m 0, q 0 1, q 1 0, q 2 0, q 3 0, p 0 5, p 1 0, p 2 0, p 2 3, p 2 4]

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_03 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (m : No r 1 false 0 6 3) : False := by
  use_bounds [h.regular.scale, m 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_10 {r : Register} (h : Frame r 1 false 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 1) (m : No r 1 false 0 6 0) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.num, h.regular.oddSector.1, h.regular.run, n 0, n 6, m 0, p 0 0, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_12 {r : Register} (h : Frame r 1 false 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 1) (m : No r 1 false 0 6 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.num, h.regular.oddSector.1, h.regular.run, n 0, m 0, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_20 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 2) (m : No r 1 false 0 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddDiff, h.regular.oddSector.1, h.regular.oddY, n 0, n 5, n 6, m 0, q 2 0, q 3 0, p 0 5, p 1 0, p 2 0, p 2 1, p 2 2, p 2 3, p 2 4, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_22 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 2) (m : No r 1 false 0 6 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 5, m 0, q 0 0, q 1 0, p 2 4, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_30 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddX, h.regular.run, n 0, q 3 0, p 2 0]

private theorem case_p00 {r : Register} (h : Frame r 1 false 0) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true i.val).contains r false 0) (h4 : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r false 0) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 5).contains r false 0 ∨ (shape r false 1 (decide (orientation false 1 ≠ 1)) true 6).contains r false 0 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p00_0_00 h q p n
    · exact cell_p00_0_01 h q p n m
    · exact cell_p00_0_02 h q p n m
    · exact cell_p00_0_03 h q p n m
    · exact cell_p00_0_10 h q n m
    · exact cell_p00_0_11 h q p m
    · exact cell_p00_0_12 h q p n
    · exact cell_p00_0_13 h q n m
    · exact cell_p00_0_20 h q p n m
    · exact cell_p00_0_11 h q p m
    · exact cell_p00_0_22 h q p n
    · exact cell_p00_0_23 h n m
    · exact cell_p00_0_30 h q p n
    · exact cell_p00_0_11 h q p m
    · exact cell_p00_0_32 h q p n m
    · exact cell_p00_0_30 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p00_1_00 h q p
    · exact cell_p00_1_01 h q m
    · exact cell_p00_1_00 h q p
    · exact cell_p00_1_03 h q m
    · exact cell_p00_1_10 h q p n m
    · exact cell_p00_1_01 h q m
    · exact cell_p00_1_00 h q p
    · exact cell_p00_1_13 h q p n m
    · exact cell_p00_1_00 h q p
    · exact cell_p00_1_01 h q m
    · exact cell_p00_1_00 h q p
    · exact cell_p00_1_23 h n m
    · exact cell_p00_1_30 h q p n m
    · exact cell_p00_1_01 h q m
    · exact cell_p00_1_00 h q p
    · exact cell_p00_1_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p00_2_00 h q p
    · exact cell_p00_2_01 h q m
    · exact cell_p00_2_00 h q p
    · exact cell_p00_2_00 h q p
    · exact cell_p00_2_10 h q p n m
    · exact cell_p00_2_01 h q m
    · exact cell_p00_2_00 h q p
    · exact cell_p00_2_00 h q p
    · exact cell_p00_2_00 h q p
    · exact cell_p00_2_01 h q m
    · exact cell_p00_2_00 h q p
    · exact cell_p00_2_23 h n m
    · exact cell_p00_2_00 h q p
    · exact cell_p00_2_01 h q m
    · exact cell_p00_2_00 h q p
    · exact cell_p00_2_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p00_3_00 h q p n m
    · exact cell_p00_3_01 h q m
    · exact cell_p00_3_02 h q p n m
    · exact cell_p00_3_03 h q m
    · exact cell_p00_3_10 h p n m
    · exact cell_p00_3_01 h q m
    · exact cell_p00_3_12 h p n m
    · exact cell_p00_3_03 h q m
    · exact cell_p00_3_20 h q p n m
    · exact cell_p00_3_01 h q m
    · exact cell_p00_3_22 h q p n m
    · exact cell_p00_3_03 h q m
    · exact cell_p00_3_30 h q p n
    · exact cell_p00_3_01 h q m
    · exact cell_p00_3_30 h q p n
    · exact cell_p00_3_03 h q m

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_00 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 0) (m : No r 1 false 1 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 5, n 6, m 0, q 0 0, q 1 0, q 2 0, q 3 0, p 0 0, p 0 3, p 0 4, p 0 5, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_01 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 0) (m : No r 1 false 1 6 1) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, m 0, q 2 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_02 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 0) (m : No r 1 false 1 6 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 5, m 0, q 1 0, q 2 0, q 3 0, p 0 3, p 0 4, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_03 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 0) (m : No r 1 false 1 6 3) : False := by
  use_bounds [h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.2, n 6, m 0, q 1 0, q 2 0, q 3 0, p 0 5]

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_10 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 5 1) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_11 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (m : No r 1 false 1 6 1) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, m 0, q 1 0, q 2 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_13 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 5 1) (m : No r 1 false 1 6 3) : False := by
  use_bounds [h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.2, h.regular.scaleParity, n 0, m 0, q 0 0, q 1 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_20 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 2) (m : No r 1 false 1 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, n 0, n 5, m 0, q 0 0, q 1 0, q 2 0, p 0 2, p 2 0, p 2 4]

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_22 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 5, q 1 0, q 2 0, q 3 0, p 0 4, p 2 0, p 2 4]

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_23 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 5 2) (m : No r 1 false 1 6 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, n 0, m 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_30 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, n 5, q 1 0, q 3 0, p 0 5]

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_32 {r : Register} (h : Frame r 1 false 1) (n : No r 1 false 1 5 3) (m : No r 1 false 1 6 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_33 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 3) (m : No r 1 false 1 6 3) : False := by
  use_bounds [h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.2, n 5, m 0, q 1 0, q 2 0, q 3 0, p 0 5]

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_00 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 4) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_03 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (m : No r 1 false 1 6 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, m 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_00 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 4) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_03 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (m : No r 1 false 1 6 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, m 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_00 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 0) (m : No r 1 false 1 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, n 5, m 0, q 0 4, q 2 0, q 3 0, p 1 0, p 2 4]

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_01 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (m : No r 1 false 1 6 1) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_02 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 0) (m : No r 1 false 1 6 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, n 5, m 0, q 0 4, q 1 0, q 2 0, q 3 0, p 1 0, p 2 4]

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_03 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (m : No r 1 false 1 6 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, m 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_10 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 1) (m : No r 1 false 1 6 0) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, n 5, m 0, q 3 0, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_12 {r : Register} (h : Frame r 1 false 1) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 1) (m : No r 1 false 1 6 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, m 0, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_20 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 2) (m : No r 1 false 1 6 0) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, n 5, n 6, m 0, q 0 4, q 2 0, q 3 0, p 1 0, p 2 4, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_22 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 2) (m : No r 1 false 1 6 2) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.run, n 5, m 0, q 0 0, p 2 4, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_30 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (n : No r 1 false 1 5 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_32 {r : Register} (h : Frame r 1 false 1) (n : No r 1 false 1 5 3) (m : No r 1 false 1 6 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, m 0]

private theorem case_p01 {r : Register} (h : Frame r 1 false 1) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true i.val).contains r false 1) (h4 : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r false 1) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 5).contains r false 1 ∨ (shape r false 1 (decide (orientation false 1 ≠ 1)) true 6).contains r false 1 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p01_0_00 h q p n m
    · exact cell_p01_0_01 h q p n m
    · exact cell_p01_0_02 h q p n m
    · exact cell_p01_0_03 h q p n m
    · exact cell_p01_0_10 h q n
    · exact cell_p01_0_11 h q p m
    · exact cell_p01_0_10 h q n
    · exact cell_p01_0_13 h q n m
    · exact cell_p01_0_20 h q p n m
    · exact cell_p01_0_11 h q p m
    · exact cell_p01_0_22 h q p n
    · exact cell_p01_0_23 h q n m
    · exact cell_p01_0_30 h q p n
    · exact cell_p01_0_11 h q p m
    · exact cell_p01_0_32 h n m
    · exact cell_p01_0_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_03 h q m
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_03 h q m
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_03 h q m
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_03 h q m
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p01_2_00 h q p
    · exact cell_p01_2_00 h q p
    · exact cell_p01_2_00 h q p
    · exact cell_p01_2_03 h q m
    · exact cell_p01_2_00 h q p
    · exact cell_p01_2_00 h q p
    · exact cell_p01_2_00 h q p
    · exact cell_p01_2_03 h q m
    · exact cell_p01_2_00 h q p
    · exact cell_p01_2_00 h q p
    · exact cell_p01_2_00 h q p
    · exact cell_p01_2_03 h q m
    · exact cell_p01_2_00 h q p
    · exact cell_p01_2_00 h q p
    · exact cell_p01_2_00 h q p
    · exact cell_p01_2_03 h q m
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p01_3_00 h q p n m
    · exact cell_p01_3_01 h q m
    · exact cell_p01_3_02 h q p n m
    · exact cell_p01_3_03 h q m
    · exact cell_p01_3_10 h q p n m
    · exact cell_p01_3_01 h q m
    · exact cell_p01_3_12 h p n m
    · exact cell_p01_3_03 h q m
    · exact cell_p01_3_20 h q p n m
    · exact cell_p01_3_01 h q m
    · exact cell_p01_3_22 h q p n m
    · exact cell_p01_3_03 h q m
    · exact cell_p01_3_30 h q n
    · exact cell_p01_3_01 h q m
    · exact cell_p01_3_32 h n m
    · exact cell_p01_3_03 h q m

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_00 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 0) (m : No r 1 false 2 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddY, n 5, n 6, m 0, q 2 0, q 3 0, p 0 0, p 0 2, p 0 3, p 0 4, p 0 5, p 1 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_01 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (m : No r 1 false 2 6 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, m 0, q 1 0, q 2 0, q 3 0, p 0 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_02 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 0) (m : No r 1 false 2 6 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSize, h.regular.oddY, n 5, m 0, q 1 0, q 2 0, q 3 0, p 0 0, p 0 1, p 0 3, p 0 4, p 1 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_03 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 0) (m : No r 1 false 2 6 3) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddY, n 6, m 0, q 2 0, q 3 0, p 0 5]

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_10 {r : Register} (h : Frame r 1 false 2) (n : No r 1 false 2 5 1) (m : No r 1 false 2 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_12 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddX, h.regular.run, n 0, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_13 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (n : No r 1 false 2 5 1) (m : No r 1 false 2 6 3) : False := by
  use_bounds [h.regular.scale, n 0, m 0, q 1 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_20 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 2) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, n 5, q 1 0, q 2 0, q 3 0, p 0 0, p 1 0, p 2 4]

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_23 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 2) (m : No r 1 false 2 6 3) : False := by
  use_bounds [h.regular.den, h.regular.scale, n 0, m 0, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_30 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 3) : False := by
  use_bounds [h.regular.den, h.regular.evenDenParity, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.2, h.regular.run, n 0, n 5, q 3 0, p 0 5]

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_32 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 3) (m : No r 1 false 2 6 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddX, h.regular.run, n 0, m 0, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_33 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 3) (m : No r 1 false 2 6 3) : False := by
  use_bounds [h.regular.den, h.regular.evenSize, n 5, m 0, q 2 0, q 3 0, p 0 5]

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_00 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 4) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_01 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (m : No r 1 false 2 6 1) : False := by
  use_bounds [h.regular.run, h.regular.scale, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_03 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (m : No r 1 false 2 6 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, m 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_10 {r : Register} (h : Frame r 1 false 2) (n : No r 1 false 2 5 1) (m : No r 1 false 2 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_13 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 1) (m : No r 1 false 2 6 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, m 0, q 3 0, p 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_23 {r : Register} (h : Frame r 1 false 2) (n : No r 1 false 2 5 2) (m : No r 1 false 2 6 3) : False := by
  use_bounds [h.regular.num, h.regular.scale, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_30 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 3) (m : No r 1 false 2 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, m 0, q 2 0, q 3 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_33 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 3) (m : No r 1 false 2 6 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, m 0, q 3 0, p 0 0, p 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_00 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 4) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_01 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (m : No r 1 false 2 6 1) : False := by
  use_bounds [h.regular.scale, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_10 {r : Register} (h : Frame r 1 false 2) (n : No r 1 false 2 5 1) (m : No r 1 false 2 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_23 {r : Register} (h : Frame r 1 false 2) (n : No r 1 false 2 5 2) (m : No r 1 false 2 6 3) : False := by
  use_bounds [h.regular.num, h.regular.scale, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_00 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (n : No r 1 false 2 5 0) : False := by
  use_bounds [h.regular.den, h.regular.evenX, h.regular.num, h.regular.oddDiff, h.regular.oddY, n 5, q 0 4, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_01 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (m : No r 1 false 2 6 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_02 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (n : No r 1 false 2 5 0) (m : No r 1 false 2 6 2) : False := by
  use_bounds [h.regular.den, h.regular.evenX, h.regular.num, h.regular.oddDiff, h.regular.oddY, n 5, m 0, q 0 4, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_03 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (m : No r 1 false 2 6 3) : False := by
  use_bounds [h.regular.scale, m 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_10 {r : Register} (h : Frame r 1 false 2) (n : No r 1 false 2 5 1) (m : No r 1 false 2 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_12 {r : Register} (h : Frame r 1 false 2) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 1) (m : No r 1 false 2 6 2) : False := by
  use_bounds [h.regular.den, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.2, h.regular.run, n 0, m 0, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_20 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 2) (m : No r 1 false 2 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, n 5, n 6, m 0, q 0 0, q 1 0, q 2 0, q 3 0, p 1 0, p 2 4, p 2 5, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_22 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 2) (m : No r 1 false 2 6 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 5, m 0, q 0 0, q 1 0, p 2 4, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_30 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddX, h.regular.run, n 0, q 3 0, p 2 0]

private theorem case_p02 {r : Register} (h : Frame r 1 false 2) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true i.val).contains r false 2) (h4 : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r false 2) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 5).contains r false 2 ∨ (shape r false 1 (decide (orientation false 1 ≠ 1)) true 6).contains r false 2 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p02_0_00 h q p n m
    · exact cell_p02_0_01 h q p m
    · exact cell_p02_0_02 h q p n m
    · exact cell_p02_0_03 h q p n m
    · exact cell_p02_0_10 h n m
    · exact cell_p02_0_01 h q p m
    · exact cell_p02_0_12 h q p n
    · exact cell_p02_0_13 h q n m
    · exact cell_p02_0_20 h q p n
    · exact cell_p02_0_01 h q p m
    · exact cell_p02_0_20 h q p n
    · exact cell_p02_0_23 h q p n m
    · exact cell_p02_0_30 h q p n
    · exact cell_p02_0_01 h q p m
    · exact cell_p02_0_32 h q p n m
    · exact cell_p02_0_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p02_1_00 h q p
    · exact cell_p02_1_01 h q m
    · exact cell_p02_1_00 h q p
    · exact cell_p02_1_03 h q m
    · exact cell_p02_1_10 h n m
    · exact cell_p02_1_01 h q m
    · exact cell_p02_1_00 h q p
    · exact cell_p02_1_13 h q p n m
    · exact cell_p02_1_00 h q p
    · exact cell_p02_1_01 h q m
    · exact cell_p02_1_00 h q p
    · exact cell_p02_1_23 h n m
    · exact cell_p02_1_30 h q p n m
    · exact cell_p02_1_01 h q m
    · exact cell_p02_1_00 h q p
    · exact cell_p02_1_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p02_2_00 h q p
    · exact cell_p02_2_01 h q m
    · exact cell_p02_2_00 h q p
    · exact cell_p02_2_00 h q p
    · exact cell_p02_2_10 h n m
    · exact cell_p02_2_01 h q m
    · exact cell_p02_2_00 h q p
    · exact cell_p02_2_00 h q p
    · exact cell_p02_2_00 h q p
    · exact cell_p02_2_01 h q m
    · exact cell_p02_2_00 h q p
    · exact cell_p02_2_23 h n m
    · exact cell_p02_2_00 h q p
    · exact cell_p02_2_01 h q m
    · exact cell_p02_2_00 h q p
    · exact cell_p02_2_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p02_3_00 h q n
    · exact cell_p02_3_01 h q m
    · exact cell_p02_3_02 h q n m
    · exact cell_p02_3_03 h q m
    · exact cell_p02_3_10 h n m
    · exact cell_p02_3_01 h q m
    · exact cell_p02_3_12 h p n m
    · exact cell_p02_3_03 h q m
    · exact cell_p02_3_20 h q p n m
    · exact cell_p02_3_01 h q m
    · exact cell_p02_3_22 h q p n m
    · exact cell_p02_3_03 h q m
    · exact cell_p02_3_30 h q p n
    · exact cell_p02_3_01 h q m
    · exact cell_p02_3_30 h q p n
    · exact cell_p02_3_03 h q m

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_00 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 0) (m : No r 1 true 0 6 0) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddSize, h.regular.oddY, h.regular.run, h.regular.scale, gap h 0 3 0 0 0, gap h 5 0 1 (-1) 1, gap h 5 3 (-1) 0 0, n 6, n 7, m 0, q 1 0, q 3 0, p 0 0, p 0 1, p 0 4, p 0 5, p 2 0, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_01 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (m : No r 1 true 0 6 1) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, m 0, q 1 0, q 2 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_02 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (m : No r 1 true 0 6 2) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, m 0, q 1 0, q 2 0, q 3 0, p 0 0, p 0 3, p 0 4, p 2 0, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_03 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 0) (m : No r 1 true 0 6 3) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenX, h.regular.evenY, h.regular.oddDiff, h.regular.oddSize, h.regular.oddY, gap h 0 3 0 0 0, gap h 5 0 1 (-1) 1, n 6, n 7, m 0, q 0 0, q 1 0, q 3 0, p 0 0, p 0 5, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_10 {r : Register} (h : Frame r 1 true 0) (n : No r 1 true 0 5 1) (m : No r 1 true 0 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.oddSector.1, h.regular.oddY, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_12 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 5 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, h.regular.run, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_13 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 5 1) (m : No r 1 true 0 6 3) : False := by
  use_bounds [h.regular.scale, n 0, m 0, q 1 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_20 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 2) (m : No r 1 true 0 6 0) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddY, h.regular.run, h.regular.scale, n 6, m 0, q 1 0, p 0 0, p 0 1, p 0 4, p 2 0, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_23 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 5 2) (m : No r 1 true 0 6 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSize, n 0, m 0, q 0 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_30 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 3) (m : No r 1 true 0 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, h.regular.run, h.regular.scale, h.regular.scaleParity, gap h 0 3 0 0 0, n 0, n 6, m 0, q 0 0, q 1 0, q 3 0, p 0 0, p 0 2, p 0 3, p 0 4, p 0 5]

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_32 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 3) (m : No r 1 true 0 6 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddX, h.regular.run, n 0, m 0, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_33 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 3) (m : No r 1 true 0 6 3) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddSize, h.regular.oddY, gap h 0 3 0 0 0, n 6, m 0, q 0 0, q 1 0, q 3 0, p 0 0, p 0 5, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_00 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 4) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_01 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (m : No r 1 true 0 6 1) : False := by
  use_bounds [h.regular.run, h.regular.scale, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_03 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (m : No r 1 true 0 6 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, m 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_10 {r : Register} (h : Frame r 1 true 0) (n : No r 1 true 0 5 1) (m : No r 1 true 0 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.oddSector.1, h.regular.oddY, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_13 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 1) (m : No r 1 true 0 6 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, m 0, q 3 0, p 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_23 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (n : No r 1 true 0 5 2) (m : No r 1 true 0 6 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, h.regular.scaleParity, n 0, m 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_30 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 3) (m : No r 1 true 0 6 0) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, m 0, q 2 0, q 3 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_00 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 4) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_01 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (m : No r 1 true 0 6 1) : False := by
  use_bounds [h.regular.scale, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_10 {r : Register} (h : Frame r 1 true 0) (n : No r 1 true 0 5 1) (m : No r 1 true 0 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.oddSector.1, h.regular.oddY, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_23 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (n : No r 1 true 0 5 2) (m : No r 1 true 0 6 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSize, n 0, m 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_00 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 0) (m : No r 1 true 0 6 0) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddSize, h.regular.oddY, h.regular.run, h.regular.scale, n 6, m 0, q 0 1, q 0 3, q 2 0, q 3 0, p 0 5, p 1 0, p 2 0, p 2 1, p 2 2, p 2 3, p 2 4, p 2 5, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_01 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 4) (m : No r 1 true 0 6 1) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddParity, h.regular.oddY, m 0, q 1 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_02 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 4) (m : No r 1 true 0 6 2) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddSize, h.regular.oddY, h.regular.scaleParity, m 0, q 0 3, q 1 0, q 2 0, q 3 0, p 0 0, p 2 0, p 2 4, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_03 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (m : No r 1 true 0 6 3) : False := by
  use_bounds [h.regular.scale, m 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_10 {r : Register} (h : Frame r 1 true 0) (n : No r 1 true 0 5 1) (m : No r 1 true 0 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.oddSector.1, h.regular.oddY, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_12 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 4) (m : No r 1 true 0 6 2) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, m 0, q 0 0, q 1 0, q 2 0, q 3 0, p 0 0, p 2 0, p 2 4, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_20 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 2) (m : No r 1 true 0 6 0) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddSize, h.regular.oddY, h.regular.run, h.regular.scale, gap h 6 2 0 0 0, n 6, n 7, m 0, q 0 1, q 0 3, q 2 0, q 3 0, p 1 0, p 2 0, p 2 1, p 2 2, p 2 3, p 2 4, p 2 5, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_22 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 4) (m : No r 1 true 0 6 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, m 0, q 0 0, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_30 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 5 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, h.regular.run, n 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_32 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 5 3) (m : No r 1 true 0 6 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddX, h.regular.run, n 0, m 0, q 3 0]

private theorem case_p10 {r : Register} (h : Frame r 1 true 0) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true i.val).contains r true 0) (h4 : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r true 0) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 5).contains r true 0 ∨ (shape r false 1 (decide (orientation false 1 ≠ 1)) true 6).contains r true 0 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p10_0_00 h q p n m
    · exact cell_p10_0_01 h q p m
    · exact cell_p10_0_02 h q p m
    · exact cell_p10_0_03 h q p n m
    · exact cell_p10_0_10 h n m
    · exact cell_p10_0_01 h q p m
    · exact cell_p10_0_12 h q n
    · exact cell_p10_0_13 h q n m
    · exact cell_p10_0_20 h q p n m
    · exact cell_p10_0_01 h q p m
    · exact cell_p10_0_02 h q p m
    · exact cell_p10_0_23 h q n m
    · exact cell_p10_0_30 h q p n m
    · exact cell_p10_0_01 h q p m
    · exact cell_p10_0_32 h q p n m
    · exact cell_p10_0_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p10_1_00 h q p
    · exact cell_p10_1_01 h q m
    · exact cell_p10_1_00 h q p
    · exact cell_p10_1_03 h q m
    · exact cell_p10_1_10 h n m
    · exact cell_p10_1_01 h q m
    · exact cell_p10_1_00 h q p
    · exact cell_p10_1_13 h q p n m
    · exact cell_p10_1_00 h q p
    · exact cell_p10_1_01 h q m
    · exact cell_p10_1_00 h q p
    · exact cell_p10_1_23 h q n m
    · exact cell_p10_1_30 h q p n m
    · exact cell_p10_1_01 h q m
    · exact cell_p10_1_00 h q p
    · exact cell_p10_1_03 h q m
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p10_2_00 h q p
    · exact cell_p10_2_01 h q m
    · exact cell_p10_2_00 h q p
    · exact cell_p10_2_00 h q p
    · exact cell_p10_2_10 h n m
    · exact cell_p10_2_01 h q m
    · exact cell_p10_2_00 h q p
    · exact cell_p10_2_00 h q p
    · exact cell_p10_2_00 h q p
    · exact cell_p10_2_01 h q m
    · exact cell_p10_2_00 h q p
    · exact cell_p10_2_23 h q n m
    · exact cell_p10_2_00 h q p
    · exact cell_p10_2_01 h q m
    · exact cell_p10_2_00 h q p
    · exact cell_p10_2_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p10_3_00 h q p n m
    · exact cell_p10_3_01 h q p m
    · exact cell_p10_3_02 h q p m
    · exact cell_p10_3_03 h q m
    · exact cell_p10_3_10 h n m
    · exact cell_p10_3_01 h q p m
    · exact cell_p10_3_12 h q p m
    · exact cell_p10_3_03 h q m
    · exact cell_p10_3_20 h q p n m
    · exact cell_p10_3_01 h q p m
    · exact cell_p10_3_22 h q p m
    · exact cell_p10_3_03 h q m
    · exact cell_p10_3_30 h q n
    · exact cell_p10_3_01 h q p m
    · exact cell_p10_3_32 h q n m
    · exact cell_p10_3_03 h q m

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_00 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 0) (m : No r 1 true 1 6 0) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.run, h.regular.scaleParity, gap h 0 3 0 0 0, gap h 5 0 1 (-1) 1, gap h 5 3 (-1) 0 0, n 6, n 7, m 0, q 0 0, q 1 0, q 2 0, q 3 0, p 0 3, p 0 4, p 0 5, p 2 0, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_01 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 0) (m : No r 1 true 1 6 1) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, m 0, q 2 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_02 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (m : No r 1 true 1 6 2) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, m 0, q 2 0, q 3 0, p 0 4, p 2 0, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_03 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 0) (m : No r 1 true 1 6 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSize, gap h 0 3 0 0 0, gap h 5 0 1 (-1) 1, n 6, n 7, m 0, q 0 0, q 1 0, q 2 0, q 3 0, p 0 5, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_10 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 5 1) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_11 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (m : No r 1 true 1 6 1) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, m 0, q 1 0, q 2 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_13 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 5 1) (m : No r 1 true 1 6 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.oddSector.1, h.regular.scaleParity, n 0, m 0, q 0 0, q 1 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_20 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 2) (m : No r 1 true 1 6 0) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, h.regular.scaleParity, n 6, m 0, q 0 0, q 1 0, q 2 0, p 0 3, p 0 4, p 2 0, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_23 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 5 2) (m : No r 1 true 1 6 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, n 0, m 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_30 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 3) (m : No r 1 true 1 6 0) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.run, h.regular.scaleParity, gap h 0 3 0 0 0, n 0, n 6, m 0, q 1 0, q 3 0, p 0 5]

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_32 {r : Register} (h : Frame r 1 true 1) (n : No r 1 true 1 5 3) (m : No r 1 true 1 6 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_33 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 3) (m : No r 1 true 1 6 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, h.regular.scaleParity, gap h 0 3 0 0 0, n 6, m 0, q 0 0, q 1 0, q 2 0, q 3 0, p 0 5]

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_00 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 4) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.scaleParity, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_03 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (m : No r 1 true 1 6 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, m 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_00 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 4) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_03 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (m : No r 1 true 1 6 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, m 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_00 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.run, h.regular.scaleParity, n 6, q 0 3, q 2 0, q 3 0, p 0 5, p 1 0, p 2 4, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_01 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (m : No r 1 true 1 6 1) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_02 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 4) (m : No r 1 true 1 6 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.scaleParity, m 0, q 0 3, q 2 0, q 3 0, p 1 0, p 2 4, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_03 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (m : No r 1 true 1 6 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, m 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_10 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 1) (m : No r 1 true 1 6 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 6, m 0, q 0 0, q 3 0, p 0 0, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_12 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 4) (m : No r 1 true 1 6 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, m 0, q 0 0, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_20 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 2) (m : No r 1 true 1 6 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.run, h.regular.scaleParity, gap h 6 2 0 0 0, n 6, n 7, m 0, q 0 0, q 0 3, q 1 0, q 2 0, q 3 0, p 1 0, p 2 1, p 2 4, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_30 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (n : No r 1 true 1 5 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_32 {r : Register} (h : Frame r 1 true 1) (n : No r 1 true 1 5 3) (m : No r 1 true 1 6 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, m 0]

private theorem case_p11 {r : Register} (h : Frame r 1 true 1) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true i.val).contains r true 1) (h4 : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r true 1) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 5).contains r true 1 ∨ (shape r false 1 (decide (orientation false 1 ≠ 1)) true 6).contains r true 1 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p11_0_00 h q p n m
    · exact cell_p11_0_01 h q p n m
    · exact cell_p11_0_02 h q p m
    · exact cell_p11_0_03 h q p n m
    · exact cell_p11_0_10 h q n
    · exact cell_p11_0_11 h q p m
    · exact cell_p11_0_10 h q n
    · exact cell_p11_0_13 h q n m
    · exact cell_p11_0_20 h q p n m
    · exact cell_p11_0_11 h q p m
    · exact cell_p11_0_02 h q p m
    · exact cell_p11_0_23 h q n m
    · exact cell_p11_0_30 h q p n m
    · exact cell_p11_0_11 h q p m
    · exact cell_p11_0_32 h n m
    · exact cell_p11_0_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_03 h q m
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_03 h q m
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_03 h q m
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_03 h q m
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p11_2_00 h q p
    · exact cell_p11_2_00 h q p
    · exact cell_p11_2_00 h q p
    · exact cell_p11_2_03 h q m
    · exact cell_p11_2_00 h q p
    · exact cell_p11_2_00 h q p
    · exact cell_p11_2_00 h q p
    · exact cell_p11_2_03 h q m
    · exact cell_p11_2_00 h q p
    · exact cell_p11_2_00 h q p
    · exact cell_p11_2_00 h q p
    · exact cell_p11_2_03 h q m
    · exact cell_p11_2_00 h q p
    · exact cell_p11_2_00 h q p
    · exact cell_p11_2_00 h q p
    · exact cell_p11_2_03 h q m
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p11_3_00 h q p n
    · exact cell_p11_3_01 h q m
    · exact cell_p11_3_02 h q p m
    · exact cell_p11_3_03 h q m
    · exact cell_p11_3_10 h q p n m
    · exact cell_p11_3_01 h q m
    · exact cell_p11_3_12 h q p m
    · exact cell_p11_3_03 h q m
    · exact cell_p11_3_20 h q p n m
    · exact cell_p11_3_01 h q m
    · exact cell_p11_3_12 h q p m
    · exact cell_p11_3_03 h q m
    · exact cell_p11_3_30 h q n
    · exact cell_p11_3_01 h q m
    · exact cell_p11_3_32 h n m
    · exact cell_p11_3_03 h q m

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_00 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 0) (m : No r 1 true 2 6 0) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.evenY, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, h.regular.oddY, h.regular.run, h.regular.scale, h.regular.scaleParity, gap h 5 0 1 (-1) 1, gap h 5 3 (-1) 0 0, gap h 5 3 0 0 0, n 6, n 7, m 0, q 0 0, q 1 0, q 2 0, q 3 0, p 0 2, p 0 3, p 0 4, p 0 5, p 2 0, p 2 4]

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_01 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 0) (m : No r 1 true 2 6 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, n 0, m 0, q 2 0, q 3 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_02 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 0) (m : No r 1 true 2 6 2) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.run, n 0, n 6, m 0, q 0 0, q 1 0, q 2 0, q 3 0, p 0 0, p 0 3, p 0 5, p 2 0, p 2 4]

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_03 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 0) (m : No r 1 true 2 6 3) : False := by
  use_bounds [h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.2, h.regular.oddSize, h.regular.scaleParity, gap h 5 0 1 (-1) 1, gap h 5 3 0 0 0, n 6, n 7, m 0, q 0 0, q 1 0, q 2 0, q 3 0, p 0 5]

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_10 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 5 1) (m : No r 1 true 2 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddX, h.regular.run, n 0, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_11 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 1) (m : No r 1 true 2 6 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, n 0, m 0, q 1 0, q 2 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_12 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddX, h.regular.run, n 0, q 1 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_13 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 5 1) (m : No r 1 true 2 6 3) : False := by
  use_bounds [h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.2, h.regular.scaleParity, n 0, m 0, q 0 0, q 1 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_20 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 2) (m : No r 1 true 2 6 0) : False := by
  use_bounds [h.regular.evenSector.2, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.2, h.regular.oddY, h.regular.scale, h.regular.scaleParity, n 0, n 5, m 0, q 0 0, q 1 0, q 2 0, q 3 0, p 0 2, p 0 3, p 0 4, p 2 0, p 2 4]

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_21 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (m : No r 1 true 2 6 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, m 0, q 1 0, q 2 0, q 3 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_22 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.evenY, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddY, n 5, q 0 0, q 1 0, q 2 0, q 3 0, p 0 0, p 0 4, p 2 0, p 2 4]

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_23 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 5 2) (m : No r 1 true 2 6 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, n 0, m 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_30 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 3) (m : No r 1 true 2 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.scale, h.regular.scaleParity, n 0, n 5, m 0, q 0 0, q 1 0, q 3 0, p 0 2, p 0 3, p 0 4, p 0 5, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_32 {r : Register} (h : Frame r 1 true 2) (n : No r 1 true 2 5 3) (m : No r 1 true 2 6 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.2, h.regular.oddX, h.regular.run, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_33 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 3) (m : No r 1 true 2 6 3) : False := by
  use_bounds [h.regular.evenSector.2, h.regular.oddSector.2, n 5, m 0, q 0 0, q 1 0, q 3 0, p 0 5]

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_00 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 4) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, q 2 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_01 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (m : No r 1 true 2 6 1) : False := by
  use_bounds [h.regular.run, h.regular.scale, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_03 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (m : No r 1 true 2 6 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, m 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_10 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, q 3 0, p 1 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_13 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 1) (m : No r 1 true 2 6 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, m 0, q 3 0, p 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_33 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 3) (m : No r 1 true 2 6 3) : False := by
  use_bounds [h.regular.num, h.regular.oddX, h.regular.evenX, h.regular.oddSize, q 1 0, p 0 0, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_00 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 4) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_01 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (m : No r 1 true 2 6 1) : False := by
  use_bounds [h.regular.scale, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_00 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 0) (m : No r 1 true 2 6 0) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSize, h.regular.run, n 6, m 0, q 0 1, q 0 3, q 2 0, q 3 0, p 0 5, p 2 0, p 2 1, p 2 2, p 2 3, p 2 4]

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_01 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 4) (m : No r 1 true 2 6 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, m 0, q 1 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_02 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 0) (m : No r 1 true 2 6 2) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSize, h.regular.run, h.regular.scaleParity, n 6, m 0, q 0 3, q 1 0, q 2 0, q 3 0, p 0 5, p 2 0, p 2 1, p 2 2, p 2 3, p 2 4]

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_03 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (m : No r 1 true 2 6 3) : False := by
  use_bounds [h.regular.scale, m 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_10 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 1) (m : No r 1 true 2 6 0) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.run, n 0, n 6, m 0, q 2 0, q 3 0, p 0 0, p 2 0, p 2 1, p 2 4, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_12 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 1) (m : No r 1 true 2 6 2) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSize, h.regular.run, n 0, m 0, q 0 0, q 1 5, q 2 0, q 3 0, p 0 0, p 2 0, p 2 1, p 2 2, p 2 3, p 2 4, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_20 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 2) (m : No r 1 true 2 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSize, h.regular.oddY, n 5, n 6, m 0, q 0 1, q 0 3, q 2 0, q 3 0, p 2 0, p 2 1, p 2 2, p 2 3, p 2 4, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_22 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 2) (m : No r 1 true 2 6 2) : False := by
  use_bounds [h.regular.den, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.2, h.regular.oddSize, h.regular.run, n 5, m 0, q 0 0, p 2 4, p 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_30 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddX, h.regular.run, n 0, q 3 0, p 2 0]

private theorem case_p12 {r : Register} (h : Frame r 1 true 2) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true i.val).contains r true 2) (h4 : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r true 2) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 5).contains r true 2 ∨ (shape r false 1 (decide (orientation false 1 ≠ 1)) true 6).contains r true 2 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p12_0_00 h q p n m
    · exact cell_p12_0_01 h q p n m
    · exact cell_p12_0_02 h q p n m
    · exact cell_p12_0_03 h q p n m
    · exact cell_p12_0_10 h q n m
    · exact cell_p12_0_11 h q p n m
    · exact cell_p12_0_12 h q p n
    · exact cell_p12_0_13 h q n m
    · exact cell_p12_0_20 h q p n m
    · exact cell_p12_0_21 h q p m
    · exact cell_p12_0_22 h q p n
    · exact cell_p12_0_23 h q n m
    · exact cell_p12_0_30 h q p n m
    · exact cell_p12_0_21 h q p m
    · exact cell_p12_0_32 h n m
    · exact cell_p12_0_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p12_1_00 h q p
    · exact cell_p12_1_01 h q m
    · exact cell_p12_1_00 h q p
    · exact cell_p12_1_03 h q m
    · exact cell_p12_1_10 h q p n
    · exact cell_p12_1_01 h q m
    · exact cell_p12_1_10 h q p n
    · exact cell_p12_1_13 h q p n m
    · exact cell_p12_1_00 h q p
    · exact cell_p12_1_01 h q m
    · exact cell_p12_1_00 h q p
    · exact cell_p12_1_03 h q m
    · exact cell_p12_1_00 h q p
    · exact cell_p12_1_01 h q m
    · exact cell_p12_1_00 h q p
    · exact cell_p12_1_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p12_2_00 h q p
    · exact cell_p12_2_01 h q m
    · exact cell_p12_2_00 h q p
    · exact cell_p12_2_00 h q p
    · exact cell_p12_2_00 h q p
    · exact cell_p12_2_01 h q m
    · exact cell_p12_2_00 h q p
    · exact cell_p12_2_00 h q p
    · exact cell_p12_2_00 h q p
    · exact cell_p12_2_01 h q m
    · exact cell_p12_2_00 h q p
    · exact cell_p12_2_00 h q p
    · exact cell_p12_2_00 h q p
    · exact cell_p12_2_01 h q m
    · exact cell_p12_2_00 h q p
    · exact cell_p12_2_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p12_3_00 h q p n m
    · exact cell_p12_3_01 h q p m
    · exact cell_p12_3_02 h q p n m
    · exact cell_p12_3_03 h q m
    · exact cell_p12_3_10 h q p n m
    · exact cell_p12_3_01 h q p m
    · exact cell_p12_3_12 h q p n m
    · exact cell_p12_3_03 h q m
    · exact cell_p12_3_20 h q p n m
    · exact cell_p12_3_01 h q p m
    · exact cell_p12_3_22 h q p n m
    · exact cell_p12_3_03 h q m
    · exact cell_p12_3_30 h q p n
    · exact cell_p12_3_01 h q p m
    · exact cell_p12_3_30 h q p n
    · exact cell_p12_3_03 h q m

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_00 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 0) (m : No r (-1) false 0 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.evenY, h.regular.oddDiff, h.regular.oddY, h.regular.scaleParity, n 0, n 4, n 5, m 0, q 0 0, q 1 0, q 2 0, q 3 0, p 0 0, p 0 2, p 0 3, p 0 4, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_01 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 0) (m : No r (-1) false 0 6 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, n 0, m 0, q 1 0, q 2 0, q 3 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_02 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 0) (m : No r (-1) false 0 6 2) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddY, n 5, m 0, q 2 0, q 3 0, p 0 4]

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_03 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (m : No r (-1) false 0 6 3) : False := by
  use_bounds [h.regular.oddY, h.regular.evenY, p 0 0, p 3 5, m 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_10 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 5 1) (m : No r (-1) false 0 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddX, h.regular.run, n 0, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_11 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (m : No r (-1) false 0 6 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddY, h.regular.scaleParity, m 0, q 1 0, q 2 0, q 3 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_12 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 5 1) (m : No r (-1) false 0 6 2) : False := by
  use_bounds [h.regular.scale, n 0, m 0, q 1 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_13 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddX, h.regular.run, n 0, q 1 0, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_20 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 2) (m : No r (-1) false 0 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddDiff, h.regular.oddSize, h.regular.oddY, h.regular.run, h.regular.scaleParity, gap h 0 2 0 0 0, n 0, n 6, m 0, q 0 0, q 1 0, q 2 0, q 3 0, p 0 0, p 0 2, p 0 3, p 0 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_22 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 2) (m : No r (-1) false 0 6 2) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddSize, h.regular.oddY, gap h 0 2 0 0 0, n 6, m 0, q 1 0, q 2 0, q 3 0, p 0 0, p 0 4, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_23 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 2) (m : No r (-1) false 0 6 3) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, h.regular.run, n 0, m 0, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_30 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 3) (m : No r (-1) false 0 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.num, h.regular.oddDiff, h.regular.oddSector.1, h.regular.oddY, h.regular.run, h.regular.scaleParity, n 6, m 0, q 0 0, q 1 0, q 3 0, p 0 1, p 0 2, p 0 3, p 2 0, p 3 0, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_32 {r : Register} (h : Frame r (-1) false 0) (n : No r (-1) false 0 5 3) (m : No r (-1) false 0 6 2) : False := by
  use_bounds [h.regular.num, h.regular.scale, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_00 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 4) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_01 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (m : No r (-1) false 0 6 1) : False := by
  use_bounds [h.regular.run, h.regular.scale, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_02 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (m : No r (-1) false 0 6 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, m 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_10 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 1) (m : No r (-1) false 0 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, n 0, m 0, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_12 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 1) (m : No r (-1) false 0 6 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, m 0, q 2 0, p 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_20 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 2) (m : No r (-1) false 0 6 0) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, m 0, q 2 0, q 3 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_22 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 2) (m : No r (-1) false 0 6 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, m 0, q 2 0, p 0 0, p 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_32 {r : Register} (h : Frame r (-1) false 0) (n : No r (-1) false 0 5 3) (m : No r (-1) false 0 6 2) : False := by
  use_bounds [h.regular.num, h.regular.scale, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_00 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 4) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_01 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (m : No r (-1) false 0 6 1) : False := by
  use_bounds [h.regular.scale, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_10 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 1) (m : No r (-1) false 0 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, n 0, m 0, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_32 {r : Register} (h : Frame r (-1) false 0) (n : No r (-1) false 0 5 3) (m : No r (-1) false 0 6 2) : False := by
  use_bounds [h.regular.num, h.regular.scale, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_00 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 0) (m : No r (-1) false 0 6 0) : False := by
  use_bounds [h.regular.den, h.regular.evenSector.1, h.regular.num, h.regular.oddSector.1, h.regular.scale, n 4, m 0, q 0 5, q 2 0, p 2 0, p 3 0, p 3 1, p 3 2, p 3 3, p 3 4, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_01 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (m : No r (-1) false 0 6 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_02 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (m : No r (-1) false 0 6 2) : False := by
  use_bounds [h.regular.scale, m 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_03 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 4) (m : No r (-1) false 0 6 3) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddDiff, h.regular.oddY, m 0, q 0 5, q 1 0, q 2 0, q 3 0, p 0 0, p 1 0, p 2 0, p 3 3, p 3 4, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_10 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 1) (m : No r (-1) false 0 6 0) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenX, h.regular.oddDiff, h.regular.oddSector.1, h.regular.oddY, n 0, n 6, m 0, q 2 0, p 0 0, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_13 {r : Register} (h : Frame r (-1) false 0) (p : Yes r (-1) false 0 4) (m : No r (-1) false 0 6 3) : False := by
  use_bounds [h.regular.evenY, h.regular.oddY, m 0, p 0 0, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_20 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddX, h.regular.run, n 0, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_30 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 3) (m : No r (-1) false 0 6 0) : False := by
  use_bounds [h.regular.den, h.regular.evenSector.1, h.regular.evenSize, h.regular.num, h.regular.oddSector.1, h.regular.run, h.regular.scale, gap h 6 3 0 0 0, n 6, n 7, m 0, q 0 5, q 1 0, q 2 0, p 0 0, p 2 0, p 3 0, p 3 1, p 3 2, p 3 3, p 3 4, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_33 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 4) (m : No r (-1) false 0 6 3) : False := by
  use_bounds [h.regular.den, h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, m 0, q 0 0, q 0 5, q 1 0, q 2 0, p 3 4, p 3 5]

private theorem case_m00 {r : Register} (h : Frame r (-1) false 0) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true i.val).contains r false 0) (h4 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r false 0) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 5).contains r false 0 ∨ (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 6).contains r false 0 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m00_0_00 h q p n m
    · exact cell_m00_0_01 h q p n m
    · exact cell_m00_0_02 h q p n m
    · exact cell_m00_0_03 h q p m
    · exact cell_m00_0_10 h q n m
    · exact cell_m00_0_11 h q p m
    · exact cell_m00_0_12 h q n m
    · exact cell_m00_0_13 h q p n
    · exact cell_m00_0_20 h q p n m
    · exact cell_m00_0_11 h q p m
    · exact cell_m00_0_22 h q p n m
    · exact cell_m00_0_23 h q p n m
    · exact cell_m00_0_30 h q p n m
    · exact cell_m00_0_11 h q p m
    · exact cell_m00_0_32 h n m
    · exact cell_m00_0_03 h q p m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m00_1_00 h q p
    · exact cell_m00_1_01 h q m
    · exact cell_m00_1_02 h q m
    · exact cell_m00_1_00 h q p
    · exact cell_m00_1_10 h q p n m
    · exact cell_m00_1_01 h q m
    · exact cell_m00_1_12 h q p n m
    · exact cell_m00_1_00 h q p
    · exact cell_m00_1_20 h q p n m
    · exact cell_m00_1_01 h q m
    · exact cell_m00_1_22 h q p n m
    · exact cell_m00_1_00 h q p
    · exact cell_m00_1_00 h q p
    · exact cell_m00_1_01 h q m
    · exact cell_m00_1_32 h n m
    · exact cell_m00_1_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m00_2_00 h q p
    · exact cell_m00_2_01 h q m
    · exact cell_m00_2_00 h q p
    · exact cell_m00_2_00 h q p
    · exact cell_m00_2_10 h q p n m
    · exact cell_m00_2_01 h q m
    · exact cell_m00_2_00 h q p
    · exact cell_m00_2_00 h q p
    · exact cell_m00_2_00 h q p
    · exact cell_m00_2_01 h q m
    · exact cell_m00_2_00 h q p
    · exact cell_m00_2_00 h q p
    · exact cell_m00_2_00 h q p
    · exact cell_m00_2_01 h q m
    · exact cell_m00_2_32 h n m
    · exact cell_m00_2_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m00_3_00 h q p n m
    · exact cell_m00_3_01 h q m
    · exact cell_m00_3_02 h q m
    · exact cell_m00_3_03 h q p m
    · exact cell_m00_3_10 h q p n m
    · exact cell_m00_3_01 h q m
    · exact cell_m00_3_02 h q m
    · exact cell_m00_3_13 h p m
    · exact cell_m00_3_20 h q p n
    · exact cell_m00_3_01 h q m
    · exact cell_m00_3_02 h q m
    · exact cell_m00_3_20 h q p n
    · exact cell_m00_3_30 h q p n m
    · exact cell_m00_3_01 h q m
    · exact cell_m00_3_02 h q m
    · exact cell_m00_3_33 h q p m

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_00 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 0) (m : No r (-1) false 1 6 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.run, gap h 0 2 0 0 0, gap h 4 0 0 0 0, n 5, n 6, m 0, q 1 0, q 2 0, p 0 0, p 0 4, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_01 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 0) (m : No r (-1) false 1 6 1) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, m 0, q 2 0, q 3 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_02 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 0) (m : No r (-1) false 1 6 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.2, h.regular.oddSize, gap h 0 2 0 0 0, gap h 4 0 0 0 0, n 5, n 6, m 0, q 0 0, q 1 0, q 2 0, p 0 3, p 0 4, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_03 {r : Register} (h : Frame r (-1) false 1) (p : Yes r (-1) false 1 4) (m : No r (-1) false 1 6 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, m 0, p 0 4, p 3 0, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_10 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 5 1) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_11 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (m : No r (-1) false 1 6 1) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, m 0, q 1 0, q 2 0, q 3 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_12 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 5 1) (m : No r (-1) false 1 6 2) : False := by
  use_bounds [h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.2, h.regular.scaleParity, n 0, m 0, q 0 0, q 1 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_20 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 2) (m : No r (-1) false 1 6 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.run, h.regular.scaleParity, gap h 0 1 0 0 0, gap h 0 2 0 0 0, n 0, n 6, m 0, q 0 0, q 1 0, q 2 0, p 0 3, p 0 4]

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_22 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 2) (m : No r (-1) false 1 6 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.2, h.regular.oddSize, h.regular.scaleParity, gap h 0 1 0 0 0, gap h 0 2 0 0 0, n 6, m 0, q 0 0, q 1 0, q 2 0, q 3 0, p 0 3, p 0 4, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_23 {r : Register} (h : Frame r (-1) false 1) (n : No r (-1) false 1 5 2) (m : No r (-1) false 1 6 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_30 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 3) (m : No r (-1) false 1 6 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, h.regular.scaleParity, n 6, m 0, q 0 0, q 1 0, p 0 0, p 0 1, p 0 4, p 3 0, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_32 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 5 3) (m : No r (-1) false 1 6 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, n 0, m 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_00 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 4) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_02 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (m : No r (-1) false 1 6 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, m 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_00 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 4) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_02 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (m : No r (-1) false 1 6 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, m 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_00 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 5, q 2 0, p 0 4, p 3 0, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_01 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (m : No r (-1) false 1 6 1) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_02 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (m : No r (-1) false 1 6 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, m 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_03 {r : Register} (h : Frame r (-1) false 1) (p : Yes r (-1) false 1 4) (m : No r (-1) false 1 6 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, m 0, p 0 4, p 3 0, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_10 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 1) (m : No r (-1) false 1 6 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, n 7, m 0, q 0 0, q 1 0, q 2 0, q 3 0, p 0 0, p 3 4, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_13 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 1) (m : No r (-1) false 1 6 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, m 0, q 1 0, q 2 0, q 3 0, p 0 0, p 3 4, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_20 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (n : No r (-1) false 1 5 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_23 {r : Register} (h : Frame r (-1) false 1) (n : No r (-1) false 1 5 2) (m : No r (-1) false 1 6 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_30 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 3) (m : No r (-1) false 1 6 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, gap h 6 3 0 0 0, n 6, n 7, m 0, q 2 0, q 3 0, p 0 4, p 3 0, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_33 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 4) (m : No r (-1) false 1 6 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, m 0, q 1 4, q 2 0, q 3 0, p 0 4, p 3 0, p 3 3, p 3 4, p 3 5]

private theorem case_m01 {r : Register} (h : Frame r (-1) false 1) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true i.val).contains r false 1) (h4 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r false 1) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 5).contains r false 1 ∨ (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 6).contains r false 1 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m01_0_00 h q p n m
    · exact cell_m01_0_01 h q p n m
    · exact cell_m01_0_02 h q p n m
    · exact cell_m01_0_03 h p m
    · exact cell_m01_0_10 h q n
    · exact cell_m01_0_11 h q p m
    · exact cell_m01_0_12 h q n m
    · exact cell_m01_0_10 h q n
    · exact cell_m01_0_20 h q p n m
    · exact cell_m01_0_11 h q p m
    · exact cell_m01_0_22 h q p n m
    · exact cell_m01_0_23 h n m
    · exact cell_m01_0_30 h q p n m
    · exact cell_m01_0_11 h q p m
    · exact cell_m01_0_32 h q n m
    · exact cell_m01_0_03 h p m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_02 h q m
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_02 h q m
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_02 h q m
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_02 h q m
    · exact cell_m01_1_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m01_2_00 h q p
    · exact cell_m01_2_00 h q p
    · exact cell_m01_2_02 h q m
    · exact cell_m01_2_00 h q p
    · exact cell_m01_2_00 h q p
    · exact cell_m01_2_00 h q p
    · exact cell_m01_2_02 h q m
    · exact cell_m01_2_00 h q p
    · exact cell_m01_2_00 h q p
    · exact cell_m01_2_00 h q p
    · exact cell_m01_2_02 h q m
    · exact cell_m01_2_00 h q p
    · exact cell_m01_2_00 h q p
    · exact cell_m01_2_00 h q p
    · exact cell_m01_2_02 h q m
    · exact cell_m01_2_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m01_3_00 h q p n
    · exact cell_m01_3_01 h q m
    · exact cell_m01_3_02 h q m
    · exact cell_m01_3_03 h p m
    · exact cell_m01_3_10 h q p n m
    · exact cell_m01_3_01 h q m
    · exact cell_m01_3_02 h q m
    · exact cell_m01_3_13 h q p n m
    · exact cell_m01_3_20 h q n
    · exact cell_m01_3_01 h q m
    · exact cell_m01_3_02 h q m
    · exact cell_m01_3_23 h n m
    · exact cell_m01_3_30 h q p n m
    · exact cell_m01_3_01 h q m
    · exact cell_m01_3_02 h q m
    · exact cell_m01_3_33 h q p m

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_00 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 0) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, h.regular.run, gap h 0 2 0 0 0, gap h 4 0 0 0 0, n 5, n 6, q 1 0, q 2 0, p 0 0, p 0 4, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_01 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (m : No r (-1) false 2 6 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, m 0, q 1 0, q 2 0, q 3 0, p 0 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_02 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 0) (m : No r (-1) false 2 6 2) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSize, gap h 0 2 0 0 0, gap h 4 0 0 0 0, n 5, n 6, m 0, q 0 0, q 1 0, q 2 0, p 0 0, p 0 4, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_03 {r : Register} (h : Frame r (-1) false 2) (p : Yes r (-1) false 2 4) (m : No r (-1) false 2 6 3) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, m 0, p 0 4, p 3 0, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_10 {r : Register} (h : Frame r (-1) false 2) (n : No r (-1) false 2 5 1) (m : No r (-1) false 2 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_12 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (n : No r (-1) false 2 5 1) (m : No r (-1) false 2 6 2) : False := by
  use_bounds [h.regular.scale, n 0, m 0, q 1 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_13 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddX, h.regular.run, n 0, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_20 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 2) (m : No r (-1) false 2 6 0) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSize, h.regular.run, h.regular.scale, gap h 0 2 0 0 0, n 0, n 6, m 0, q 0 0, q 1 0, q 2 0, p 0 1, p 0 2, p 0 3, p 0 4, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_22 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 2) (m : No r (-1) false 2 6 2) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSize, gap h 0 2 0 0 0, n 6, m 0, q 0 0, q 1 0, q 2 0, q 3 0, p 0 4, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_23 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 2) (m : No r (-1) false 2 6 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddX, h.regular.run, n 0, m 0, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_30 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 3) (m : No r (-1) false 2 6 0) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.run, h.regular.scale, n 6, m 0, q 1 0, p 0 0, p 0 1, p 0 4, p 2 0, p 3 0, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_32 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 3) (m : No r (-1) false 2 6 2) : False := by
  use_bounds [h.regular.den, h.regular.scale, n 0, m 0, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_00 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 4) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_01 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (m : No r (-1) false 2 6 1) : False := by
  use_bounds [h.regular.run, h.regular.scale, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_02 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (m : No r (-1) false 2 6 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, m 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_10 {r : Register} (h : Frame r (-1) false 2) (n : No r (-1) false 2 5 1) (m : No r (-1) false 2 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_12 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 1) (m : No r (-1) false 2 6 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, m 0, q 2 0, p 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_20 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 2) (m : No r (-1) false 2 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, m 0, q 2 0, q 3 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_22 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 2) (m : No r (-1) false 2 6 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, m 0, q 2 0, p 0 0, p 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_32 {r : Register} (h : Frame r (-1) false 2) (n : No r (-1) false 2 5 3) (m : No r (-1) false 2 6 2) : False := by
  use_bounds [h.regular.num, h.regular.scale, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_00 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 4) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_01 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (m : No r (-1) false 2 6 1) : False := by
  use_bounds [h.regular.scale, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_10 {r : Register} (h : Frame r (-1) false 2) (n : No r (-1) false 2 5 1) (m : No r (-1) false 2 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_32 {r : Register} (h : Frame r (-1) false 2) (n : No r (-1) false 2 5 3) (m : No r (-1) false 2 6 2) : False := by
  use_bounds [h.regular.num, h.regular.scale, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_00 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 0) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.run, n 5, q 2 0, p 0 4, p 3 0, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_01 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (m : No r (-1) false 2 6 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_02 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (m : No r (-1) false 2 6 2) : False := by
  use_bounds [h.regular.scale, m 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_03 {r : Register} (h : Frame r (-1) false 2) (p : Yes r (-1) false 2 4) (m : No r (-1) false 2 6 3) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, m 0, p 0 4, p 3 0, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_10 {r : Register} (h : Frame r (-1) false 2) (n : No r (-1) false 2 5 1) (m : No r (-1) false 2 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_13 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 1) (m : No r (-1) false 2 6 3) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.run, n 0, m 0, q 1 0, q 2 0, q 3 0, p 0 0, p 1 0, p 3 4, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_20 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddX, h.regular.run, n 0, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_30 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 3) (m : No r (-1) false 2 6 0) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.run, gap h 6 3 0 0 0, n 6, n 7, m 0, q 1 0, q 2 0, p 0 4, p 3 0, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_33 {r : Register} (h : Frame r (-1) false 2) (p : Yes r (-1) false 2 4) (m : No r (-1) false 2 6 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenX, h.regular.oddDiff, h.regular.oddY, m 0, p 0 4, p 3 0, p 3 5]

private theorem case_m02 {r : Register} (h : Frame r (-1) false 2) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true i.val).contains r false 2) (h4 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r false 2) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 5).contains r false 2 ∨ (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 6).contains r false 2 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m02_0_00 h q p n
    · exact cell_m02_0_01 h q p m
    · exact cell_m02_0_02 h q p n m
    · exact cell_m02_0_03 h p m
    · exact cell_m02_0_10 h n m
    · exact cell_m02_0_01 h q p m
    · exact cell_m02_0_12 h q n m
    · exact cell_m02_0_13 h q p n
    · exact cell_m02_0_20 h q p n m
    · exact cell_m02_0_01 h q p m
    · exact cell_m02_0_22 h q p n m
    · exact cell_m02_0_23 h q p n m
    · exact cell_m02_0_30 h q p n m
    · exact cell_m02_0_01 h q p m
    · exact cell_m02_0_32 h q p n m
    · exact cell_m02_0_03 h p m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m02_1_00 h q p
    · exact cell_m02_1_01 h q m
    · exact cell_m02_1_02 h q m
    · exact cell_m02_1_00 h q p
    · exact cell_m02_1_10 h n m
    · exact cell_m02_1_01 h q m
    · exact cell_m02_1_12 h q p n m
    · exact cell_m02_1_00 h q p
    · exact cell_m02_1_20 h q p n m
    · exact cell_m02_1_01 h q m
    · exact cell_m02_1_22 h q p n m
    · exact cell_m02_1_00 h q p
    · exact cell_m02_1_00 h q p
    · exact cell_m02_1_01 h q m
    · exact cell_m02_1_32 h n m
    · exact cell_m02_1_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m02_2_00 h q p
    · exact cell_m02_2_01 h q m
    · exact cell_m02_2_00 h q p
    · exact cell_m02_2_00 h q p
    · exact cell_m02_2_10 h n m
    · exact cell_m02_2_01 h q m
    · exact cell_m02_2_00 h q p
    · exact cell_m02_2_00 h q p
    · exact cell_m02_2_00 h q p
    · exact cell_m02_2_01 h q m
    · exact cell_m02_2_00 h q p
    · exact cell_m02_2_00 h q p
    · exact cell_m02_2_00 h q p
    · exact cell_m02_2_01 h q m
    · exact cell_m02_2_32 h n m
    · exact cell_m02_2_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m02_3_00 h q p n
    · exact cell_m02_3_01 h q m
    · exact cell_m02_3_02 h q m
    · exact cell_m02_3_03 h p m
    · exact cell_m02_3_10 h n m
    · exact cell_m02_3_01 h q m
    · exact cell_m02_3_02 h q m
    · exact cell_m02_3_13 h q p n m
    · exact cell_m02_3_20 h q p n
    · exact cell_m02_3_01 h q m
    · exact cell_m02_3_02 h q m
    · exact cell_m02_3_20 h q p n
    · exact cell_m02_3_30 h q p n m
    · exact cell_m02_3_01 h q m
    · exact cell_m02_3_02 h q m
    · exact cell_m02_3_33 h p m

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_00 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 0) (m : No r (-1) true 0 6 0) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, n 4, n 5, m 0, q 2 0, q 3 0, p 0 1, p 0 2, p 0 3, p 0 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_01 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (m : No r (-1) true 0 6 1) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, m 0, q 1 0, q 2 0, q 3 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_02 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 0) (m : No r (-1) true 0 6 2) : False := by
  use_bounds [h.regular.evenSize, h.regular.num, n 0, n 5, m 0, q 0 0, q 1 0, q 2 0, q 3 0, p 0 4]

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_03 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 0) (m : No r (-1) true 0 6 3) : False := by
  use_bounds [h.regular.den, h.regular.evenSize, h.regular.evenY, h.regular.oddY, n 4, m 0, q 2 0, q 3 0, p 0 3, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_10 {r : Register} (h : Frame r (-1) true 0) (n : No r (-1) true 0 5 1) (m : No r (-1) true 0 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.oddDiff, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_12 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 5 1) (m : No r (-1) true 0 6 2) : False := by
  use_bounds [h.regular.scale, n 0, m 0, q 1 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_13 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 5 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, h.regular.run, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_20 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddX, h.regular.run, n 0, n 5, q 1 0, q 2 0, p 0 4]

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_22 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 2) (m : No r (-1) true 0 6 2) : False := by
  use_bounds [h.regular.evenSize, h.regular.num, n 0, n 5, m 0, q 0 0, q 1 0, q 2 0, q 3 0, p 0 4, p 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_23 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 2) (m : No r (-1) true 0 6 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddX, h.regular.run, n 0, m 0, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_30 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 3) (m : No r (-1) true 0 6 0) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddY, n 5, m 0, q 1 0, q 2 0, q 3 0, p 0 0, p 0 1, p 0 2, p 0 3, p 2 0, p 3 0, p 3 4]

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_32 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 5 3) (m : No r (-1) true 0 6 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSize, n 0, m 0, q 0 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_33 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 3) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddY, n 5, q 1 0, q 2 0, q 3 0, p 0 0, p 0 3, p 3 0, p 3 4]

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_00 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 4) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_01 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (m : No r (-1) true 0 6 1) : False := by
  use_bounds [h.regular.run, h.regular.scale, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_02 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (m : No r (-1) true 0 6 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, m 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_10 {r : Register} (h : Frame r (-1) true 0) (n : No r (-1) true 0 5 1) (m : No r (-1) true 0 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.oddDiff, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_12 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 1) (m : No r (-1) true 0 6 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, m 0, q 2 0, p 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_20 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 2) (m : No r (-1) true 0 6 0) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, m 0, q 2 0, q 3 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_32 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 5 3) (m : No r (-1) true 0 6 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, m 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_00 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 4) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_01 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (m : No r (-1) true 0 6 1) : False := by
  use_bounds [h.regular.scale, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_10 {r : Register} (h : Frame r (-1) true 0) (n : No r (-1) true 0 5 1) (m : No r (-1) true 0 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.oddDiff, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_32 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 5 3) (m : No r (-1) true 0 6 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSize, n 0, m 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_00 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 5 0) : False := by
  use_bounds [h.regular.evenY, h.regular.num, h.regular.oddY, n 4, q 0 5, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_01 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 4) (m : No r (-1) true 0 6 1) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, m 0, q 1 0, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_02 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (m : No r (-1) true 0 6 2) : False := by
  use_bounds [h.regular.scale, m 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_03 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 5 0) (m : No r (-1) true 0 6 3) : False := by
  use_bounds [h.regular.den, h.regular.evenY, h.regular.oddY, n 4, m 0, q 0 5, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_10 {r : Register} (h : Frame r (-1) true 0) (n : No r (-1) true 0 5 1) (m : No r (-1) true 0 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.oddDiff, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_13 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 1) (m : No r (-1) true 0 6 3) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddY, h.regular.run, n 0, m 0, q 1 0, q 2 0, q 3 0, p 0 0, p 3 0, p 3 4, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_20 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 5 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, h.regular.run, n 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_23 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 5 2) (m : No r (-1) true 0 6 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddX, h.regular.run, n 0, m 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_30 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 3) (m : No r (-1) true 0 6 0) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, n 5, n 6, m 0, q 1 0, q 2 0, q 3 0, p 0 0, p 3 0, p 3 4, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_33 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 3) (m : No r (-1) true 0 6 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.num, h.regular.oddSector.1, h.regular.oddSize, h.regular.run, n 5, m 0, q 0 0, p 3 4, p 3 5]

private theorem case_m10 {r : Register} (h : Frame r (-1) true 0) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true i.val).contains r true 0) (h4 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r true 0) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 5).contains r true 0 ∨ (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 6).contains r true 0 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m10_0_00 h q p n m
    · exact cell_m10_0_01 h q p m
    · exact cell_m10_0_02 h q p n m
    · exact cell_m10_0_03 h q p n m
    · exact cell_m10_0_10 h n m
    · exact cell_m10_0_01 h q p m
    · exact cell_m10_0_12 h q n m
    · exact cell_m10_0_13 h q n
    · exact cell_m10_0_20 h q p n
    · exact cell_m10_0_01 h q p m
    · exact cell_m10_0_22 h q p n m
    · exact cell_m10_0_23 h q p n m
    · exact cell_m10_0_30 h q p n m
    · exact cell_m10_0_01 h q p m
    · exact cell_m10_0_32 h q n m
    · exact cell_m10_0_33 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m10_1_00 h q p
    · exact cell_m10_1_01 h q m
    · exact cell_m10_1_02 h q m
    · exact cell_m10_1_00 h q p
    · exact cell_m10_1_10 h n m
    · exact cell_m10_1_01 h q m
    · exact cell_m10_1_12 h q p n m
    · exact cell_m10_1_00 h q p
    · exact cell_m10_1_20 h q p n m
    · exact cell_m10_1_01 h q m
    · exact cell_m10_1_02 h q m
    · exact cell_m10_1_00 h q p
    · exact cell_m10_1_00 h q p
    · exact cell_m10_1_01 h q m
    · exact cell_m10_1_32 h q n m
    · exact cell_m10_1_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m10_2_00 h q p
    · exact cell_m10_2_01 h q m
    · exact cell_m10_2_00 h q p
    · exact cell_m10_2_00 h q p
    · exact cell_m10_2_10 h n m
    · exact cell_m10_2_01 h q m
    · exact cell_m10_2_00 h q p
    · exact cell_m10_2_00 h q p
    · exact cell_m10_2_00 h q p
    · exact cell_m10_2_01 h q m
    · exact cell_m10_2_00 h q p
    · exact cell_m10_2_00 h q p
    · exact cell_m10_2_00 h q p
    · exact cell_m10_2_01 h q m
    · exact cell_m10_2_32 h q n m
    · exact cell_m10_2_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m10_3_00 h q n
    · exact cell_m10_3_01 h q p m
    · exact cell_m10_3_02 h q m
    · exact cell_m10_3_03 h q n m
    · exact cell_m10_3_10 h n m
    · exact cell_m10_3_01 h q p m
    · exact cell_m10_3_02 h q m
    · exact cell_m10_3_13 h q p n m
    · exact cell_m10_3_20 h q n
    · exact cell_m10_3_01 h q p m
    · exact cell_m10_3_02 h q m
    · exact cell_m10_3_23 h q n m
    · exact cell_m10_3_30 h q p n m
    · exact cell_m10_3_01 h q p m
    · exact cell_m10_3_02 h q m
    · exact cell_m10_3_33 h q p n m

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_00 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 0) (m : No r (-1) true 1 6 0) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, n 4, n 5, m 0, q 0 0, q 1 0, q 2 0, q 3 0, p 0 2, p 0 3, p 0 4, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_01 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 0) (m : No r (-1) true 1 6 1) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, m 0, q 2 0, q 3 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_02 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 0) (m : No r (-1) true 1 6 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.oddSector.1, n 0, n 5, m 0, q 0 0, q 1 0, q 2 0, q 3 0, p 0 4]

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_03 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 0) (m : No r (-1) true 1 6 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 4, m 0, q 2 0, q 3 0, p 0 3, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_10 {r : Register} (h : Frame r (-1) true 1) (n : No r (-1) true 1 5 1) (m : No r (-1) true 1 6 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_11 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (m : No r (-1) true 1 6 1) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, m 0, q 1 0, q 2 0, q 3 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_12 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 5 1) (m : No r (-1) true 1 6 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.oddSector.1, h.regular.scaleParity, n 0, m 0, q 0 0, q 1 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_13 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 5 1) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_20 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, n 5, q 1 0, q 2 0, p 0 4]

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_22 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 2) (m : No r (-1) true 1 6 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.oddSector.1, n 0, n 5, m 0, q 0 0, q 1 0, q 2 0, q 3 0, p 0 4, p 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_23 {r : Register} (h : Frame r (-1) true 1) (n : No r (-1) true 1 5 2) (m : No r (-1) true 1 6 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_30 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 3) (m : No r (-1) true 1 6 0) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, n 5, m 0, q 0 0, q 1 0, q 2 0, q 3 0, p 0 1, p 3 0, p 3 4]

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_32 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 5 3) (m : No r (-1) true 1 6 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, n 0, m 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_33 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 5, q 0 0, q 1 0, q 2 0, q 3 0, p 0 0, p 0 3, p 3 0, p 3 2, p 3 3, p 3 4]

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_00 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (p : Yes r (-1) true 1 4) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.scaleParity, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_02 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (m : No r (-1) true 1 6 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, m 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_10 {r : Register} (h : Frame r (-1) true 1) (n : No r (-1) true 1 5 1) (m : No r (-1) true 1 6 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_00 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 4) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_02 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (m : No r (-1) true 1 6 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, m 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_10 {r : Register} (h : Frame r (-1) true 1) (n : No r (-1) true 1 5 1) (m : No r (-1) true 1 6 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_00 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 0) (m : No r (-1) true 1 6 0) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, n 4, m 0, q 0 5, q 2 0, q 3 0, p 1 0, p 3 4]

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_01 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (m : No r (-1) true 1 6 1) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_02 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (m : No r (-1) true 1 6 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, m 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_03 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (n : No r (-1) true 1 5 0) (m : No r (-1) true 1 6 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, n 4, m 0, q 0 5, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_10 {r : Register} (h : Frame r (-1) true 1) (n : No r (-1) true 1 5 1) (m : No r (-1) true 1 6 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_13 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 1) (m : No r (-1) true 1 6 3) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, m 0, q 1 0, q 2 0, q 3 0, p 0 0, p 3 4, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_20 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (n : No r (-1) true 1 5 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_23 {r : Register} (h : Frame r (-1) true 1) (n : No r (-1) true 1 5 2) (m : No r (-1) true 1 6 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_30 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 3) (m : No r (-1) true 1 6 0) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, n 5, n 6, m 0, q 0 5, q 2 0, q 3 0, p 1 0, p 3 4, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_33 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 3) (m : No r (-1) true 1 6 3) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, n 5, m 0, q 0 5, q 1 4, q 2 0, q 3 0, p 1 0, p 3 4, p 3 5]

private theorem case_m11 {r : Register} (h : Frame r (-1) true 1) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true i.val).contains r true 1) (h4 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r true 1) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 5).contains r true 1 ∨ (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 6).contains r true 1 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m11_0_00 h q p n m
    · exact cell_m11_0_01 h q p n m
    · exact cell_m11_0_02 h q p n m
    · exact cell_m11_0_03 h q p n m
    · exact cell_m11_0_10 h n m
    · exact cell_m11_0_11 h q p m
    · exact cell_m11_0_12 h q n m
    · exact cell_m11_0_13 h q n
    · exact cell_m11_0_20 h q p n
    · exact cell_m11_0_11 h q p m
    · exact cell_m11_0_22 h q p n m
    · exact cell_m11_0_23 h n m
    · exact cell_m11_0_30 h q p n m
    · exact cell_m11_0_11 h q p m
    · exact cell_m11_0_32 h q n m
    · exact cell_m11_0_33 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_02 h q m
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_10 h n m
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_02 h q m
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_02 h q m
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_02 h q m
    · exact cell_m11_1_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m11_2_00 h q p
    · exact cell_m11_2_00 h q p
    · exact cell_m11_2_02 h q m
    · exact cell_m11_2_00 h q p
    · exact cell_m11_2_10 h n m
    · exact cell_m11_2_00 h q p
    · exact cell_m11_2_02 h q m
    · exact cell_m11_2_00 h q p
    · exact cell_m11_2_00 h q p
    · exact cell_m11_2_00 h q p
    · exact cell_m11_2_02 h q m
    · exact cell_m11_2_00 h q p
    · exact cell_m11_2_00 h q p
    · exact cell_m11_2_00 h q p
    · exact cell_m11_2_02 h q m
    · exact cell_m11_2_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m11_3_00 h q p n m
    · exact cell_m11_3_01 h q m
    · exact cell_m11_3_02 h q m
    · exact cell_m11_3_03 h q n m
    · exact cell_m11_3_10 h n m
    · exact cell_m11_3_01 h q m
    · exact cell_m11_3_02 h q m
    · exact cell_m11_3_13 h q p n m
    · exact cell_m11_3_20 h q n
    · exact cell_m11_3_01 h q m
    · exact cell_m11_3_02 h q m
    · exact cell_m11_3_23 h n m
    · exact cell_m11_3_30 h q p n m
    · exact cell_m11_3_01 h q m
    · exact cell_m11_3_02 h q m
    · exact cell_m11_3_33 h q p n m

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_00 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 0) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, n 4, n 5, q 2 0, q 3 0, p 0 3, p 0 4, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_01 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 0) (m : No r (-1) true 2 6 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, n 0, m 0, q 2 0, q 3 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_02 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 0) (m : No r (-1) true 2 6 2) : False := by
  use_bounds [h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.2, n 5, m 0, q 0 0, q 1 0, q 2 0, q 3 0, p 0 4]

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_03 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (m : No r (-1) true 2 6 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.num, h.regular.oddDiff, m 0, q 1 0, q 2 0, q 3 0, p 0 3, p 2 0, p 3 0, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_10 {r : Register} (h : Frame r (-1) true 2) (n : No r (-1) true 2 5 1) (m : No r (-1) true 2 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.oddDiff, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_11 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 1) (m : No r (-1) true 2 6 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, n 0, m 0, q 1 0, q 2 0, q 3 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_12 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 5 1) (m : No r (-1) true 2 6 2) : False := by
  use_bounds [h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.2, h.regular.scaleParity, n 0, m 0, q 0 0, q 1 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_13 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddX, h.regular.run, n 0, q 1 0, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_20 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 2) (m : No r (-1) true 2 6 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.2, h.regular.oddSize, h.regular.oddX, h.regular.run, h.regular.scaleParity, gap h 0 2 0 0 0, n 0, n 6, m 0, q 1 0, q 2 0, p 0 4, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_21 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (m : No r (-1) true 2 6 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, m 0, q 1 0, q 2 0, q 3 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_22 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 2) (m : No r (-1) true 2 6 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.2, h.regular.oddSize, h.regular.scaleParity, gap h 0 2 0 0 0, n 6, m 0, q 0 0, q 1 0, q 2 0, q 3 0, p 0 4]

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_23 {r : Register} (h : Frame r (-1) true 2) (n : No r (-1) true 2 5 2) (m : No r (-1) true 2 6 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.2, h.regular.oddX, h.regular.run, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_30 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 3) (m : No r (-1) true 2 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.num, h.regular.oddDiff, h.regular.run, n 6, m 0, q 1 0, q 2 0, q 3 0, p 0 3, p 2 0, p 3 0, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_32 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 5 3) (m : No r (-1) true 2 6 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, n 0, m 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_00 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 4) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, q 2 0, q 3 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_01 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (m : No r (-1) true 2 6 1) : False := by
  use_bounds [h.regular.run, h.regular.scale, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_02 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (m : No r (-1) true 2 6 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, m 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_10 {r : Register} (h : Frame r (-1) true 2) (n : No r (-1) true 2 5 1) (m : No r (-1) true 2 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.oddDiff, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_12 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 1) (m : No r (-1) true 2 6 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, m 0, q 2 0, p 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_13 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, q 2 0, p 1 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_22 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 2) (m : No r (-1) true 2 6 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, m 0, q 2 0, p 0 0, p 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_00 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 4) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_01 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (m : No r (-1) true 2 6 1) : False := by
  use_bounds [h.regular.scale, m 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_10 {r : Register} (h : Frame r (-1) true 2) (n : No r (-1) true 2 5 1) (m : No r (-1) true 2 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.oddDiff, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_00 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (n : No r (-1) true 2 5 0) : False := by
  use_bounds [h.regular.den, n 4, q 0 5, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_01 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 4) (m : No r (-1) true 2 6 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, m 0, q 1 0, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_02 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (m : No r (-1) true 2 6 2) : False := by
  use_bounds [h.regular.scale, m 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_03 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 4) (m : No r (-1) true 2 6 3) : False := by
  use_bounds [h.regular.evenX, h.regular.oddDiff, h.regular.oddY, m 0, q 2 0, p 0 0, p 3 0, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_10 {r : Register} (h : Frame r (-1) true 2) (n : No r (-1) true 2 5 1) (m : No r (-1) true 2 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.oddDiff, n 0, m 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_20 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddX, h.regular.run, n 0, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_30 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 3) (m : No r (-1) true 2 6 0) : False := by
  use_bounds [h.regular.den, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddParity, h.regular.oddY, h.regular.run, gap h 6 3 0 0 0, n 6, n 7, m 0, q 1 0, q 2 0, p 0 0, p 3 0, p 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_33 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 4) (m : No r (-1) true 2 6 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, m 0, q 0 0, p 3 5]

private theorem case_m12 {r : Register} (h : Frame r (-1) true 2) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true i.val).contains r true 2) (h4 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r true 2) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 5).contains r true 2 ∨ (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 6).contains r true 2 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m12_0_00 h q p n
    · exact cell_m12_0_01 h q p n m
    · exact cell_m12_0_02 h q p n m
    · exact cell_m12_0_03 h q p m
    · exact cell_m12_0_10 h n m
    · exact cell_m12_0_11 h q p n m
    · exact cell_m12_0_12 h q n m
    · exact cell_m12_0_13 h q p n
    · exact cell_m12_0_20 h q p n m
    · exact cell_m12_0_21 h q p m
    · exact cell_m12_0_22 h q p n m
    · exact cell_m12_0_23 h n m
    · exact cell_m12_0_30 h q p n m
    · exact cell_m12_0_21 h q p m
    · exact cell_m12_0_32 h q n m
    · exact cell_m12_0_03 h q p m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m12_1_00 h q p
    · exact cell_m12_1_01 h q m
    · exact cell_m12_1_02 h q m
    · exact cell_m12_1_00 h q p
    · exact cell_m12_1_10 h n m
    · exact cell_m12_1_01 h q m
    · exact cell_m12_1_12 h q p n m
    · exact cell_m12_1_13 h q p n
    · exact cell_m12_1_00 h q p
    · exact cell_m12_1_01 h q m
    · exact cell_m12_1_22 h q p n m
    · exact cell_m12_1_00 h q p
    · exact cell_m12_1_00 h q p
    · exact cell_m12_1_01 h q m
    · exact cell_m12_1_02 h q m
    · exact cell_m12_1_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m12_2_00 h q p
    · exact cell_m12_2_01 h q m
    · exact cell_m12_2_00 h q p
    · exact cell_m12_2_00 h q p
    · exact cell_m12_2_10 h n m
    · exact cell_m12_2_01 h q m
    · exact cell_m12_2_00 h q p
    · exact cell_m12_2_00 h q p
    · exact cell_m12_2_00 h q p
    · exact cell_m12_2_01 h q m
    · exact cell_m12_2_00 h q p
    · exact cell_m12_2_00 h q p
    · exact cell_m12_2_00 h q p
    · exact cell_m12_2_01 h q m
    · exact cell_m12_2_00 h q p
    · exact cell_m12_2_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m12_3_00 h q n
    · exact cell_m12_3_01 h q p m
    · exact cell_m12_3_02 h q m
    · exact cell_m12_3_03 h q p m
    · exact cell_m12_3_10 h n m
    · exact cell_m12_3_01 h q p m
    · exact cell_m12_3_02 h q m
    · exact cell_m12_3_03 h q p m
    · exact cell_m12_3_20 h q p n
    · exact cell_m12_3_01 h q p m
    · exact cell_m12_3_02 h q m
    · exact cell_m12_3_20 h q p n
    · exact cell_m12_3_30 h q p n m
    · exact cell_m12_3_01 h q p m
    · exact cell_m12_3_02 h q m
    · exact cell_m12_3_33 h q p m

/-- **The short L entry of sign `+` against the opposite copy** at a `2` exit, in register
coordinates. -/
theorem arith : Arith false true := by
  intro r prev par sec h sign m lat i hc h4
  rcases sign with rfl|rfl <;> cases par <;> fin_cases sec
  · exact case_p00 ⟨h,m,lat⟩ i hc h4
  · exact case_p01 ⟨h,m,lat⟩ i hc h4
  · exact case_p02 ⟨h,m,lat⟩ i hc h4
  · exact case_p10 ⟨h,m,lat⟩ i hc h4
  · exact case_p11 ⟨h,m,lat⟩ i hc h4
  · exact case_p12 ⟨h,m,lat⟩ i hc h4
  · exact case_m00 ⟨h,m,lat⟩ i hc h4
  · exact case_m01 ⟨h,m,lat⟩ i hc h4
  · exact case_m02 ⟨h,m,lat⟩ i hc h4
  · exact case_m10 ⟨h,m,lat⟩ i hc h4
  · exact case_m11 ⟨h,m,lat⟩ i hc h4
  · exact case_m12 ⟨h,m,lat⟩ i hc h4

/-- The bridge does not meet the opposite full copy in a regular
register frame. -/
theorem bridge_arith : BridgeArith false true := by
  intro r prev par sec h sign m lat hb ho
  have F : Frame r prev par sec := ⟨h, m, lat⟩
  have q : Yes r prev par sec 1 := Shape.inside_bounds _ _ _ _ (valid F sign 1) hb
  have p : Yes r prev par sec 4 := Shape.inside_bounds _ _ _ _ (valid F sign 4) ho
  rcases sign with rfl | rfl <;> cases par <;> fin_cases sec
  · exact cell_p00_1_00 F q p
  · exact cell_p01_1_00 F q p
  · exact cell_p02_1_00 F q p
  · exact cell_p10_1_00 F q p
  · exact cell_p11_1_00 F q p
  · exact cell_p12_1_00 F q p
  · exact cell_m00_1_00 F q p
  · exact cell_m01_1_00 F q p
  · exact cell_m02_1_00 F q p
  · exact cell_m10_1_00 F q p
  · exact cell_m11_1_00 F q p
  · exact cell_m12_1_00 F q p

end FLatticePaper.Tiles.LOpp2TestsPlus
