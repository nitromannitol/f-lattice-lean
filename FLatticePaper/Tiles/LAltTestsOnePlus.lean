import FLatticePaper.Tiles.LAltFrame
import Mathlib.Tactic.ClearExcept

/-! The register contradictions for the pieces of the elongated L entry of sign `+` at a `1` exit: a piece and the slot
translated by the alternate shift against the faces of the slot, and the slot and its alternate translate against the
faces of its standard translate (generated from the integer-set cuts). -/

namespace FLatticePaper.Tiles.LAltTestsOnePlus

open FLatticePaper.Farey CorrectedRegisterDiagram CorrectedLevelTests LAltFrame Lean

private abbrev Yes (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) :=
  ∀ j, (shape r true prev (decide (orientation true prev ≠ 1)) true i).bounds r par sec j true
private abbrev No (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) (j : Fin 4) :=
  (shape r true prev (decide (orientation true prev ≠ 1)) true i).bounds r par sec j false

private structure Frame (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) : Prop where
  regular : Regular r true sec
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 7, (shape r true prev (decide (orientation true prev ≠ 1)) true i.val).lattice r (orientation true prev) par sec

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
    norm_num [shape,corrected,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement,
      oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,mulI] at $ns:ident*
    all_goals first
      | omega
      | (rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
         rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
         omega)))

private theorem valid {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r prev par sec)
    (sign : prev=1 ∨ prev= -1) (i : Fin 7) (j : Fin 4) : ((shape r true prev (decide (orientation true prev ≠ 1)) true i.val).line r par sec j).valid := by
  have p := h.regular.oddSize
  have q := h.regular.evenSize
  have n := h.regular.num
  have d := h.regular.den
  have s := h.regular.run
  have m := h.regular.scale
  rcases sign with rfl|rfl <;> fin_cases i <;> fin_cases j
  all_goals norm_num [shape,corrected,orientation,Shape.line,Shape.probe,Probe.line,Line.valid] at p q s m ⊢ <;> omega

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 5) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, q 0 0, q 1 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, q 3 0, p 1 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 5) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, q 0 0, q 1 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 3) : False := by
  use_bounds [h.regular.evenY, h.regular.oddSize, h.regular.oddY, n 0, q 0 0, q 1 0, q 3 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 0) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, n 0, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (n : No r 1 false 0 4 1) : False := by
  use_bounds [h.regular.run, h.regular.scale, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, h.regular.run, n 0, q 1 0, p 0 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (n : No r 1 false 0 4 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddY, h.regular.run, n 6, q 0 0, q 1 0, q 3 5]

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 5) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 5) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 5) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (n : No r 1 false 0 4 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, n 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, q 0 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, h.regular.run, h.regular.scale, h.regular.scaleParity, n 6, q 1 5, q 2 0, q 3 0, p 1 0, p 2 0, p 2 3, p 2 4]

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (n : No r 1 false 0 4 2) : False := by
  use_bounds [h.regular.run, h.regular.scale, n 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, h.regular.run, h.regular.scale, gap h 3 3 0 0 2, n 6, n 7, q 1 5, q 2 0, q 3 0, p 0 0, p 1 0, p 2 0, p 2 3, p 2 4]

set_option maxHeartbeats 400000 in
private theorem cell_p00_4_0 {r : Register} (h : Frame r 1 false 0) (p : Yes r 1 false 0 5) (n : No r 1 false 0 6 0) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p00_4_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 4) (p : Yes r 1 false 0 5) (n : No r 1 false 0 6 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, n 5, q 1 0, q 1 1, q 1 2, q 1 3, q 1 4, q 1 5, q 2 0, q 3 6, p 0 0, p 2 0, p 2 4]

set_option maxHeartbeats 400000 in
private theorem cell_p00_4_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 4) (p : Yes r 1 false 0 5) (n : No r 1 false 0 6 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddDiff, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, h.regular.scale, h.regular.scaleParity, n 5, q 1 0, q 1 1, q 1 2, q 1 3, q 1 4, q 1 5, q 2 0, q 3 5, p 0 0, p 0 1, p 0 2, p 0 3, p 0 4, p 1 0, p 2 0, p 2 4]

set_option maxHeartbeats 400000 in
private theorem cell_p00_4_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 4) (p : Yes r 1 false 0 5) (n : No r 1 false 0 6 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, q 1 0, q 3 0, p 0 0]

private theorem case_p00 {r : Register} (h : Frame r 1 false 0) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true i.val).contains r false 0) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r false 0) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p00_0_0 h q p
    · exact cell_p00_0_1 h q p n
    · exact cell_p00_0_2 h q p
    · exact cell_p00_0_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p00_1_0 h q p n
    · exact cell_p00_1_1 h q n
    · exact cell_p00_1_2 h q p n
    · exact cell_p00_1_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p00_2_0 h q p
    · exact cell_p00_2_1 h q p
    · exact cell_p00_2_2 h q p
    · exact cell_p00_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p00_3_0 h q p n
    · exact cell_p00_3_1 h q p n
    · exact cell_p00_3_2 h q n
    · exact cell_p00_3_3 h q p n

private theorem std_p00 {r : Register} (h : Frame r 1 false 0)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r false 0) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r false 0) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 6).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_p00_4_0 h p n
  · exact cell_p00_4_1 h q p n
  · exact cell_p00_4_2 h q p n
  · exact cell_p00_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 5) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.scaleParity, q 0 0, q 1 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 4 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 0, q 1 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 5) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.scaleParity, q 0 0, q 1 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 4 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 0, q 0 0, q 1 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (n : No r 1 false 1 4 1) : False := by
  use_bounds [h.regular.run, h.regular.scale, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, q 1 0, p 0 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, n 6, q 0 0, q 1 0, q 1 6, q 3 5, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 5) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 5) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 5) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (n : No r 1 false 1 4 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, q 2 0, q 3 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 1) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 7, q 0 0, q 1 0, q 1 6, q 2 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 0, q 0 0, q 1 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, gap h 3 3 0 0 2, n 0, n 6, n 7, q 0 4, q 1 6, q 2 0, q 3 0, p 0 0, p 2 3, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_4_0 {r : Register} (h : Frame r 1 false 1) (p : Yes r 1 false 1 5) (n : No r 1 false 1 6 0) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_4_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 4) (p : Yes r 1 false 1 5) (n : No r 1 false 1 6 1) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.run, h.regular.scale, n 6, q 1 6, q 3 5, p 0 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p01_4_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 4) (p : Yes r 1 false 1 5) (n : No r 1 false 1 6 2) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 5, q 1 0, q 3 5, p 0 0, p 0 5, p 2 4]

set_option maxHeartbeats 400000 in
private theorem cell_p01_4_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 4) (p : Yes r 1 false 1 5) (n : No r 1 false 1 6 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 0, q 1 0, q 3 0, p 0 0]

private theorem case_p01 {r : Register} (h : Frame r 1 false 1) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true i.val).contains r false 1) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r false 1) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p01_0_0 h q p
    · exact cell_p01_0_1 h q n
    · exact cell_p01_0_2 h q p
    · exact cell_p01_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p01_1_0 h q p n
    · exact cell_p01_1_1 h q n
    · exact cell_p01_1_2 h q p n
    · exact cell_p01_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p01_2_0 h q p
    · exact cell_p01_2_1 h q p
    · exact cell_p01_2_2 h q p
    · exact cell_p01_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p01_3_0 h q p n
    · exact cell_p01_3_1 h q p n
    · exact cell_p01_3_2 h q p n
    · exact cell_p01_3_3 h q p n

private theorem std_p01 {r : Register} (h : Frame r 1 false 1)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r false 1) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r false 1) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 6).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_p01_4_0 h p n
  · exact cell_p01_4_1 h q p n
  · exact cell_p01_4_2 h q p n
  · exact cell_p01_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 5) : False := by
  use_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, q 0 0, q 1 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, n 0, q 1 0, q 2 0, q 3 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 5) : False := by
  use_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, q 0 0, q 1 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 5) : False := by
  use_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, q 0 0, q 1 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, n 0, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (n : No r 1 false 2 4 1) : False := by
  use_bounds [h.regular.run, h.regular.scale, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.run, n 0, q 1 0, p 0 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 3) : False := by
  use_bounds [h.regular.den, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.2, h.regular.oddSize, h.regular.run, h.regular.scale, n 6, q 1 0, q 3 5, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 5) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 5) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 5) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (n : No r 1 false 2 4 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, n 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, n 0, q 2 0, q 3 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSize, h.regular.oddY, n 7, q 0 0, q 1 0, q 1 6, q 2 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, q 1 0, p 0 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSize, gap h 3 3 0 0 2, n 6, n 7, q 0 1, q 1 0, q 2 0, q 3 0, p 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_4_0 {r : Register} (h : Frame r 1 false 2) (p : Yes r 1 false 2 5) (n : No r 1 false 2 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p02_4_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 4) (p : Yes r 1 false 2 5) (n : No r 1 false 2 6 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, h.regular.oddY, n 0, n 6, q 1 0, q 1 1, q 1 2, q 1 6, q 2 0, q 3 6, p 0 0, p 1 0, p 2 0, p 2 1]

set_option maxHeartbeats 400000 in
private theorem cell_p02_4_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 4) (p : Yes r 1 false 2 5) (n : No r 1 false 2 6 2) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, h.regular.oddY, h.regular.scale, n 5, q 1 0, q 1 1, q 1 2, q 2 0, q 3 5, p 0 0, p 0 5, p 1 0, p 2 0, p 2 1, p 2 4]

set_option maxHeartbeats 400000 in
private theorem cell_p02_4_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 4) (p : Yes r 1 false 2 5) (n : No r 1 false 2 6 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, q 1 0, q 3 0, p 0 0]

private theorem case_p02 {r : Register} (h : Frame r 1 false 2) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true i.val).contains r false 2) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r false 2) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p02_0_0 h q p
    · exact cell_p02_0_1 h q p n
    · exact cell_p02_0_2 h q p
    · exact cell_p02_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p02_1_0 h q p n
    · exact cell_p02_1_1 h q n
    · exact cell_p02_1_2 h q p n
    · exact cell_p02_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p02_2_0 h q p
    · exact cell_p02_2_1 h q p
    · exact cell_p02_2_2 h q p
    · exact cell_p02_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p02_3_0 h q p n
    · exact cell_p02_3_1 h q p n
    · exact cell_p02_3_2 h q p n
    · exact cell_p02_3_3 h q p n

private theorem std_p02 {r : Register} (h : Frame r 1 false 2)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r false 2) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r false 2) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 6).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_p02_4_0 h p n
  · exact cell_p02_4_1 h q p n
  · exact cell_p02_4_2 h q p n
  · exact cell_p02_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 5) : False := by
  use_bounds [h.regular.evenY, h.regular.oddSize, h.regular.oddY, q 0 0, q 1 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 1) : False := by
  use_bounds [h.regular.evenY, h.regular.oddSize, h.regular.oddY, n 0, q 1 0, q 2 0, q 3 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 5) : False := by
  use_bounds [h.regular.evenY, h.regular.oddSize, h.regular.oddY, q 0 0, q 1 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 5) : False := by
  use_bounds [h.regular.evenY, h.regular.oddSize, h.regular.oddY, q 0 0, q 1 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 0) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, n 0, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (n : No r 1 true 0 4 1) : False := by
  use_bounds [h.regular.run, h.regular.scale, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, h.regular.run, n 0, q 1 0, p 0 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, h.regular.run, n 6, q 0 0, q 1 0, q 3 4, q 3 5, p 0 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 5) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 1) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, n 0, q 1 0, q 2 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 5) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (n : No r 1 true 0 4 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, n 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 0) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, n 0, q 2 0, q 3 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 1) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddSize, h.regular.oddY, n 6, q 1 5, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 4 2) : False := by
  use_bounds [h.regular.run, h.regular.scale, n 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 3) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddSize, h.regular.oddY, n 6, q 1 0, q 1 5, q 3 0, p 2 0, p 2 4]

set_option maxHeartbeats 400000 in
private theorem cell_p10_4_0 {r : Register} (h : Frame r 1 true 0) (p : Yes r 1 true 0 5) (n : No r 1 true 0 6 0) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_4_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 4) (p : Yes r 1 true 0 5) (n : No r 1 true 0 6 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 5, q 1 0, q 1 1, q 1 2, q 1 3, q 1 4, q 1 5, q 2 0, q 3 4, q 3 5, p 0 0, p 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p10_4_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 4) (p : Yes r 1 true 0 5) (n : No r 1 true 0 6 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 5, q 0 0, q 1 0, p 2 4]

set_option maxHeartbeats 400000 in
private theorem cell_p10_4_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 4) (p : Yes r 1 true 0 5) (n : No r 1 true 0 6 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, q 1 0, q 3 0, p 0 0]

private theorem case_p10 {r : Register} (h : Frame r 1 true 0) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true i.val).contains r true 0) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r true 0) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p10_0_0 h q p
    · exact cell_p10_0_1 h q p n
    · exact cell_p10_0_2 h q p
    · exact cell_p10_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p10_1_0 h q p n
    · exact cell_p10_1_1 h q n
    · exact cell_p10_1_2 h q p n
    · exact cell_p10_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p10_2_0 h q p
    · exact cell_p10_2_1 h q p n
    · exact cell_p10_2_2 h q p
    · exact cell_p10_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p10_3_0 h q p n
    · exact cell_p10_3_1 h q p n
    · exact cell_p10_3_2 h q n
    · exact cell_p10_3_3 h q p n

private theorem std_p10 {r : Register} (h : Frame r 1 true 0)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r true 0) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r true 0) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 6).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_p10_4_0 h p n
  · exact cell_p10_4_1 h q p n
  · exact cell_p10_4_2 h q p n
  · exact cell_p10_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 5) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, q 0 0, q 1 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 4 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 0, q 1 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 5) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, q 0 0, q 1 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 4 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.scaleParity, n 0, q 0 0, q 1 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (n : No r 1 true 1 4 1) : False := by
  use_bounds [h.regular.run, h.regular.scale, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, q 1 0, p 0 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.run, n 0, n 6, q 0 0, q 1 0, q 1 5, q 3 5, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 5) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 5) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 5) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (n : No r 1 true 1 4 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, q 2 0, q 3 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, h.regular.scaleParity, n 6, q 1 5, q 2 0, q 3 0, p 2 0, p 2 4]

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 0, q 0 0, q 1 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, h.regular.scaleParity, n 6, q 1 5, q 2 0, q 3 0, p 2 0, p 2 4]

set_option maxHeartbeats 400000 in
private theorem cell_p11_4_0 {r : Register} (h : Frame r 1 true 1) (p : Yes r 1 true 1 5) (n : No r 1 true 1 6 0) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p11_4_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 4) (p : Yes r 1 true 1 5) (n : No r 1 true 1 6 1) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.scaleParity, n 5, q 1 0, q 1 1, q 1 2, q 1 3, q 1 4, q 1 5, q 2 0, q 3 5, p 0 0, p 2 0, p 2 3, p 2 4]

set_option maxHeartbeats 400000 in
private theorem cell_p11_4_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 4) (p : Yes r 1 true 1 5) (n : No r 1 true 1 6 2) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 5, q 0 0, q 1 0, p 2 4]

set_option maxHeartbeats 400000 in
private theorem cell_p11_4_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 4) (p : Yes r 1 true 1 5) (n : No r 1 true 1 6 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 0, q 1 0, q 3 0, p 0 0]

private theorem case_p11 {r : Register} (h : Frame r 1 true 1) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true i.val).contains r true 1) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r true 1) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p11_0_0 h q p
    · exact cell_p11_0_1 h q n
    · exact cell_p11_0_2 h q p
    · exact cell_p11_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p11_1_0 h q p n
    · exact cell_p11_1_1 h q n
    · exact cell_p11_1_2 h q p n
    · exact cell_p11_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p11_2_0 h q p
    · exact cell_p11_2_1 h q p
    · exact cell_p11_2_2 h q p
    · exact cell_p11_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p11_3_0 h q p n
    · exact cell_p11_3_1 h q p n
    · exact cell_p11_3_2 h q p n
    · exact cell_p11_3_3 h q p n

private theorem std_p11 {r : Register} (h : Frame r 1 true 1)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r true 1) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r true 1) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 6).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_p11_4_0 h p n
  · exact cell_p11_4_1 h q p n
  · exact cell_p11_4_2 h q p n
  · exact cell_p11_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 5) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, q 0 0, q 1 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, q 3 0, p 1 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 5) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, q 0 0, q 1 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 4 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, q 0 0, q 1 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, n 0, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (n : No r 1 true 2 4 1) : False := by
  use_bounds [h.regular.run, h.regular.scale, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.run, n 0, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 3) : False := by
  use_bounds [h.regular.evenSector.2, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddY, h.regular.run, h.regular.scale, n 6, q 0 0, q 1 0, q 3 0, q 3 5, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 5) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, n 0, q 1 0, q 2 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 5) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (n : No r 1 true 2 4 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, n 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, n 0, q 2 0, q 3 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 1) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSize, n 6, q 1 5, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSize, n 0, q 0 0, q 1 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, h.regular.oddY, gap h 3 3 0 0 2, n 6, n 7, q 0 3, q 1 0, q 1 5, q 3 0, p 1 0, p 2 0, p 2 4, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_4_0 {r : Register} (h : Frame r 1 true 2) (p : Yes r 1 true 2 5) (n : No r 1 true 2 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_4_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 4) (p : Yes r 1 true 2 5) (n : No r 1 true 2 6 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, h.regular.oddY, n 0, n 5, q 1 0, q 1 1, q 1 2, q 1 3, q 1 4, q 1 5, q 2 0, q 3 6, p 0 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_p12_4_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 4) (p : Yes r 1 true 2 5) (n : No r 1 true 2 6 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, h.regular.oddY, n 5, q 0 0, q 1 0, q 1 1, q 1 2, q 1 3, q 1 4, q 1 5, q 2 0, q 3 0, q 3 5, p 0 0, p 0 1, p 0 2, p 0 3, p 0 4, p 2 0, p 2 1, p 2 4]

set_option maxHeartbeats 400000 in
private theorem cell_p12_4_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 4) (p : Yes r 1 true 2 5) (n : No r 1 true 2 6 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, q 1 0, q 3 0, p 0 0]

private theorem case_p12 {r : Register} (h : Frame r 1 true 2) (i : Fin 4)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true i.val).contains r true 2) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r true 2) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p12_0_0 h q p
    · exact cell_p12_0_1 h q p n
    · exact cell_p12_0_2 h q p
    · exact cell_p12_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p12_1_0 h q p n
    · exact cell_p12_1_1 h q n
    · exact cell_p12_1_2 h q p n
    · exact cell_p12_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p12_2_0 h q p
    · exact cell_p12_2_1 h q p n
    · exact cell_p12_2_2 h q p
    · exact cell_p12_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p12_3_0 h q p n
    · exact cell_p12_3_1 h q p n
    · exact cell_p12_3_2 h q p n
    · exact cell_p12_3_3 h q p n

private theorem std_p12 {r : Register} (h : Frame r 1 true 2)
    (hc : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 4).contains r true 2) (h5 : (shape r true 1 (decide (orientation true 1 ≠ 1)) true 5).contains r true 2) :
    (shape r true 1 (decide (orientation true 1 ≠ 1)) true 6).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_p12_4_0 h p n
  · exact cell_p12_4_1 h q p n
  · exact cell_p12_4_2 h q p n
  · exact cell_p12_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 5) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, q 0 0, q 1 0, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, q 2 0, p 1 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 2) : False := by
  use_bounds [h.regular.evenY, h.regular.oddSize, h.regular.oddY, h.regular.scaleParity, n 0, q 0 0, q 1 0, q 2 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 5) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, q 0 0, q 1 0, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 0) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, n 0, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (n : No r (-1) false 0 4 1) : False := by
  use_bounds [h.regular.run, h.regular.scale, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddSector.1, h.regular.oddY, h.regular.run, n 6, q 0 0, q 1 0, q 2 5, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, h.regular.run, n 0, q 1 0, p 0 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 5) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 5) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (n : No r (-1) false 0 4 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, n 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 5) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, q 0 0, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddDiff, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 6, q 0 0, q 1 5, q 2 0, q 3 0, p 0 0, p 1 0, p 3 0, p 3 2, p 3 3, p 3 4]

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 2) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSize, h.regular.evenX, h.regular.num, h.regular.oddDiff, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 6, q 0 5, q 1 5, q 2 0, q 3 0, p 3 0, p 3 3, p 3 4]

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (n : No r (-1) false 0 4 3) : False := by
  use_bounds [h.regular.run, h.regular.scale, n 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_4_0 {r : Register} (h : Frame r (-1) false 0) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 6 0) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_4_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 4) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 6 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, n 5, q 0 0, q 1 0, q 1 5, q 2 4, q 2 5, q 3 0, p 0 0, p 1 0, p 3 0, p 3 4]

set_option maxHeartbeats 400000 in
private theorem cell_m00_4_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 4) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 6 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, q 1 0, q 2 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m00_4_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 4) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 6 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 5, q 0 0, q 1 0, p 3 4]

private theorem case_m00 {r : Register} (h : Frame r (-1) false 0) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true i.val).contains r false 0) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r false 0) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m00_0_0 h q p
    · exact cell_m00_0_1 h q p n
    · exact cell_m00_0_2 h q p n
    · exact cell_m00_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m00_1_0 h q p n
    · exact cell_m00_1_1 h q n
    · exact cell_m00_1_2 h q p n
    · exact cell_m00_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m00_2_0 h q p
    · exact cell_m00_2_1 h q p
    · exact cell_m00_2_2 h q n
    · exact cell_m00_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m00_3_0 h q p n
    · exact cell_m00_3_1 h q p n
    · exact cell_m00_3_2 h q p n
    · exact cell_m00_3_3 h q n

private theorem std_m00 {r : Register} (h : Frame r (-1) false 0)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r false 0) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r false 0) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 6).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_m00_4_0 h p n
  · exact cell_m00_4_1 h q p n
  · exact cell_m00_4_2 h q p n
  · exact cell_m00_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 5) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.scaleParity, q 0 0, q 1 0, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 4 1) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 0, q 1 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 4 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 0, q 0 0, q 1 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 5) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.scaleParity, q 0 0, q 1 0, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (n : No r (-1) false 1 4 1) : False := by
  use_bounds [h.regular.run, h.regular.scale, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.run, n 0, n 6, q 0 0, q 1 0, q 1 4, q 2 5, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, q 1 0, p 0 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 5) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 5) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (n : No r (-1) false 1 4 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 5) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, q 2 0, q 3 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 1) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.2, h.regular.oddSize, h.regular.scaleParity, n 5, q 0 0, q 1 4, q 2 0, q 3 0, p 0 0, p 3 0, p 3 3, p 3 4]

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.scaleParity, n 6, q 1 4, q 2 0, q 3 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 0, q 0 0, q 1 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_4_0 {r : Register} (h : Frame r (-1) false 1) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 6 0) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_4_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 4) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 6 1) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 4, q 0 0, q 1 0, q 1 1, q 1 2, q 1 3, q 1 4, q 2 5, q 3 0, p 0 0, p 3 0, p 3 3, p 3 4]

set_option maxHeartbeats 400000 in
private theorem cell_m01_4_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 4) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 6 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 0, q 1 0, q 2 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m01_4_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 4) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 6 3) : False := by
  use_bounds [h.regular.den, h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.scale, n 5, q 0 0, q 1 0, q 1 1, q 1 2, q 1 3, q 1 4, q 2 5, q 3 0, p 0 0, p 0 1, p 0 2, p 0 3, p 0 4, p 0 5, p 1 0, p 3 0, p 3 4]

private theorem case_m01 {r : Register} (h : Frame r (-1) false 1) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true i.val).contains r false 1) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r false 1) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m01_0_0 h q p
    · exact cell_m01_0_1 h q n
    · exact cell_m01_0_2 h q n
    · exact cell_m01_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m01_1_0 h q p n
    · exact cell_m01_1_1 h q n
    · exact cell_m01_1_2 h q p n
    · exact cell_m01_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m01_2_0 h q p
    · exact cell_m01_2_1 h q p
    · exact cell_m01_2_2 h q n
    · exact cell_m01_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m01_3_0 h q p n
    · exact cell_m01_3_1 h q p n
    · exact cell_m01_3_2 h q p n
    · exact cell_m01_3_3 h q p n

private theorem std_m01 {r : Register} (h : Frame r (-1) false 1)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r false 1) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r false 1) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 6).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_m01_4_0 h p n
  · exact cell_m01_4_1 h q p n
  · exact cell_m01_4_2 h q p n
  · exact cell_m01_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 5) : False := by
  use_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, q 0 0, q 1 0, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, n 0, q 1 0, q 2 0, q 3 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 5) : False := by
  use_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, q 0 0, q 1 0, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 5) : False := by
  use_bounds [h.regular.evenDiff, h.regular.oddDiff, h.regular.oddSize, q 0 0, q 1 0, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, n 0, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (n : No r (-1) false 2 4 1) : False := by
  use_bounds [h.regular.run, h.regular.scale, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 2) : False := by
  use_bounds [h.regular.den, h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, h.regular.run, n 0, n 6, q 0 0, q 1 0, q 1 4, q 2 5, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.run, n 0, q 1 0, p 0 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 5) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 5) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (n : No r (-1) false 2 4 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, n 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 5) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, n 0, q 2 0, q 3 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSize, h.regular.oddY, n 5, q 1 4, q 2 0, q 3 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (n : No r (-1) false 2 4 2) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSize, n 0, n 6, q 1 4, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, q 1 0, p 0 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_4_0 {r : Register} (h : Frame r (-1) false 2) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_4_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 4) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 6 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 4, q 1 0, q 1 1, q 1 2, q 1 3, q 1 4, q 2 5, q 3 0, p 0 0, p 1 0, p 3 0, p 3 1]

set_option maxHeartbeats 400000 in
private theorem cell_m02_4_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 4) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 6 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, q 1 0, q 2 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m02_4_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 4) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 6 3) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, h.regular.scale, n 5, q 1 0, q 1 1, q 1 2, q 1 3, q 1 4, q 2 5, q 3 0, p 0 0, p 0 1, p 0 5, p 1 0, p 3 0, p 3 4]

private theorem case_m02 {r : Register} (h : Frame r (-1) false 2) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true i.val).contains r false 2) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r false 2) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m02_0_0 h q p
    · exact cell_m02_0_1 h q p n
    · exact cell_m02_0_2 h q p
    · exact cell_m02_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m02_1_0 h q p n
    · exact cell_m02_1_1 h q n
    · exact cell_m02_1_2 h q p n
    · exact cell_m02_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m02_2_0 h q p
    · exact cell_m02_2_1 h q p
    · exact cell_m02_2_2 h q n
    · exact cell_m02_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m02_3_0 h q p n
    · exact cell_m02_3_1 h q p n
    · exact cell_m02_3_2 h q n
    · exact cell_m02_3_3 h q p n

private theorem std_m02 {r : Register} (h : Frame r (-1) false 2)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r false 2) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r false 2) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 6).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_m02_4_0 h p n
  · exact cell_m02_4_1 h q p n
  · exact cell_m02_4_2 h q p n
  · exact cell_m02_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 5) : False := by
  use_bounds [h.regular.evenY, h.regular.oddSize, h.regular.oddY, q 0 0, q 1 0, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 4 1) : False := by
  use_bounds [h.regular.evenY, h.regular.oddSize, h.regular.oddY, n 0, q 1 0, q 2 0, q 3 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 5) : False := by
  use_bounds [h.regular.evenY, h.regular.oddSize, h.regular.oddY, q 0 0, q 1 0, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 5) : False := by
  use_bounds [h.regular.evenY, h.regular.oddSize, h.regular.oddY, q 0 0, q 1 0, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 4 0) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, n 0, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 4 1) : False := by
  use_bounds [h.regular.run, h.regular.scale, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 4 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenX, h.regular.evenY, h.regular.oddDiff, h.regular.oddSector.1, h.regular.oddY, h.regular.run, n 6, q 0 0, q 1 0, q 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 4 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, h.regular.run, n 0, q 1 0, p 0 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 5) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 4 1) : False := by
  use_bounds [h.regular.evenSize, h.regular.evenY, h.regular.oddY, n 0, q 1 0, q 2 0, q 3 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 4 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, n 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 5) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 4 0) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddY, n 0, q 2 0, q 3 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 4 1) : False := by
  use_bounds [h.regular.evenY, h.regular.num, h.regular.oddSize, h.regular.oddY, h.regular.scale, n 6, q 0 0, q 1 0, q 1 4, q 1 5, q 2 0, q 3 0, p 0 0, p 1 0, p 3 3, p 3 4]

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 4 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, gap h 3 2 0 0 2, n 6, n 7, q 0 5, q 1 0, q 1 2, q 2 0, q 3 0, p 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 4 3) : False := by
  use_bounds [h.regular.run, h.regular.scale, n 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_4_0 {r : Register} (h : Frame r (-1) true 0) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 6 0) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_4_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 4) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 6 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenX, h.regular.evenY, h.regular.oddDiff, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, n 5, q 1 0, q 1 1, q 1 2, q 1 3, q 1 4, q 1 5, q 2 6, q 3 0, p 0 0, p 3 0, p 3 1, p 3 4]

set_option maxHeartbeats 400000 in
private theorem cell_m10_4_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 4) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 6 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, n 0, q 1 0, q 2 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m10_4_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 4) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 6 3) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSize, h.regular.evenY, h.regular.num, h.regular.oddSector.1, h.regular.oddSize, h.regular.oddY, h.regular.scale, n 5, q 1 0, q 1 1, q 1 2, q 1 3, q 1 4, q 2 4, q 2 5, q 3 0, p 0 0, p 0 1, p 0 6, p 3 0, p 3 1, p 3 4]

private theorem case_m10 {r : Register} (h : Frame r (-1) true 0) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true i.val).contains r true 0) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r true 0) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m10_0_0 h q p
    · exact cell_m10_0_1 h q p n
    · exact cell_m10_0_2 h q p
    · exact cell_m10_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m10_1_0 h q p n
    · exact cell_m10_1_1 h q n
    · exact cell_m10_1_2 h q n
    · exact cell_m10_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m10_2_0 h q p
    · exact cell_m10_2_1 h q p n
    · exact cell_m10_2_2 h q n
    · exact cell_m10_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m10_3_0 h q p n
    · exact cell_m10_3_1 h q p n
    · exact cell_m10_3_2 h q p n
    · exact cell_m10_3_3 h q n

private theorem std_m10 {r : Register} (h : Frame r (-1) true 0)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r true 0) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r true 0) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 6).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_m10_4_0 h p n
  · exact cell_m10_4_1 h q p n
  · exact cell_m10_4_2 h q p n
  · exact cell_m10_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 5) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, q 0 0, q 1 0, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 4 1) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 0, q 1 0, q 2 0, q 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 4 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, h.regular.scaleParity, n 0, q 0 0, q 1 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 5) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, q 0 0, q 1 0, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 4 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (n : No r (-1) true 1 4 1) : False := by
  use_bounds [h.regular.run, h.regular.scale, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (n : No r (-1) true 1 4 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 6, q 0 0, q 1 0, q 2 5]

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 4 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.run, n 0, q 1 0, p 0 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 5) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 5) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (n : No r (-1) true 1 4 2) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 5) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 4 0) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, n 0, q 2 0, q 3 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 4 1) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 6, q 0 0, q 1 5, q 2 0, p 1 0, p 3 4]

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 4 2) : False := by
  use_bounds [h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, gap h 3 2 0 0 2, n 6, n 7, q 0 5, q 1 4, q 2 0, q 3 0, p 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 4 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 0, q 0 0, q 1 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_4_0 {r : Register} (h : Frame r (-1) true 1) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 6 0) : False := by
  use_bounds [h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_4_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 4) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 6 1) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 0, n 5, q 1 0, q 1 1, q 1 2, q 1 3, q 1 4, q 1 5, q 2 6, q 3 0, p 0 0, p 1 0, p 2 0, p 3 0, p 3 2, p 3 3, p 3 4]

set_option maxHeartbeats 400000 in
private theorem cell_m11_4_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 4) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 6 2) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 0, q 1 0, q 2 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m11_4_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 4) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 6 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenNumParity, h.regular.evenSector.1, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddParity, h.regular.oddSector.1, h.regular.oddSector.2, h.regular.oddSize, n 5, q 0 0, q 1 0, q 2 5, p 0 6, p 3 4]

private theorem case_m11 {r : Register} (h : Frame r (-1) true 1) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true i.val).contains r true 1) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r true 1) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m11_0_0 h q p
    · exact cell_m11_0_1 h q n
    · exact cell_m11_0_2 h q n
    · exact cell_m11_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m11_1_0 h q p n
    · exact cell_m11_1_1 h q n
    · exact cell_m11_1_2 h q n
    · exact cell_m11_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m11_2_0 h q p
    · exact cell_m11_2_1 h q p
    · exact cell_m11_2_2 h q n
    · exact cell_m11_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m11_3_0 h q p n
    · exact cell_m11_3_1 h q p n
    · exact cell_m11_3_2 h q p n
    · exact cell_m11_3_3 h q p n

private theorem std_m11 {r : Register} (h : Frame r (-1) true 1)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r true 1) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r true 1) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 6).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_m11_4_0 h p n
  · exact cell_m11_4_1 h q p n
  · exact cell_m11_4_2 h q p n
  · exact cell_m11_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 5) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, q 0 0, q 1 0, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, q 2 0, p 1 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 4 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, q 0 0, q 1 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 5) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, q 0 0, q 1 0, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, n 0, q 1 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (n : No r (-1) true 2 4 1) : False := by
  use_bounds [h.regular.run, h.regular.scale, n 0, q 1 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 2) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, h.regular.run, n 6, q 0 0, q 1 0, q 2 4, q 2 5, p 0 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 3) : False := by
  use_bounds [h.regular.evenDenParity, h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.run, n 0, q 3 0, p 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 5) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, n 0, q 1 0, q 2 0, q 3 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (n : No r (-1) true 2 4 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, n 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 5) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, n 0, q 2 0, q 3 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 1) : False := by
  use_bounds [h.regular.den, h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, n 6, q 1 4, q 1 5, q 2 0, q 3 0, p 0 0, p 3 4]

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (n : No r (-1) true 2 4 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.oddDiff, h.regular.oddSector.2, n 6, q 1 0, q 2 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSize, n 0, q 0 0, q 1 0, q 2 0, p 3 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_4_0 {r : Register} (h : Frame r (-1) true 2) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 6 0) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_4_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 4) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 6 1) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 5, q 1 0, q 1 1, q 1 2, q 1 3, q 1 4, q 1 5, q 2 4, q 2 5, q 3 0, p 0 0, p 1 0, p 2 0, p 3 0, p 3 1, p 3 2, p 3 3, p 3 4]

set_option maxHeartbeats 400000 in
private theorem cell_m12_4_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 4) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 6 2) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 0, q 1 0, q 2 0, p 0 0]

set_option maxHeartbeats 400000 in
private theorem cell_m12_4_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 4) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 6 3) : False := by
  use_bounds [h.regular.evenDiff, h.regular.evenSector.2, h.regular.evenSize, h.regular.evenX, h.regular.oddDiff, h.regular.oddSector.2, h.regular.oddSize, n 5, q 0 0, q 1 0, p 3 4]

private theorem case_m12 {r : Register} (h : Frame r (-1) true 2) (i : Fin 4)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true i.val).contains r true 2) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r true 2) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m12_0_0 h q p
    · exact cell_m12_0_1 h q p n
    · exact cell_m12_0_2 h q n
    · exact cell_m12_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m12_1_0 h q p n
    · exact cell_m12_1_1 h q n
    · exact cell_m12_1_2 h q p n
    · exact cell_m12_1_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m12_2_0 h q p
    · exact cell_m12_2_1 h q p n
    · exact cell_m12_2_2 h q n
    · exact cell_m12_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m12_3_0 h q p n
    · exact cell_m12_3_1 h q p n
    · exact cell_m12_3_2 h q n
    · exact cell_m12_3_3 h q p n

private theorem std_m12 {r : Register} (h : Frame r (-1) true 2)
    (hc : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 4).contains r true 2) (h5 : (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 5).contains r true 2) :
    (shape r true (-1) (decide (orientation true (-1) ≠ 1)) true 6).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_m12_4_0 h p n
  · exact cell_m12_4_1 h q p n
  · exact cell_m12_4_2 h q p n
  · exact cell_m12_4_3 h q p n

/-- **The elongated L entry of sign `+` against the translated slot** at a `1` exit, in register
coordinates. -/
theorem arith : Arith true true := by
  intro r prev par sec h sign m lat
  rcases sign with rfl|rfl <;> cases par <;> fin_cases sec
  · exact ⟨fun i hc h5 => case_p00 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_p00 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_p01 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_p01 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_p02 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_p02 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_p10 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_p10 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_p11 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_p11 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_p12 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_p12 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_m00 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_m00 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_m01 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_m01 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_m02 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_m02 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_m10 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_m10 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_m11 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_m11 ⟨h,m,lat⟩ hc h5⟩
  · exact ⟨fun i hc h5 => case_m12 ⟨h,m,lat⟩ i hc h5, fun hc h5 => std_m12 ⟨h,m,lat⟩ hc h5⟩

end FLatticePaper.Tiles.LAltTestsOnePlus
