import FLatticePaper.Tiles.LOpp2Frame
import Mathlib.Tactic.ClearExcept

/-! The register contradictions for the pieces of the short L entry of sign `-` at a `2` exit: a piece and the opposite
full copy against a face of each of the two sub-copies (generated from the integer-set cuts). -/

namespace FLatticePaper.Tiles.LOpp2TestsMinus

open FLatticePaper.Farey CorrectedRegisterDiagram CorrectedLevelTests LOpp2Frame Lean

private abbrev Yes (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) :=
  ∀ j, (shape r false prev (decide (orientation false prev ≠ 1)) false i).bounds r par sec j true
private abbrev No (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) (i : ℕ) (j : Fin 4) :=
  (shape r false prev (decide (orientation false prev ≠ 1)) false i).bounds r par sec j false

private structure Frame (r : Register) (prev : ℤ) (par : Bool) (sec : Fin 3) : Prop where
  regular : Regular r false sec
  multiple : r.M ∣ r.S
  lattice : ∀ i : Fin 7, (shape r false prev (decide (orientation false prev ≠ 1)) false i.val).lattice r (orientation false prev) par sec

private abbrev gap {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r prev par sec)
    (i : Fin 7) (j : Fin 4) (l t k : ℤ) :=
  Shape.gap (h.lattice i) (show 0≤r.M by have := h.regular.scale; omega) h.multiple j l t k

set_option hygiene false in

private theorem valid {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r prev par sec)
    (sign : prev=1 ∨ prev= -1) (i : Fin 7) (j : Fin 4) : ((shape r false prev (decide (orientation false prev ≠ 1)) false i.val).line r par sec j).valid := by
  have p := h.regular.oddSize
  have q := h.regular.evenSize
  have n := h.regular.num
  have d := h.regular.den
  have s := h.regular.run
  have m := h.regular.scale
  rcases sign with rfl|rfl <;> fin_cases i <;> fin_cases j
  all_goals norm_num [shape,LSlotFrame.shape,corrected,orientation,Shape.line,Shape.probe,Probe.line,Line.valid] at p q s m ⊢ <;> omega

set_option maxHeartbeats 400000 in
local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [shape,LSlotFrame.shape,corrected,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement, oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,mulI] at x; exact x))

set_option hygiene false in
local macro "close_case" : tactic =>
  `(tactic| (all_goals first | omega | (rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;> rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;> omega)))

private theorem fact0 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact1 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact2 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact3 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact4 {r : Register} (b0 : Frame r 1 false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact5 {r : Register} (b0 : No r 1 false 0 5 0) :
    r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact6 {r : Register} (b0 : No r 1 false 0 6 0) :
    r.Y - r.M + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact7 {r : Register} (b0 : Yes r 1 false 0 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact8 {r : Register} (b0 : Yes r 1 false 0 0) :
    1 - r.T - r.S + r.M ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact9 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.X ≤ r.S + r.n + (1 - r.T - r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact10 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.X ≤ r.S + r.T + 4 + r.n + (-r.T + -r.S) := by
  normalize_fact b0 3 0

private theorem fact11 {r : Register} (b0 : Frame r 1 false 0) :
    4 ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddX

private theorem fact12 {r : Register} (b0 : Frame r 1 false 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact13 {r : Register} (b0 : No r 1 false 0 6 1) :
    r.M < r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0

private theorem fact14 {r : Register} (b0 : Frame r 1 false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact15 {r : Register} (b0 : No r 1 false 0 6 2) :
    r.X < -r.T + -r.S + (r.S + r.T - r.M) := by
  normalize_fact b0 0

private theorem fact16 {r : Register} (b0 : Frame r 1 false 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact17 {r : Register} (b0 : Frame r 1 false 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact18 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact19 {r : Register} (b0 : No r 1 false 0 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (-1 + (r.M + r.M)) + 2 * r.n) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact20 {r : Register} (b0 : Frame r 1 false 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact21 {r : Register} (b0 : Frame r 1 false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact22 {r : Register} (b0 : Frame r 1 false 0) :
    2 * (r.S + r.T) < r.Y + 1 + 2 * r.n ∨ r.Y + 1 + 2 * r.n < 2 * (r.S + r.T) ∨ r.X - (-r.T + -r.S) + (-r.d + -r.n) ≤ 1 ∨ r.M ≤ r.X - (-r.T + -r.S) + (-r.d + -r.n) - 1 := by
  normalize_fact gap b0 4 1 0 0 0

private theorem fact23 {r : Register} (b0 : No r 1 false 0 5 1) :
    2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) + 2 * r.n ∨ r.X - (-r.T + -r.S + r.M) + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact24 {r : Register} (b0 : No r 1 false 0 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M)) + 2 * r.n) < 1 ∨ r.S + r.T - r.M < 1 - (r.X - (-r.T + -r.S + r.M) + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact25 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.Y + 1 + 2 * r.n ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact26 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.Y + 1 + 2 * r.n < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) + (-r.d + -r.n) := by
  normalize_fact b0 1 3

private theorem fact27 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.Y + 1 + 2 * r.n < 1 + 2 * (r.S + r.T) ∨ 1 - (r.X - (-r.T + -r.S) + (-r.d + -r.n)) + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact28 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.X - (-r.T + -r.S) < 4 + (r.S + r.T) + r.n ∨ 4 * (2 * (r.S + r.T)) + 1 ≤ r.Y + 1 + (r.d + r.n) := by
  normalize_fact b0 3 1

private theorem fact29 {r : Register} (b0 : Frame r 1 false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact30 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.Y - (2 * (r.S + r.T) - 1) + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact31 {r : Register} (b0 : Yes r 1 false 0 4) :
    -4 ≤ r.Y + 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact32 {r : Register} (b0 : No r 1 false 0 6 3) :
    r.M + r.n < r.X - (-r.T + -r.S + (r.S + r.T - r.M)) := by
  normalize_fact b0 0

private theorem fact33 {r : Register} (b0 : Yes r 1 false 0 4) :
    -r.T ≤ r.X + 4 + r.S := by
  normalize_fact b0 2 0

private theorem fact34 {r : Register} (b0 : No r 1 false 0 5 2) :
    r.X ≤ 4 + (-r.T + -r.S + r.M) := by
  normalize_fact b0 0

private theorem fact35 {r : Register} (b0 : No r 1 false 0 5 2) :
    r.X - (-r.T + -r.S + r.M) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) := by
  normalize_fact b0 6

private theorem fact36 {r : Register} (b0 : Frame r 1 false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact37 {r : Register} (b0 : No r 1 false 0 5 3) :
    r.S + r.T - r.M - (r.X - (-r.T + -r.S + r.M) + -r.n) < -1 ∨ r.M - (2 * (r.S + r.T) - r.M) < 1 - (r.Y - (-1 + (r.M + r.M)) + (r.d + r.n)) := by
  normalize_fact b0 4

private theorem fact38 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.X - (-r.T + -r.S) < 3 + (r.S + r.T) + r.n ∨ 3 * (2 * (r.S + r.T)) + 1 ≤ r.Y + 1 + (r.d + r.n) := by
  normalize_fact b0 3 2

private theorem fact39 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.X - (-r.T + -r.S) < 2 + (r.S + r.T) + r.n ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y + 1 + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact40 {r : Register} (b0 : No r 1 false 0 5 3) :
    r.S + r.T ≤ 4 + (r.X - (-r.T + -r.S + r.M) + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact41 {r : Register} (b0 : Yes r 1 false 0 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact42 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.M + 1 ≤ r.X + 4 + 1 + r.T := by
  normalize_fact b0 2 0

private theorem fact43 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.X ≤ r.T + 4 + r.n + (r.M + 1 - r.T - 1) := by
  normalize_fact b0 3 0

private theorem fact44 {r : Register} (b0 : Frame r 1 false 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact45 {r : Register} (b0 : Yes r 1 false 0 2) :
    -4 ≤ r.Y - (2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact46 {r : Register} (b0 : Yes r 1 false 0 2) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact47 {r : Register} (b0 : No r 1 false 0 5 0) :
    r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T - r.M) < r.X - (-r.T + -r.S + r.M) + r.d := by
  normalize_fact b0 7

private theorem fact48 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact49 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.X - (-r.T + -r.S) < 1 + (r.S + r.T) + r.n ∨ 2 * (r.S + r.T) + 1 ≤ r.Y + 1 + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact50 {r : Register} (b0 : Yes r 1 false 0 2) :
    -1 < r.Y - (2 * r.T + r.M) + (r.d - r.n) ∨ 1 ≤ r.d + (r.T - r.M) + r.X := by
  normalize_fact b0 0 4

private theorem fact51 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.Y - (2 * r.T + r.M) + 2 * r.n ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact52 {r : Register} (b0 : No r 1 false 0 5 3) :
    r.S + r.T - r.M + r.n < r.X - (-r.T + -r.S + r.M) ∨ r.Y - (-1 + (r.M + r.M)) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact53 {r : Register} (b0 : Frame r 1 false 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact54 {r : Register} (b0 : Yes r 1 false 0 3) :
    -4 ≤ r.Y - (r.M + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact55 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact56 {r : Register} (b0 : Frame r 1 false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact57 {r : Register} (b0 : Frame r 1 false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact58 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact59 {r : Register} (b0 : Frame r 1 false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact60 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact61 {r : Register} (b0 : Frame r 1 false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact62 {r : Register} (b0 : Frame r 1 false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact63 {r : Register} (b0 : No r 1 false 1 6 0) :
    r.Y - r.M + 2 * r.n < 0 := by
  normalize_fact b0 0

private theorem fact64 {r : Register} (b0 : Yes r 1 false 1 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact65 {r : Register} (b0 : Yes r 1 false 1 0) :
    1 - r.T - r.S + r.M ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact66 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.X ≤ r.S + r.n + (1 - r.T - r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact67 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.X ≤ r.S + r.T + 4 + r.n + (-r.T + -r.S) := by
  normalize_fact b0 3 0

private theorem fact68 {r : Register} (b0 : Frame r 1 false 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact69 {r : Register} (b0 : No r 1 false 1 5 0) :
    r.Y - (-1 + (r.M + r.M)) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact70 {r : Register} (b0 : No r 1 false 1 6 2) :
    r.X < -r.T + -r.S + (r.S + r.T - r.M) := by
  normalize_fact b0 0

private theorem fact71 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact72 {r : Register} (b0 : Frame r 1 false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact73 {r : Register} (b0 : Frame r 1 false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact74 {r : Register} (b0 : No r 1 false 1 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (-1 + (r.M + r.M)) + (r.d - r.n)) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact75 {r : Register} (b0 : No r 1 false 1 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M)) + (r.d - r.n)) < -1 ∨ r.M - (r.S + r.T) < 1 - (r.X - (-r.T + -r.S + r.M) + r.d) := by
  normalize_fact b0 4

private theorem fact76 {r : Register} (b0 : No r 1 false 1 5 1) :
    2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) ∨ r.X - (-r.T + -r.S + r.M) + r.d < 1 := by
  normalize_fact b0 5

private theorem fact77 {r : Register} (b0 : No r 1 false 1 6 1) :
    r.M < r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0

private theorem fact78 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.Y + 1 + (r.d - r.n) < 3 + 2 * (r.S + r.T) ∨ 3 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 1 2

private theorem fact79 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.Y + 1 + (r.d - r.n) < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 1 3

private theorem fact80 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.Y + 1 + (r.d - r.n) < 1 + 2 * (r.S + r.T) ∨ 1 - (r.X - (-r.T + -r.S) + r.d) + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact81 {r : Register} (b0 : Frame r 1 false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact82 {r : Register} (b0 : No r 1 false 1 6 3) :
    r.M + r.n < r.X - (-r.T + -r.S + (r.S + r.T - r.M)) := by
  normalize_fact b0 0

private theorem fact83 {r : Register} (b0 : No r 1 false 1 5 2) :
    r.X ≤ 4 + (-r.T + -r.S + r.M) := by
  normalize_fact b0 0

private theorem fact84 {r : Register} (b0 : No r 1 false 1 5 2) :
    r.X - (-r.T + -r.S + r.M) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) := by
  normalize_fact b0 6

private theorem fact85 {r : Register} (b0 : No r 1 false 1 5 3) :
    r.S + r.T ≤ 4 + (r.X - (-r.T + -r.S + r.M) + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact86 {r : Register} (b0 : No r 1 false 1 5 3) :
    r.S + r.T - r.M - (r.X - (-r.T + -r.S + r.M) + -r.n) < -1 ∨ r.M - (2 * (r.S + r.T) - r.M) < 1 - (r.Y - (-1 + (r.M + r.M)) + (r.d + r.n)) := by
  normalize_fact b0 4

private theorem fact87 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.X - (-r.T + -r.S) < 2 + (r.S + r.T) + r.n ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y + 1 + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact88 {r : Register} (b0 : Yes r 1 false 1 4) :
    -r.T ≤ r.X + 4 + r.S := by
  normalize_fact b0 2 0

private theorem fact89 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.X - (-r.T + -r.S) < 3 + (r.S + r.T) + r.n ∨ 3 * (2 * (r.S + r.T)) + 1 ≤ r.Y + 1 + (r.d + r.n) := by
  normalize_fact b0 3 2

private theorem fact90 {r : Register} (b0 : Yes r 1 false 1 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact91 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.Y + 1 + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact92 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.M + 1 ≤ r.X + 4 + 1 + r.T := by
  normalize_fact b0 2 0

private theorem fact93 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.X ≤ r.T + 4 + r.n + (r.M + 1 - r.T - 1) := by
  normalize_fact b0 3 0

private theorem fact94 {r : Register} (b0 : Yes r 1 false 1 2) :
    -4 ≤ r.Y - (2 * r.T + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact95 {r : Register} (b0 : No r 1 false 1 5 0) :
    r.Y - (-1 + (r.M + r.M)) + 2 * r.n < 1 ∨ r.S + r.T - r.M < r.X - (-r.T + -r.S + r.M) + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact96 {r : Register} (b0 : Yes r 1 false 1 2) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact97 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.X - (-r.T + -r.S) < 1 + (r.S + r.T) + r.n ∨ 2 * (r.S + r.T) + 1 ≤ r.Y + 1 + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact98 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact99 {r : Register} (b0 : Frame r 1 false 1) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact100 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.Y - (2 * r.T + r.M) + (r.d - r.n) < 2 * r.S - r.M ∨ r.X - 1 + r.d ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact101 {r : Register} (b0 : Yes r 1 false 1 4) :
    -4 ≤ r.Y + 1 + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact102 {r : Register} (b0 : No r 1 false 1 5 3) :
    r.S + r.T - r.M + r.n < r.X - (-r.T + -r.S + r.M) ∨ r.Y - (-1 + (r.M + r.M)) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact103 {r : Register} (b0 : Yes r 1 false 1 2) :
    0 < r.Y - (2 * r.T + r.M) + 2 * r.n ∨ r.n + r.d + (1 - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact104 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact105 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact106 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact107 {r : Register} (b0 : Frame r 1 false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact108 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact109 {r : Register} (b0 : No r 1 false 2 6 0) :
    r.Y - r.M + 2 * r.n < 0 := by
  normalize_fact b0 0

private theorem fact110 {r : Register} (b0 : Yes r 1 false 2 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact111 {r : Register} (b0 : Yes r 1 false 2 0) :
    1 - r.T - r.S + r.M ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact112 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.X ≤ r.S + r.n + (1 - r.T - r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact113 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.Y + 1 + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact114 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.X ≤ r.S + r.T + 4 + r.n + (-r.T + -r.S) := by
  normalize_fact b0 3 0

private theorem fact115 {r : Register} (b0 : Frame r 1 false 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact116 {r : Register} (b0 : Frame r 1 false 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact117 {r : Register} (b0 : No r 1 false 2 5 0) :
    r.Y - (-1 + (r.M + r.M)) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact118 {r : Register} (b0 : No r 1 false 2 6 1) :
    r.M < r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0

private theorem fact119 {r : Register} (b0 : Frame r 1 false 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact120 {r : Register} (b0 : No r 1 false 2 6 2) :
    r.X < -r.T + -r.S + (r.S + r.T - r.M) := by
  normalize_fact b0 0

private theorem fact121 {r : Register} (b0 : Frame r 1 false 2) :
    4 ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddX

private theorem fact122 {r : Register} (b0 : Frame r 1 false 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact123 {r : Register} (b0 : Frame r 1 false 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact124 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact125 {r : Register} (b0 : No r 1 false 2 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M)) + (r.d - r.n)) < -1 ∨ r.M - (r.S + r.T) < 1 - (r.X - (-r.T + -r.S + r.M) + r.d) := by
  normalize_fact b0 4

private theorem fact126 {r : Register} (b0 : No r 1 false 2 5 1) :
    2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) ∨ r.X - (-r.T + -r.S + r.M) + r.d < 1 := by
  normalize_fact b0 5

private theorem fact127 {r : Register} (b0 : Yes r 1 false 2 4) :
    -4 ≤ r.Y + 1 + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact128 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.Y + 1 + (r.d - r.n) < 4 + 2 * (r.S + r.T) ∨ 4 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 1 1

private theorem fact129 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.Y + 1 + (r.d - r.n) < 3 + 2 * (r.S + r.T) ∨ 3 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 1 2

private theorem fact130 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.Y + 1 + (r.d - r.n) < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) + r.d := by
  normalize_fact b0 1 3

private theorem fact131 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.Y + 1 + (r.d - r.n) < 1 + 2 * (r.S + r.T) ∨ 1 - (r.X - (-r.T + -r.S) + r.d) + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact132 {r : Register} (b0 : Frame r 1 false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact133 {r : Register} (b0 : No r 1 false 2 6 3) :
    r.M + r.n < r.X - (-r.T + -r.S + (r.S + r.T - r.M)) := by
  normalize_fact b0 0

private theorem fact134 {r : Register} (b0 : Frame r 1 false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact135 {r : Register} (b0 : No r 1 false 2 5 2) :
    r.X ≤ 4 + (-r.T + -r.S + r.M) := by
  normalize_fact b0 0

private theorem fact136 {r : Register} (b0 : No r 1 false 2 5 2) :
    r.X - (-r.T + -r.S + r.M) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) := by
  normalize_fact b0 6

private theorem fact137 {r : Register} (b0 : No r 1 false 2 5 3) :
    r.S + r.T - r.M - (r.X - (-r.T + -r.S + r.M) + -r.n) < -1 ∨ r.M - (2 * (r.S + r.T) - r.M) < 1 - (r.Y - (-1 + (r.M + r.M)) + (r.d + r.n)) := by
  normalize_fact b0 4

private theorem fact138 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.X - (-r.T + -r.S) < 2 + (r.S + r.T) + r.n ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y + 1 + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact139 {r : Register} (b0 : No r 1 false 2 5 3) :
    r.S + r.T ≤ 4 + (r.X - (-r.T + -r.S + r.M) + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact140 {r : Register} (b0 : Yes r 1 false 2 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact141 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.M + 1 ≤ r.X + 4 + 1 + r.T := by
  normalize_fact b0 2 0

private theorem fact142 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.X ≤ r.T + 4 + r.n + (r.M + 1 - r.T - 1) := by
  normalize_fact b0 3 0

private theorem fact143 {r : Register} (b0 : Frame r 1 false 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact144 {r : Register} (b0 : Yes r 1 false 2 2) :
    -4 ≤ r.Y - (2 * r.T + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact145 {r : Register} (b0 : Yes r 1 false 2 2) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact146 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.X - (-r.T + -r.S) < 1 + (r.S + r.T) + r.n ∨ 2 * (r.S + r.T) + 1 ≤ r.Y + 1 + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact147 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.Y - (2 * r.T + r.M) + (r.d - r.n) < 2 * r.S - r.M ∨ r.X - 1 + r.d ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact148 {r : Register} (b0 : No r 1 false 2 5 3) :
    r.S + r.T - r.M + r.n < r.X - (-r.T + -r.S + r.M) ∨ r.Y - (-1 + (r.M + r.M)) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact149 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact150 {r : Register} (b0 : Yes r 1 false 2 4) :
    -r.T ≤ r.X + 4 + r.S := by
  normalize_fact b0 2 0

private theorem fact151 {r : Register} (b0 : Yes r 1 false 2 2) :
    -4 < r.Y - (2 * r.T + r.M) + 2 * r.n ∨ r.n + r.d + (1 - r.X) ≤ -(4 * (r.M - r.T)) := by
  normalize_fact b0 0 1

private theorem fact152 {r : Register} (b0 : Yes r 1 false 2 3) :
    -4 ≤ r.Y - (r.M + 1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact153 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact154 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact155 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact156 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact157 {r : Register} (b0 : No r 1 true 0 6 0) :
    r.Y - r.M + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact158 {r : Register} (b0 : Yes r 1 true 0 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact159 {r : Register} (b0 : Yes r 1 true 0 0) :
    0 ≤ r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact160 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.X - (1 - r.T - r.S + r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact161 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.X - (-r.T + -r.S) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact162 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact163 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact164 {r : Register} (b0 : No r 1 true 0 5 0) :
    r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact165 {r : Register} (b0 : No r 1 true 0 6 1) :
    r.M < r.Y - r.M := by
  normalize_fact b0 0

private theorem fact166 {r : Register} (b0 : Frame r 1 true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact167 {r : Register} (b0 : No r 1 true 0 6 2) :
    r.X - (-r.T + -r.S + (r.S + r.T - r.M)) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact168 {r : Register} (b0 : Frame r 1 true 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact169 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact170 {r : Register} (b0 : Frame r 1 true 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact171 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact172 {r : Register} (b0 : Frame r 1 true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact173 {r : Register} (b0 : Frame r 1 true 0) :
    0 < r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) ∨ r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) < 0 ∨ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.d := by
  normalize_fact gap b0 0 2 0 0 0

private theorem fact174 {r : Register} (b0 : Frame r 1 true 0) :
    2 * (r.S + r.T) < r.Y + 1 ∨ r.Y + 1 < 2 * (r.S + r.T) ∨ r.X ≤ 1 + (-r.T + -r.S) ∨ r.M ≤ r.X - (-r.T + -r.S) - 1 := by
  normalize_fact gap b0 4 1 0 0 0

private theorem fact175 {r : Register} (b0 : No r 1 true 0 5 1) :
    2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) ∨ r.X - (-r.T + -r.S + r.M) < 1 := by
  normalize_fact b0 5

private theorem fact176 {r : Register} (b0 : No r 1 true 0 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M))) < 1 ∨ r.S + r.T - r.M < 1 - (r.X - (-r.T + -r.S + r.M)) := by
  normalize_fact b0 6

private theorem fact177 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.Y ≤ r.M + (2 * (r.S + r.T) - 1) := by
  normalize_fact b0 1 0

private theorem fact178 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.Y + 1 ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact179 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.Y + 1 < 4 + 2 * (r.S + r.T) ∨ 4 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) := by
  normalize_fact b0 1 1

private theorem fact180 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.Y + 1 < 3 + 2 * (r.S + r.T) ∨ 3 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) := by
  normalize_fact b0 1 2

private theorem fact181 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.Y + 1 < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) := by
  normalize_fact b0 1 3

private theorem fact182 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.Y + 1 < 1 + 2 * (r.S + r.T) ∨ 1 - (r.X - (-r.T + -r.S)) + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact183 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.X - (-r.T + -r.S) + r.n < 1 + (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.Y + 1 + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact184 {r : Register} (b0 : Frame r 1 true 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact185 {r : Register} (b0 : No r 1 true 0 6 3) :
    r.M < r.X - (-r.T + -r.S + (r.S + r.T - r.M)) + r.n := by
  normalize_fact b0 0

private theorem fact186 {r : Register} (b0 : Yes r 1 true 0 4) :
    -4 ≤ r.Y + 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact187 {r : Register} (b0 : Frame r 1 true 0) :
    0 < r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) ∨ r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) < 0 ∨ r.X - (1 - r.T - r.S + r.M) + r.d ≤ 0 ∨ r.M ≤ r.X - (1 - r.T - r.S + r.M) + r.d := by
  normalize_fact gap b0 0 0 0 0 0

private theorem fact188 {r : Register} (b0 : No r 1 true 0 5 2) :
    r.X - (-r.T + -r.S + r.M) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact189 {r : Register} (b0 : No r 1 true 0 5 2) :
    r.X - (-r.T + -r.S + r.M) + (r.d + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T) - r.M - r.M) < r.Y - (-1 + (r.M + r.M)) + 2 * r.d := by
  normalize_fact b0 7

private theorem fact190 {r : Register} (b0 : Frame r 1 true 0) :
    4 ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddX

private theorem fact191 {r : Register} (b0 : No r 1 true 0 5 3) :
    r.S + r.T - r.M < r.X - (-r.T + -r.S + r.M) + r.n ∨ r.Y - (-1 + (r.M + r.M)) + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact192 {r : Register} (b0 : Frame r 1 true 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact193 {r : Register} (b0 : No r 1 true 0 5 3) :
    r.S + r.T ≤ 4 + (r.X - (-r.T + -r.S + r.M) + r.n) + r.M := by
  normalize_fact b0 0

private theorem fact194 {r : Register} (b0 : Yes r 1 true 0 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact195 {r : Register} (b0 : Yes r 1 true 0 1) :
    -4 ≤ r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact196 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.X - (r.M + 1 - r.T - 1) + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact197 {r : Register} (b0 : Frame r 1 true 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact198 {r : Register} (b0 : Frame r 1 true 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact199 {r : Register} (b0 : Yes r 1 true 0 2) :
    -4 ≤ r.Y - (2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact200 {r : Register} (b0 : Yes r 1 true 0 2) :
    0 ≤ r.X - 1 + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact201 {r : Register} (b0 : Yes r 1 true 0 2) :
    r.Y - (2 * r.T + r.M) < 3 + (2 * r.S - r.M) ∨ 3 * (r.M - r.T) + r.X ≤ 1 := by
  normalize_fact b0 1 2

private theorem fact202 {r : Register} (b0 : Yes r 1 true 0 2) :
    r.Y - (2 * r.T + r.M) < 1 + (2 * r.S - r.M) ∨ r.X ≤ r.T - r.M + 1 := by
  normalize_fact b0 1 4

private theorem fact203 {r : Register} (b0 : Yes r 1 true 0 2) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact204 {r : Register} (b0 : Yes r 1 true 0 4) :
    -4 ≤ r.X - (-r.T + -r.S) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact205 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.X - (-r.T + -r.S) + r.n < 4 + (r.S + r.T) ∨ 4 * (2 * (r.S + r.T)) + 1 ≤ r.Y + 1 + (-r.d - r.n) := by
  normalize_fact b0 3 1

private theorem fact206 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.X - (-r.T + -r.S) + r.n < 3 + (r.S + r.T) ∨ 3 * (2 * (r.S + r.T)) + 1 ≤ r.Y + 1 + (-r.d - r.n) := by
  normalize_fact b0 3 2

private theorem fact207 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.X - (-r.T + -r.S) + r.n < 2 + (r.S + r.T) ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y + 1 + (-r.d - r.n) := by
  normalize_fact b0 3 3

private theorem fact208 {r : Register} (b0 : Frame r 1 true 0) :
    r.M < r.X - (-r.T + -r.S + (r.S + r.T - r.M)) + r.n ∨ r.X - (-r.T + -r.S + (r.S + r.T - r.M)) + r.n < r.M ∨ r.Y - r.M + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y - r.M + (-r.d - r.n) := by
  normalize_fact gap b0 6 3 0 0 0

private theorem fact209 {r : Register} (b0 : No r 1 true 0 5 3) :
    r.S + r.T - r.M - (r.X - (-r.T + -r.S + r.M) + r.n) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < 1 - (r.Y - (-1 + (r.M + r.M)) + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact210 {r : Register} (b0 : Yes r 1 true 0 3) :
    -4 ≤ r.Y - (r.M + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact211 {r : Register} (b0 : Yes r 1 true 0 3) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact212 {r : Register} (b0 : Yes r 1 true 0 3) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact213 {r : Register} (b0 : Frame r 1 true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact214 {r : Register} (b0 : Frame r 1 true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact215 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact216 {r : Register} (b0 : Frame r 1 true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact217 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact218 {r : Register} (b0 : Frame r 1 true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact219 {r : Register} (b0 : No r 1 true 1 6 0) :
    r.Y - r.M + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact220 {r : Register} (b0 : Yes r 1 true 1 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact221 {r : Register} (b0 : Yes r 1 true 1 0) :
    0 ≤ r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact222 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.X - (1 - r.T - r.S + r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact223 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.X - (-r.T + -r.S) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact224 {r : Register} (b0 : Frame r 1 true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact225 {r : Register} (b0 : Frame r 1 true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact226 {r : Register} (b0 : No r 1 true 1 5 0) :
    r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact227 {r : Register} (b0 : No r 1 true 1 6 1) :
    r.M < r.Y - r.M := by
  normalize_fact b0 0

private theorem fact228 {r : Register} (b0 : Frame r 1 true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact229 {r : Register} (b0 : No r 1 true 1 6 2) :
    r.X - (-r.T + -r.S + (r.S + r.T - r.M)) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact230 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.Y ≤ r.M + (2 * (r.S + r.T) - 1) := by
  normalize_fact b0 1 0

private theorem fact231 {r : Register} (b0 : Frame r 1 true 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact232 {r : Register} (b0 : No r 1 true 1 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (-1 + (r.M + r.M))) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact233 {r : Register} (b0 : Frame r 1 true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact234 {r : Register} (b0 : Frame r 1 true 1) :
    0 < r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) ∨ r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) < 0 ∨ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - (2 * (r.S + r.T) - 1) + 2 * r.d := by
  normalize_fact gap b0 0 2 0 0 0

private theorem fact235 {r : Register} (b0 : Frame r 1 true 1) :
    2 * (r.S + r.T) < r.Y + 1 ∨ r.Y + 1 < 2 * (r.S + r.T) ∨ r.X ≤ 1 + (-r.T + -r.S) ∨ r.M ≤ r.X - (-r.T + -r.S) - 1 := by
  normalize_fact gap b0 4 1 0 0 0

private theorem fact236 {r : Register} (b0 : No r 1 true 1 5 1) :
    2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) ∨ r.X - (-r.T + -r.S + r.M) < 1 := by
  normalize_fact b0 5

private theorem fact237 {r : Register} (b0 : No r 1 true 1 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M))) < 1 ∨ r.S + r.T - r.M < 1 - (r.X - (-r.T + -r.S + r.M)) := by
  normalize_fact b0 6

private theorem fact238 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.Y + 1 < 3 + 2 * (r.S + r.T) ∨ 3 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) := by
  normalize_fact b0 1 2

private theorem fact239 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.Y + 1 < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) := by
  normalize_fact b0 1 3

private theorem fact240 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.Y + 1 < 1 + 2 * (r.S + r.T) ∨ 1 - (r.X - (-r.T + -r.S)) + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact241 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.X - (-r.T + -r.S) + r.n < 1 + (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.Y + 1 + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact242 {r : Register} (b0 : No r 1 true 1 6 3) :
    r.M < r.X - (-r.T + -r.S + (r.S + r.T - r.M)) + r.n := by
  normalize_fact b0 0

private theorem fact243 {r : Register} (b0 : Frame r 1 true 1) :
    0 < r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) ∨ r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) < 0 ∨ r.X - (1 - r.T - r.S + r.M) + r.d ≤ 0 ∨ r.M ≤ r.X - (1 - r.T - r.S + r.M) + r.d := by
  normalize_fact gap b0 0 0 0 0 0

private theorem fact244 {r : Register} (b0 : No r 1 true 1 5 2) :
    r.X - (-r.T + -r.S + r.M) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact245 {r : Register} (b0 : No r 1 true 1 5 2) :
    r.X - (-r.T + -r.S + r.M) + (r.d + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T) - r.M - r.M) < r.Y - (-1 + (r.M + r.M)) + 2 * r.d := by
  normalize_fact b0 7

private theorem fact246 {r : Register} (b0 : No r 1 true 1 5 3) :
    r.S + r.T - r.M < r.X - (-r.T + -r.S + r.M) + r.n ∨ r.Y - (-1 + (r.M + r.M)) + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact247 {r : Register} (b0 : No r 1 true 1 5 3) :
    r.S + r.T ≤ 4 + (r.X - (-r.T + -r.S + r.M) + r.n) + r.M := by
  normalize_fact b0 0

private theorem fact248 {r : Register} (b0 : Yes r 1 true 1 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact249 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.Y + 1 ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact250 {r : Register} (b0 : Yes r 1 true 1 1) :
    -4 ≤ r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact251 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.X - (r.M + 1 - r.T - 1) + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact252 {r : Register} (b0 : Yes r 1 true 1 2) :
    -4 ≤ r.Y - (2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact253 {r : Register} (b0 : Yes r 1 true 1 2) :
    0 ≤ r.X - 1 + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact254 {r : Register} (b0 : Yes r 1 true 1 2) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact255 {r : Register} (b0 : Yes r 1 true 1 2) :
    r.Y - (2 * r.T + r.M) < 1 + (2 * r.S - r.M) ∨ r.X ≤ r.T - r.M + 1 := by
  normalize_fact b0 1 4

private theorem fact256 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.X - (-r.T + -r.S) + r.n < 2 + (r.S + r.T) ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y + 1 + (-r.d - r.n) := by
  normalize_fact b0 3 3

private theorem fact257 {r : Register} (b0 : Frame r 1 true 1) :
    0 < r.X - 1 + (r.d + -r.n) ∨ r.X - 1 + (r.d + -r.n) < 0 ∨ r.Y - (2 * r.T + r.M) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - (2 * r.T + r.M) + 2 * r.d := by
  normalize_fact gap b0 2 2 0 0 0

private theorem fact258 {r : Register} (b0 : Frame r 1 true 1) :
    r.M < r.X - (-r.T + -r.S + (r.S + r.T - r.M)) + r.n ∨ r.X - (-r.T + -r.S + (r.S + r.T - r.M)) + r.n < r.M ∨ r.Y - r.M + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y - r.M + (-r.d - r.n) := by
  normalize_fact gap b0 6 3 0 0 0

private theorem fact259 {r : Register} (b0 : No r 1 true 1 5 3) :
    r.S + r.T - r.M - (r.X - (-r.T + -r.S + r.M) + r.n) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < 1 - (r.Y - (-1 + (r.M + r.M)) + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact260 {r : Register} (b0 : Yes r 1 true 1 2) :
    -1 < r.Y - (2 * r.T + r.M) + (r.d - r.n) ∨ 1 ≤ r.d + (r.T - r.M) + r.X := by
  normalize_fact b0 0 4

private theorem fact261 {r : Register} (b0 : Yes r 1 true 1 3) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact262 {r : Register} (b0 : Yes r 1 true 1 3) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact263 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact264 {r : Register} (b0 : Frame r 1 true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact265 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact266 {r : Register} (b0 : No r 1 true 2 5 0) :
    r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact267 {r : Register} (b0 : No r 1 true 2 6 0) :
    r.Y - r.M + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact268 {r : Register} (b0 : Yes r 1 true 2 0) :
    0 ≤ r.Y - (2 * (r.S + r.T) - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact269 {r : Register} (b0 : Yes r 1 true 2 0) :
    0 ≤ r.X - (1 - r.T - r.S + r.M) + r.n := by
  normalize_fact b0 2 0

private theorem fact270 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact271 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact272 {r : Register} (b0 : No r 1 true 2 6 1) :
    r.M < r.Y - r.M := by
  normalize_fact b0 0

private theorem fact273 {r : Register} (b0 : Frame r 1 true 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact274 {r : Register} (b0 : Frame r 1 true 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact275 {r : Register} (b0 : Frame r 1 true 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact276 {r : Register} (b0 : No r 1 true 2 6 2) :
    r.X - (-r.T + -r.S + (r.S + r.T - r.M)) + r.n < 0 := by
  normalize_fact b0 0

private theorem fact277 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.Y ≤ r.M + (2 * (r.S + r.T) - 1) := by
  normalize_fact b0 1 0

private theorem fact278 {r : Register} (b0 : Frame r 1 true 2) :
    4 ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddX

private theorem fact279 {r : Register} (b0 : Frame r 1 true 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact280 {r : Register} (b0 : No r 1 true 2 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (-1 + (r.M + r.M))) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact281 {r : Register} (b0 : Yes r 1 true 2 4) :
    -4 ≤ r.X - (-r.T + -r.S) + r.n := by
  normalize_fact b0 2 0

private theorem fact282 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact283 {r : Register} (b0 : Frame r 1 true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact284 {r : Register} (b0 : Frame r 1 true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact285 {r : Register} (b0 : Frame r 1 true 2) :
    2 * (r.S + r.T) < r.Y + 1 ∨ r.Y + 1 < 2 * (r.S + r.T) ∨ r.X ≤ 1 + (-r.T + -r.S) ∨ r.M ≤ r.X - (-r.T + -r.S) - 1 := by
  normalize_fact gap b0 4 1 0 0 0

private theorem fact286 {r : Register} (b0 : No r 1 true 2 5 1) :
    2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) ∨ r.X - (-r.T + -r.S + r.M) < 1 := by
  normalize_fact b0 5

private theorem fact287 {r : Register} (b0 : No r 1 true 2 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M))) < 1 ∨ r.S + r.T - r.M < 1 - (r.X - (-r.T + -r.S + r.M)) := by
  normalize_fact b0 6

private theorem fact288 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.Y + 1 < 4 + 2 * (r.S + r.T) ∨ 4 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) := by
  normalize_fact b0 1 1

private theorem fact289 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.Y + 1 < 3 + 2 * (r.S + r.T) ∨ 3 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) := by
  normalize_fact b0 1 2

private theorem fact290 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.Y + 1 < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X - (-r.T + -r.S) := by
  normalize_fact b0 1 3

private theorem fact291 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.Y + 1 < 1 + 2 * (r.S + r.T) ∨ 1 - (r.X - (-r.T + -r.S)) + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact292 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 2 + (r.S + r.T) ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y + 1 + 2 * r.d := by
  normalize_fact b0 3 3

private theorem fact293 {r : Register} (b0 : No r 1 true 2 6 3) :
    r.M < r.X - (-r.T + -r.S + (r.S + r.T - r.M)) + (r.d + -r.n) := by
  normalize_fact b0 0

private theorem fact294 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.Y + 1 ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact295 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 4 + (r.S + r.T) ∨ 4 * (2 * (r.S + r.T)) + 1 ≤ r.Y + 1 + 2 * r.d := by
  normalize_fact b0 3 1

private theorem fact296 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 3 + (r.S + r.T) ∨ 3 * (2 * (r.S + r.T)) + 1 ≤ r.Y + 1 + 2 * r.d := by
  normalize_fact b0 3 2

private theorem fact297 {r : Register} (b0 : Frame r 1 true 2) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact298 {r : Register} (b0 : No r 1 true 2 5 2) :
    r.X - (-r.T + -r.S + r.M) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact299 {r : Register} (b0 : No r 1 true 2 5 2) :
    r.X - (-r.T + -r.S + r.M) + r.n < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact300 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact301 {r : Register} (b0 : No r 1 true 2 5 3) :
    r.S + r.T ≤ 4 + (r.X - (-r.T + -r.S + r.M) + (r.d + -r.n)) + r.M := by
  normalize_fact b0 0

private theorem fact302 {r : Register} (b0 : No r 1 true 2 5 3) :
    r.S + r.T - r.M - (r.X - (-r.T + -r.S + r.M) + (r.d + -r.n)) < -1 ∨ r.M - (2 * (r.S + r.T) - r.M) < 1 - (r.Y - (-1 + (r.M + r.M)) + 2 * r.d) := by
  normalize_fact b0 4

private theorem fact303 {r : Register} (b0 : Yes r 1 true 2 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact304 {r : Register} (b0 : Yes r 1 true 2 1) :
    -4 ≤ r.X - (r.M + 1 - r.T - 1) + r.n := by
  normalize_fact b0 2 0

private theorem fact305 {r : Register} (b0 : Yes r 1 true 2 4) :
    -4 ≤ r.Y + 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact306 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.X - (r.M + 1 - r.T - 1) + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact307 {r : Register} (b0 : Yes r 1 true 2 2) :
    -4 ≤ r.Y - (2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact308 {r : Register} (b0 : Yes r 1 true 2 2) :
    0 ≤ r.X - 1 + r.n := by
  normalize_fact b0 2 0

private theorem fact309 {r : Register} (b0 : Yes r 1 true 2 2) :
    -2 < r.Y - (2 * r.T + r.M) + (r.d - r.n) ∨ 1 - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact310 {r : Register} (b0 : Yes r 1 true 2 2) :
    -1 < r.Y - (2 * r.T + r.M) + (r.d - r.n) ∨ 1 ≤ r.d + (r.T - r.M) + r.X := by
  normalize_fact b0 0 4

private theorem fact311 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (2 * r.T + r.M) := by
  normalize_fact b0 1 0

private theorem fact312 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.X - 1 + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact313 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 1 + (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.Y + 1 + 2 * r.d := by
  normalize_fact b0 3 4

private theorem fact314 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.Y - (2 * r.T + r.M) < 3 + (2 * r.S - r.M) ∨ 3 * (r.M - r.T) + r.X ≤ 1 := by
  normalize_fact b0 1 2

private theorem fact315 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.Y - (2 * r.T + r.M) < 1 + (2 * r.S - r.M) ∨ r.X ≤ r.T - r.M + 1 := by
  normalize_fact b0 1 4

private theorem fact316 {r : Register} (b0 : Frame r 1 true 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact317 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact318 {r : Register} (b0 : No r 1 true 2 5 3) :
    r.S + r.T - r.M < r.X - (-r.T + -r.S + r.M) + (r.d + -r.n) ∨ r.Y - (-1 + (r.M + r.M)) + 2 * r.d < 1 := by
  normalize_fact b0 5

private theorem fact319 {r : Register} (b0 : Yes r 1 true 2 3) :
    -4 ≤ r.Y - (r.M + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact320 {r : Register} (b0 : Yes r 1 true 2 3) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact321 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact322 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact323 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact324 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact325 {r : Register} (b0 : No r (-1) false 0 6 0) :
    r.Y - (-1 + r.M) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact326 {r : Register} (b0 : Yes r (-1) false 0 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact327 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.M + -1 + (r.T + r.T) ≤ r.X + r.M := by
  normalize_fact b0 2 0

private theorem fact328 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.X ≤ r.S + r.n + (r.M + -1 + (r.T + r.T) - r.M) := by
  normalize_fact b0 3 0

private theorem fact329 {r : Register} (b0 : Yes r (-1) false 0 4) :
    -4 ≤ r.Y + 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact330 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.M + r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact331 {r : Register} (b0 : Frame r (-1) false 0) :
    4 ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddX

private theorem fact332 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact333 {r : Register} (b0 : No r (-1) false 0 5 0) :
    r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact334 {r : Register} (b0 : No r (-1) false 0 6 1) :
    r.M < r.Y - (-1 + r.M) + 2 * r.n := by
  normalize_fact b0 0

private theorem fact335 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact336 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact337 {r : Register} (b0 : Frame r (-1) false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact338 {r : Register} (b0 : No r (-1) false 0 6 3) :
    r.M + r.n < r.X - (r.M + r.T) := by
  normalize_fact b0 0

private theorem fact339 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact340 {r : Register} (b0 : No r (-1) false 0 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (-1 + (r.M + r.M)) + 2 * r.n) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact341 {r : Register} (b0 : Frame r (-1) false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact342 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact343 {r : Register} (b0 : No r (-1) false 0 5 1) :
    2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) + 2 * r.n ∨ 0 < r.X - (r.M + r.T) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact344 {r : Register} (b0 : No r (-1) false 0 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M)) + 2 * r.n) < 1 ∨ r.S + r.T - r.M < r.X - (r.M + r.T) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact345 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + 2 * r.n ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact346 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.Y + 1 + 2 * r.n ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact347 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.Y + 1 + 2 * r.n < 2 + 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + (-r.d + -r.n) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 1 3

private theorem fact348 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.Y + 1 + 2 * r.n < 1 + 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + (-r.d + -r.n) + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact349 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.Y + 1 + 2 * r.n < 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact350 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact351 {r : Register} (b0 : No r (-1) false 0 6 2) :
    r.X < r.M + r.T := by
  normalize_fact b0 0

private theorem fact352 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.M + r.T < 1 + r.X ∨ 2 * (r.S + r.T) ≤ r.Y + 1 := by
  normalize_fact b0 2 4

private theorem fact353 {r : Register} (b0 : Frame r (-1) false 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact354 {r : Register} (b0 : No r (-1) false 0 5 2) :
    r.X < r.M + r.T ∨ 1 + r.Y < r.M + r.M := by
  normalize_fact b0 5

private theorem fact355 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.X ≤ r.S + r.T + 4 + r.n + (r.M + r.T) := by
  normalize_fact b0 3 0

private theorem fact356 {r : Register} (b0 : No r (-1) false 0 5 2) :
    r.X ≤ 4 + (r.M + r.T) := by
  normalize_fact b0 0

private theorem fact357 {r : Register} (b0 : Frame r (-1) false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact358 {r : Register} (b0 : Frame r (-1) false 0) :
    r.S + r.n < r.X - (r.M + -1 + (r.T + r.T) - r.M) ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) < r.S + r.n ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) ≤ 0 ∨ r.M ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) := by
  normalize_fact gap b0 0 3 0 0 0

private theorem fact359 {r : Register} (b0 : No r (-1) false 0 5 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M + r.T) + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact360 {r : Register} (b0 : No r (-1) false 0 5 3) :
    r.S + r.T - r.M - (r.X - (r.M + r.T) + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T) - r.M - r.M) < r.Y - (-1 + (r.M + r.M)) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact361 {r : Register} (b0 : Yes r (-1) false 0 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact362 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.X ≤ r.T + 4 + r.n + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) := by
  normalize_fact b0 3 0

private theorem fact363 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.M + -1 + (r.T + r.T) - r.T + 1 ≤ r.X + 4 + r.M := by
  normalize_fact b0 2 0

private theorem fact364 {r : Register} (b0 : Frame r (-1) false 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact365 {r : Register} (b0 : Yes r (-1) false 0 2) :
    -4 ≤ r.Y - (-2 + 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact366 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact367 {r : Register} (b0 : No r (-1) false 0 5 0) :
    r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) < 0 ∨ r.d < r.M + r.T - r.X := by
  normalize_fact b0 5

private theorem fact368 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.Y - (-2 + 2 * r.T + r.M) + 2 * r.n ≤ 2 * r.S - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact369 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact370 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.Y - (-2 + 2 * r.T + r.M) + 2 * r.n < 1 + (2 * r.S - r.M) ∨ r.n + r.d + (r.T + r.T + -1 - r.X) ≤ r.T - r.M := by
  normalize_fact b0 1 4

private theorem fact371 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.M + r.T < 4 + r.X ∨ 4 * (2 * (r.S + r.T)) ≤ r.Y + 1 := by
  normalize_fact b0 2 1

private theorem fact372 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.M + r.T < 3 + r.X ∨ 3 * (2 * (r.S + r.T)) ≤ r.Y + 1 := by
  normalize_fact b0 2 2

private theorem fact373 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.M + r.T < 2 + r.X ∨ 2 * (2 * (r.S + r.T)) ≤ r.Y + 1 := by
  normalize_fact b0 2 3

private theorem fact374 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact375 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M + r.T < r.X ∨ r.X < r.M + r.T ∨ 1 + r.Y ≤ r.M ∨ r.M ≤ r.Y - (-1 + r.M) := by
  normalize_fact gap b0 6 2 0 0 0

private theorem fact376 {r : Register} (b0 : No r (-1) false 0 5 2) :
    r.X - (r.M + r.T) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < -1 + (r.M + r.M) - r.Y := by
  normalize_fact b0 6

private theorem fact377 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.Y - (-2 + 2 * r.T + r.M) + 2 * r.n < 4 + (2 * r.S - r.M) ∨ r.n + r.d + (r.T + r.T + -1 - r.X) ≤ -(4 * (r.M - r.T)) := by
  normalize_fact b0 1 1

private theorem fact378 {r : Register} (b0 : Yes r (-1) false 0 3) :
    -4 ≤ r.Y - (-2 + r.M + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact379 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact380 {r : Register} (b0 : Frame r (-1) false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact381 {r : Register} (b0 : Frame r (-1) false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact382 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact383 {r : Register} (b0 : Frame r (-1) false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact384 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact385 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact386 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact387 {r : Register} (b0 : No r (-1) false 1 6 0) :
    r.Y - (-1 + r.M) + 2 * r.n < 0 := by
  normalize_fact b0 0

private theorem fact388 {r : Register} (b0 : Yes r (-1) false 1 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact389 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.M + -1 + (r.T + r.T) ≤ r.X + r.M := by
  normalize_fact b0 2 0

private theorem fact390 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.X ≤ r.S + r.n + (r.M + -1 + (r.T + r.T) - r.M) := by
  normalize_fact b0 3 0

private theorem fact391 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.M + r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact392 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact393 {r : Register} (b0 : No r (-1) false 1 5 0) :
    r.Y - (-1 + (r.M + r.M)) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact394 {r : Register} (b0 : No r (-1) false 1 6 3) :
    r.M + r.n < r.X - (r.M + r.T) := by
  normalize_fact b0 0

private theorem fact395 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact396 {r : Register} (b0 : Frame r (-1) false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact397 {r : Register} (b0 : Frame r (-1) false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact398 {r : Register} (b0 : No r (-1) false 1 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (-1 + (r.M + r.M)) + (r.d - r.n)) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact399 {r : Register} (b0 : Frame r (-1) false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact400 {r : Register} (b0 : Frame r (-1) false 1) :
    r.S + r.n < r.X - (r.M + -1 + (r.T + r.T) - r.M) ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) < r.S + r.n ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) ≤ 0 ∨ r.M ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) := by
  normalize_fact gap b0 0 3 0 0 0

private theorem fact401 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * (r.S + r.T) - r.M - r.M < 1 + (r.Y - (-1 + (r.M + r.M)) + (r.d - r.n)) ∨ r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) - (2 * (r.S + r.T) - r.M - r.M) < -1 ∨ r.X - (r.M + r.T) + r.d + 1 - r.T + r.M ≤ r.S ∨ r.S ≤ r.X - (r.M + r.T) + r.d + 1 - r.T := by
  normalize_fact gap b0 5 1 (-1) (-1) 1

private theorem fact402 {r : Register} (b0 : No r (-1) false 1 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M)) + (r.d - r.n)) < 1 ∨ r.S + r.T - r.M < r.X - (r.M + r.T) + r.d + 1 := by
  normalize_fact b0 6

private theorem fact403 {r : Register} (b0 : No r (-1) false 1 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M)) + (r.d - r.n)) < 2 ∨ 2 * (r.S + r.T - r.M) < r.X - (r.M + r.T) + r.d + 1 := by
  normalize_fact b0 7

private theorem fact404 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.Y + 1 + (r.d - r.n) < 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + r.d + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact405 {r : Register} (b0 : Frame r (-1) false 1) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact406 {r : Register} (b0 : No r (-1) false 1 6 2) :
    r.X < r.M + r.T := by
  normalize_fact b0 0

private theorem fact407 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.M + r.T < 1 + r.X ∨ 2 * (r.S + r.T) ≤ r.Y + 1 := by
  normalize_fact b0 2 4

private theorem fact408 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.Y + 1 + (r.d - r.n) < 1 + 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + r.d + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact409 {r : Register} (b0 : No r (-1) false 1 5 2) :
    r.X < r.M + r.T ∨ 1 + r.Y < r.M + r.M := by
  normalize_fact b0 5

private theorem fact410 {r : Register} (b0 : No r (-1) false 1 6 1) :
    r.M < r.Y - (-1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0

private theorem fact411 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.Y + 1 + (r.d - r.n) < 4 + 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + r.d + 1 ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 1 1

private theorem fact412 {r : Register} (b0 : No r (-1) false 1 5 2) :
    r.X ≤ 4 + (r.M + r.T) := by
  normalize_fact b0 0

private theorem fact413 {r : Register} (b0 : No r (-1) false 1 5 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M + r.T) + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact414 {r : Register} (b0 : No r (-1) false 1 5 3) :
    r.S + r.T - r.M - (r.X - (r.M + r.T) + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T) - r.M - r.M) < r.Y - (-1 + (r.M + r.M)) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact415 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.Y + 1 + (r.d - r.n) < 2 + 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + r.d + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 1 3

private theorem fact416 {r : Register} (b0 : Yes r (-1) false 1 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact417 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.Y + 1 + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact418 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.M + -1 + (r.T + r.T) - r.T + 1 ≤ r.X + 4 + r.M := by
  normalize_fact b0 2 0

private theorem fact419 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.X ≤ r.T + 4 + r.n + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) := by
  normalize_fact b0 3 0

private theorem fact420 {r : Register} (b0 : Yes r (-1) false 1 2) :
    -4 ≤ r.Y - (-2 + 2 * r.T + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact421 {r : Register} (b0 : No r (-1) false 1 5 0) :
    r.Y - (-1 + (r.M + r.M)) + 2 * r.n < 1 ∨ r.S + r.T - r.M < r.n + r.d + (r.M + r.T - r.X) := by
  normalize_fact b0 6

private theorem fact422 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact423 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact424 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.M + r.T < 2 + r.X ∨ 2 * (2 * (r.S + r.T)) ≤ r.Y + 1 := by
  normalize_fact b0 2 3

private theorem fact425 {r : Register} (b0 : Yes r (-1) false 1 4) :
    -4 ≤ r.Y + 1 + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact426 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.M + r.T < 3 + r.X ∨ 3 * (2 * (r.S + r.T)) ≤ r.Y + 1 := by
  normalize_fact b0 2 2

private theorem fact427 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M + r.T < r.X ∨ r.X < r.M + r.T ∨ 1 + r.Y ≤ r.M ∨ r.M ≤ r.Y - (-1 + r.M) := by
  normalize_fact gap b0 6 2 0 0 0

private theorem fact428 {r : Register} (b0 : No r (-1) false 1 5 2) :
    r.X - (r.M + r.T) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < -1 + (r.M + r.M) - r.Y := by
  normalize_fact b0 6

private theorem fact429 {r : Register} (b0 : Yes r (-1) false 1 2) :
    0 < r.Y - (-2 + 2 * r.T + r.M) + 2 * r.n ∨ r.X - (r.T + r.T + -1) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact430 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact431 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact432 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact433 {r : Register} (b0 : Frame r (-1) false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact434 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact435 {r : Register} (b0 : No r (-1) false 2 6 0) :
    r.Y - (-1 + r.M) + 2 * r.n < 0 := by
  normalize_fact b0 0

private theorem fact436 {r : Register} (b0 : Yes r (-1) false 2 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact437 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.M + -1 + (r.T + r.T) ≤ r.X + r.M := by
  normalize_fact b0 2 0

private theorem fact438 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.X ≤ r.S + r.n + (r.M + -1 + (r.T + r.T) - r.M) := by
  normalize_fact b0 3 0

private theorem fact439 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.Y + 1 + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact440 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.M + r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact441 {r : Register} (b0 : Frame r (-1) false 2) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact442 {r : Register} (b0 : Frame r (-1) false 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact443 {r : Register} (b0 : Frame r (-1) false 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact444 {r : Register} (b0 : No r (-1) false 2 5 0) :
    r.Y - (-1 + (r.M + r.M)) + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact445 {r : Register} (b0 : No r (-1) false 2 6 1) :
    r.M < r.Y - (-1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0

private theorem fact446 {r : Register} (b0 : Frame r (-1) false 2) :
    4 ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddX

private theorem fact447 {r : Register} (b0 : Frame r (-1) false 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact448 {r : Register} (b0 : Frame r (-1) false 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact449 {r : Register} (b0 : No r (-1) false 2 6 3) :
    r.M + r.n < r.X - (r.M + r.T) := by
  normalize_fact b0 0

private theorem fact450 {r : Register} (b0 : Frame r (-1) false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact451 {r : Register} (b0 : Frame r (-1) false 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact452 {r : Register} (b0 : Frame r (-1) false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact453 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact454 {r : Register} (b0 : Frame r (-1) false 2) :
    r.S < 1 + (r.X - (r.M + -1 + (r.T + r.T) - r.M) + -r.n) ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) + -r.n - r.S < -1 ∨ r.M + (r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n)) ≤ 2 * r.T ∨ 2 * r.T ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) := by
  normalize_fact gap b0 0 3 (-1) (-1) 0

private theorem fact455 {r : Register} (b0 : Frame r (-1) false 2) :
    r.S + r.n < r.X - (r.M + -1 + (r.T + r.T) - r.M) ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) < r.S + r.n ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) ≤ 0 ∨ r.M ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d + r.n) := by
  normalize_fact gap b0 0 3 0 0 0

private theorem fact456 {r : Register} (b0 : Frame r (-1) false 2) :
    2 * (r.S + r.T) - r.M - r.M < 1 + (r.Y - (-1 + (r.M + r.M)) + (r.d - r.n)) ∨ r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) - (2 * (r.S + r.T) - r.M - r.M) < -1 ∨ r.X - (r.M + r.T) + r.d + 1 - r.T + r.M ≤ r.S ∨ r.S ≤ r.X - (r.M + r.T) + r.d + 1 - r.T := by
  normalize_fact gap b0 5 1 (-1) (-1) 1

private theorem fact457 {r : Register} (b0 : No r (-1) false 2 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M)) + (r.d - r.n)) < 1 ∨ r.S + r.T - r.M < r.X - (r.M + r.T) + r.d + 1 := by
  normalize_fact b0 6

private theorem fact458 {r : Register} (b0 : No r (-1) false 2 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M)) + (r.d - r.n)) < 2 ∨ 2 * (r.S + r.T - r.M) < r.X - (r.M + r.T) + r.d + 1 := by
  normalize_fact b0 7

private theorem fact459 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) ≤ r.M := by
  normalize_fact b0 1 0

private theorem fact460 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.Y + 1 + (r.d - r.n) < 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + r.d + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact461 {r : Register} (b0 : No r (-1) false 2 6 2) :
    r.X < r.M + r.T := by
  normalize_fact b0 0

private theorem fact462 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.M + r.T < 1 + r.X ∨ 2 * (r.S + r.T) ≤ r.Y + 1 := by
  normalize_fact b0 2 4

private theorem fact463 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.X ≤ r.S + r.T + 4 + r.n + (r.M + r.T) := by
  normalize_fact b0 3 0

private theorem fact464 {r : Register} (b0 : No r (-1) false 2 5 2) :
    r.X < r.M + r.T ∨ 1 + r.Y < r.M + r.M := by
  normalize_fact b0 5

private theorem fact465 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.Y + 1 + (r.d - r.n) < 4 + 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + r.d + 1 ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 1 1

private theorem fact466 {r : Register} (b0 : No r (-1) false 2 5 2) :
    r.X ≤ 4 + (r.M + r.T) := by
  normalize_fact b0 0

private theorem fact467 {r : Register} (b0 : No r (-1) false 2 5 3) :
    r.S + r.T - r.M - (r.X - (r.M + r.T) + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T) - r.M - r.M) < r.Y - (-1 + (r.M + r.M)) + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact468 {r : Register} (b0 : No r (-1) false 2 5 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M + r.T) + -r.n) + r.M := by
  normalize_fact b0 0

private theorem fact469 {r : Register} (b0 : Yes r (-1) false 2 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact470 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.X ≤ r.T + 4 + r.n + (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) := by
  normalize_fact b0 3 0

private theorem fact471 {r : Register} (b0 : Yes r (-1) false 2 4) :
    -4 ≤ r.Y + 1 + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact472 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.M + -1 + (r.T + r.T) - r.T + 1 ≤ r.X + 4 + r.M := by
  normalize_fact b0 2 0

private theorem fact473 {r : Register} (b0 : Frame r (-1) false 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact474 {r : Register} (b0 : Yes r (-1) false 2 2) :
    -4 ≤ r.Y - (-2 + 2 * r.T + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact475 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact476 {r : Register} (b0 : Frame r (-1) false 2) :
    r.M + r.T < r.X ∨ r.X < r.M + r.T ∨ 1 + r.Y ≤ r.M ∨ r.M ≤ r.Y - (-1 + r.M) := by
  normalize_fact gap b0 6 2 0 0 0

private theorem fact477 {r : Register} (b0 : No r (-1) false 2 5 2) :
    r.X - (r.M + r.T) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < -1 + (r.M + r.M) - r.Y := by
  normalize_fact b0 6

private theorem fact478 {r : Register} (b0 : Yes r (-1) false 2 3) :
    -4 ≤ r.Y - (-2 + r.M + 1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact479 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact480 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact481 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact482 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact483 {r : Register} (b0 : No r (-1) true 0 6 0) :
    r.Y - (-1 + r.M) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact484 {r : Register} (b0 : Yes r (-1) true 0 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact485 {r : Register} (b0 : Yes r (-1) true 0 0) :
    0 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact486 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact487 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -4 ≤ r.X - (r.M + r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact488 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact489 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact490 {r : Register} (b0 : No r (-1) true 0 5 0) :
    r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact491 {r : Register} (b0 : No r (-1) true 0 6 1) :
    r.M < r.Y - (-1 + r.M) := by
  normalize_fact b0 0

private theorem fact492 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact493 {r : Register} (b0 : Frame r (-1) true 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact494 {r : Register} (b0 : Frame r (-1) true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact495 {r : Register} (b0 : No r (-1) true 0 6 3) :
    r.M < r.X - (r.M + r.T) + r.n := by
  normalize_fact b0 0

private theorem fact496 {r : Register} (b0 : No r (-1) true 0 5 1) :
    2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) ∨ 0 < r.X - (r.M + r.T) + 1 := by
  normalize_fact b0 5

private theorem fact497 {r : Register} (b0 : No r (-1) true 0 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M))) < 1 ∨ r.S + r.T - r.M < r.X - (r.M + r.T) + 1 := by
  normalize_fact b0 6

private theorem fact498 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.Y + 1 < 4 + 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + 1 ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 1 1

private theorem fact499 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.Y + 1 < 1 + 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact500 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.Y + 1 < 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact501 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.X - (r.M + r.T) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact502 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact503 {r : Register} (b0 : No r (-1) true 0 6 2) :
    r.X - (r.M + r.T) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact504 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact505 {r : Register} (b0 : No r (-1) true 0 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (-1 + (r.M + r.M))) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact506 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.Y + 2 ≤ r.M + 2 * (r.S + r.T) := by
  normalize_fact b0 1 0

private theorem fact507 {r : Register} (b0 : No r (-1) true 0 5 2) :
    r.X - (r.M + r.T) + (r.d + -r.n) < -1 ∨ 2 * r.d + (r.M - (2 * (r.S + r.T) - r.M)) < -1 + (r.M + r.M) - r.Y := by
  normalize_fact b0 4

private theorem fact508 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.Y + 1 ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact509 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -2 < r.X - (r.M + r.T) + (r.d + -r.n) ∨ -1 + -r.Y + 2 * (2 * (r.S + r.T)) ≤ 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact510 {r : Register} (b0 : Frame r (-1) true 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact511 {r : Register} (b0 : No r (-1) true 0 5 2) :
    r.X - (r.M + r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact512 {r : Register} (b0 : No r (-1) true 0 5 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M + r.T) + r.n) + r.M := by
  normalize_fact b0 0

private theorem fact513 {r : Register} (b0 : No r (-1) true 0 5 3) :
    r.S + r.T - r.M - (r.X - (r.M + r.T) + r.n) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact514 {r : Register} (b0 : Frame r (-1) true 0) :
    4 ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddX

private theorem fact515 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -4 ≤ r.Y + 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact516 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact517 {r : Register} (b0 : Frame r (-1) true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact518 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact519 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -4 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact520 {r : Register} (b0 : Frame r (-1) true 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact521 {r : Register} (b0 : Frame r (-1) true 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact522 {r : Register} (b0 : Yes r (-1) true 0 2) :
    -4 ≤ r.Y - (-2 + 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact523 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.X - (r.T + r.T + -1) + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact524 {r : Register} (b0 : Yes r (-1) true 0 2) :
    0 ≤ r.X - (r.T + r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact525 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -1 < r.X - (r.M + r.T) + (r.d + -r.n) ∨ -1 + -r.Y + 2 * (r.S + r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact526 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.Y - (-2 + 2 * r.T + r.M) < 1 + (2 * r.S - r.M) ∨ r.T + r.T ≤ r.T - r.M + r.X + 1 := by
  normalize_fact b0 1 4

private theorem fact527 {r : Register} (b0 : Frame r (-1) true 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact528 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact529 {r : Register} (b0 : No r (-1) true 0 5 2) :
    r.X - (r.M + r.T) + (r.d + -r.n) < 0 ∨ 2 * r.d < -1 + (r.M + r.M) - r.Y := by
  normalize_fact b0 5

private theorem fact530 {r : Register} (b0 : Yes r (-1) true 0 2) :
    -4 < r.Y - (-2 + 2 * r.T + r.M) + (r.d - r.n) ∨ r.X - (r.T + r.T + -1) + r.d ≤ -(4 * (r.M - r.T)) := by
  normalize_fact b0 0 1

private theorem fact531 {r : Register} (b0 : Yes r (-1) true 0 3) :
    -4 ≤ r.Y - (-2 + r.M + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact532 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact533 {r : Register} (b0 : Yes r (-1) true 0 3) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact534 {r : Register} (b0 : Frame r (-1) true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact535 {r : Register} (b0 : Frame r (-1) true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact536 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact537 {r : Register} (b0 : Frame r (-1) true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact538 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact539 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact540 {r : Register} (b0 : No r (-1) true 1 6 0) :
    r.Y - (-1 + r.M) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact541 {r : Register} (b0 : Yes r (-1) true 1 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact542 {r : Register} (b0 : Yes r (-1) true 1 0) :
    0 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact543 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact544 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -4 ≤ r.X - (r.M + r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact545 {r : Register} (b0 : Frame r (-1) true 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact546 {r : Register} (b0 : No r (-1) true 1 5 0) :
    r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact547 {r : Register} (b0 : Frame r (-1) true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact548 {r : Register} (b0 : No r (-1) true 1 6 3) :
    r.M < r.X - (r.M + r.T) + r.n := by
  normalize_fact b0 0

private theorem fact549 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.Y + 2 ≤ r.M + 2 * (r.S + r.T) := by
  normalize_fact b0 1 0

private theorem fact550 {r : Register} (b0 : Frame r (-1) true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact551 {r : Register} (b0 : No r (-1) true 1 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (-1 + (r.M + r.M))) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact552 {r : Register} (b0 : No r (-1) true 1 5 1) :
    2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) ∨ 0 < r.X - (r.M + r.T) + 1 := by
  normalize_fact b0 5

private theorem fact553 {r : Register} (b0 : No r (-1) true 1 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M))) < 1 ∨ r.S + r.T - r.M < r.X - (r.M + r.T) + 1 := by
  normalize_fact b0 6

private theorem fact554 {r : Register} (b0 : No r (-1) true 1 6 1) :
    r.M < r.Y - (-1 + r.M) := by
  normalize_fact b0 0

private theorem fact555 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -4 ≤ r.Y + 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact556 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.Y + 1 < 2 + 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 1 3

private theorem fact557 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.Y + 1 < 1 + 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact558 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.Y + 1 < 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact559 {r : Register} (b0 : No r (-1) true 1 6 2) :
    r.X - (r.M + r.T) + (r.d + -r.n) < 0 := by
  normalize_fact b0 0

private theorem fact560 {r : Register} (b0 : No r (-1) true 1 5 2) :
    r.X - (r.M + r.T) + (r.d + -r.n) < -1 ∨ 2 * r.d + (r.M - (2 * (r.S + r.T) - r.M)) < -1 + (r.M + r.M) - r.Y := by
  normalize_fact b0 4

private theorem fact561 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.Y + 1 < 4 + 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + 1 ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 1 1

private theorem fact562 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -2 < r.X - (r.M + r.T) + (r.d + -r.n) ∨ -1 + -r.Y + 2 * (2 * (r.S + r.T)) ≤ 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact563 {r : Register} (b0 : Frame r (-1) true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact564 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -4 < r.X - (r.M + r.T) + (r.d + -r.n) ∨ -1 + -r.Y + 4 * (2 * (r.S + r.T)) ≤ 2 * r.d := by
  normalize_fact b0 2 1

private theorem fact565 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -3 < r.X - (r.M + r.T) + (r.d + -r.n) ∨ -1 + -r.Y + 3 * (2 * (r.S + r.T)) ≤ 2 * r.d := by
  normalize_fact b0 2 2

private theorem fact566 {r : Register} (b0 : No r (-1) true 1 5 2) :
    r.X - (r.M + r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact567 {r : Register} (b0 : No r (-1) true 1 5 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M + r.T) + r.n) + r.M := by
  normalize_fact b0 0

private theorem fact568 {r : Register} (b0 : No r (-1) true 1 5 3) :
    r.S + r.T - r.M - (r.X - (r.M + r.T) + r.n) < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact569 {r : Register} (b0 : Frame r (-1) true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact570 {r : Register} (b0 : Yes r (-1) true 1 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact571 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.Y + 1 ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact572 {r : Register} (b0 : Yes r (-1) true 1 1) :
    -4 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact573 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact574 {r : Register} (b0 : Yes r (-1) true 1 2) :
    -4 ≤ r.Y - (-2 + 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact575 {r : Register} (b0 : No r (-1) true 1 5 0) :
    r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) < 0 ∨ r.d < r.M + r.T - r.X := by
  normalize_fact b0 5

private theorem fact576 {r : Register} (b0 : Yes r (-1) true 1 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (-2 + 2 * r.T + r.M) := by
  normalize_fact b0 1 0

private theorem fact577 {r : Register} (b0 : Yes r (-1) true 1 2) :
    0 ≤ r.X - (r.T + r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact578 {r : Register} (b0 : Yes r (-1) true 1 2) :
    r.X - (r.T + r.T + -1) + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact579 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -1 < r.X - (r.M + r.T) + (r.d + -r.n) ∨ -1 + -r.Y + 2 * (r.S + r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact580 {r : Register} (b0 : Yes r (-1) true 1 2) :
    0 < r.Y - (-2 + 2 * r.T + r.M) + (r.d - r.n) ∨ r.X - (r.T + r.T + -1) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact581 {r : Register} (b0 : Yes r (-1) true 1 2) :
    r.Y - (-2 + 2 * r.T + r.M) < 1 + (2 * r.S - r.M) ∨ r.T + r.T ≤ r.T - r.M + r.X + 1 := by
  normalize_fact b0 1 4

private theorem fact582 {r : Register} (b0 : No r (-1) true 1 5 2) :
    r.X - (r.M + r.T) + (r.d + -r.n) < 0 ∨ 2 * r.d < -1 + (r.M + r.M) - r.Y := by
  normalize_fact b0 5

private theorem fact583 {r : Register} (b0 : Frame r (-1) true 1) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact584 {r : Register} (b0 : Yes r (-1) true 1 3) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact585 {r : Register} (b0 : Yes r (-1) true 1 3) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact586 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact587 {r : Register} (b0 : Frame r (-1) true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact588 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact589 {r : Register} (b0 : No r (-1) true 2 5 0) :
    r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact590 {r : Register} (b0 : No r (-1) true 2 6 0) :
    r.Y - (-1 + r.M) + (r.d - r.n) < 0 := by
  normalize_fact b0 0

private theorem fact591 {r : Register} (b0 : Yes r (-1) true 2 0) :
    0 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact592 {r : Register} (b0 : Yes r (-1) true 2 0) :
    0 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.n := by
  normalize_fact b0 2 0

private theorem fact593 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact594 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -4 ≤ r.X - (r.M + r.T) + r.n := by
  normalize_fact b0 2 0

private theorem fact595 {r : Register} (b0 : Frame r (-1) true 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact596 {r : Register} (b0 : Frame r (-1) true 2) :
    4 ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddX

private theorem fact597 {r : Register} (b0 : Frame r (-1) true 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact598 {r : Register} (b0 : No r (-1) true 2 6 1) :
    r.M < r.Y - (-1 + r.M) := by
  normalize_fact b0 0

private theorem fact599 {r : Register} (b0 : Frame r (-1) true 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact600 {r : Register} (b0 : Frame r (-1) true 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact601 {r : Register} (b0 : No r (-1) true 2 6 3) :
    r.M < r.X - (r.M + r.T) + (r.d + -r.n) := by
  normalize_fact b0 0

private theorem fact602 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.Y + 2 ≤ r.M + 2 * (r.S + r.T) := by
  normalize_fact b0 1 0

private theorem fact603 {r : Register} (b0 : No r (-1) true 2 5 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (-1 + (r.M + r.M))) + r.M + r.M := by
  normalize_fact b0 0

private theorem fact604 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.X - (r.M + r.T) + (r.d + -r.n) ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact605 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact606 {r : Register} (b0 : No r (-1) true 2 5 1) :
    2 * (r.S + r.T) - r.M - r.M < r.Y - (-1 + (r.M + r.M)) ∨ 0 < r.X - (r.M + r.T) + 1 := by
  normalize_fact b0 5

private theorem fact607 {r : Register} (b0 : No r (-1) true 2 5 1) :
    2 * (r.S + r.T) - r.M - r.M - (r.Y - (-1 + (r.M + r.M))) < 1 ∨ r.S + r.T - r.M < r.X - (r.M + r.T) + 1 := by
  normalize_fact b0 6

private theorem fact608 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.Y + 1 < 1 + 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact609 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.Y + 1 < 2 * (r.S + r.T) ∨ r.X - (r.M + r.T) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact610 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact611 {r : Register} (b0 : No r (-1) true 2 6 2) :
    r.X - (r.M + r.T) + r.n < 0 := by
  normalize_fact b0 0

private theorem fact612 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -1 < r.X - (r.M + r.T) + r.n ∨ r.n + r.d + (-1 + -r.Y) ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact613 {r : Register} (b0 : No r (-1) true 2 5 2) :
    r.X - (r.M + r.T) + r.n < 0 ∨ 0 < r.n + r.d + (-1 + (r.M + r.M) - r.Y) := by
  normalize_fact b0 5

private theorem fact614 {r : Register} (b0 : No r (-1) true 2 5 2) :
    r.X - (r.M + r.T) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact615 {r : Register} (b0 : Frame r (-1) true 2) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact616 {r : Register} (b0 : Frame r (-1) true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact617 {r : Register} (b0 : Frame r (-1) true 2) :
    r.S < r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) ∨ r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) < r.S ∨ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + 2 * r.d ≤ 0 ∨ r.M ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 - r.M) + 2 * r.d := by
  normalize_fact gap b0 0 3 0 0 0

private theorem fact618 {r : Register} (b0 : No r (-1) true 2 5 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M + r.T) + (r.d + -r.n)) + r.M := by
  normalize_fact b0 0

private theorem fact619 {r : Register} (b0 : No r (-1) true 2 5 3) :
    r.S + r.T - r.M - (r.X - (r.M + r.T) + (r.d + -r.n)) < 2 ∨ 2 * (2 * (r.S + r.T) - r.M - r.M) < r.Y - (-1 + (r.M + r.M)) + 2 * r.d + 1 := by
  normalize_fact b0 7

private theorem fact620 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -4 ≤ r.Y + 1 + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact621 {r : Register} (b0 : Frame r (-1) true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact622 {r : Register} (b0 : Yes r (-1) true 2 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact623 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact624 {r : Register} (b0 : Yes r (-1) true 2 1) :
    -4 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.T + 1 - r.M) + r.n := by
  normalize_fact b0 2 0

private theorem fact625 {r : Register} (b0 : Yes r (-1) true 2 2) :
    -4 ≤ r.Y - (-2 + 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact626 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.X - (r.T + r.T + -1) + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact627 {r : Register} (b0 : No r (-1) true 2 5 0) :
    r.Y - (-1 + (r.M + r.M)) + (r.d - r.n) < 0 ∨ r.d < r.M + r.T - r.X := by
  normalize_fact b0 5

private theorem fact628 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.Y + 1 ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact629 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -4 < r.X - (r.M + r.T) + r.n ∨ r.n + r.d + (-1 + -r.Y) ≤ -(4 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 1

private theorem fact630 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -3 < r.X - (r.M + r.T) + r.n ∨ r.n + r.d + (-1 + -r.Y) ≤ -(3 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 2

private theorem fact631 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -2 < r.X - (r.M + r.T) + r.n ∨ r.n + r.d + (-1 + -r.Y) ≤ -(2 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 3

private theorem fact632 {r : Register} (b0 : Frame r (-1) true 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact633 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact634 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.Y - (-2 + 2 * r.T + r.M) < 1 + (2 * r.S - r.M) ∨ r.T + r.T ≤ r.T - r.M + r.X + 1 := by
  normalize_fact b0 1 4

private theorem fact635 {r : Register} (b0 : Frame r (-1) true 2) :
    0 < r.X - (r.M + r.T) + r.n ∨ r.X - (r.M + r.T) + r.n < 0 ∨ r.Y - (-1 + r.M) + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y - (-1 + r.M) + (-r.d - r.n) := by
  normalize_fact gap b0 6 2 0 0 0

private theorem fact636 {r : Register} (b0 : No r (-1) true 2 5 2) :
    r.X - (r.M + r.T) + r.n < 1 ∨ 2 * (r.S + r.T) - r.M - r.M < r.n + r.d + (-1 + (r.M + r.M) - r.Y) := by
  normalize_fact b0 6

private theorem fact637 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.Y - (-2 + 2 * r.T + r.M) < 4 + (2 * r.S - r.M) ∨ 4 * (r.M - r.T) + (r.T + r.T + -1) ≤ r.X := by
  normalize_fact b0 1 1

private theorem fact638 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.Y ≤ 2 * r.S - r.M + 4 + (-2 + 2 * r.T + r.M) := by
  normalize_fact b0 1 0

private theorem fact639 {r : Register} (b0 : Yes r (-1) true 2 3) :
    -4 ≤ r.Y - (-2 + r.M + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact640 {r : Register} (b0 : Yes r (-1) true 2 3) :
    r.X - r.T + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem cell_p00_0_00 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 0) (m : No r 1 false 0 6 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 n; have f6 := fact6 m; have f7 := fact7 q; have f8 := fact8 q; have f9 := fact9 q
  have f10 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_01 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 5 0) (m : No r 1 false 0 6 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact11 h
  have f4 := fact12 h; have f5 := fact5 n; have f6 := fact13 m; have f7 := fact7 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_02 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 5 0) (m : No r 1 false 0 6 2) : False := by
  have f0 := fact14 h; have f1 := fact5 n; have f2 := fact15 m; have f3 := fact7 q
  have f4 := fact8 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_03 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 0) : False := by
  have f0 := fact16 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact11 h
  have f4 := fact12 h; have f5 := fact5 n; have f6 := fact7 q; have f7 := fact8 q
  have f8 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_10 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 1) (m : No r 1 false 0 6 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact18 h; have f3 := fact19 n
  have f4 := fact6 m; have f5 := fact7 q; have f6 := fact8 q; have f7 := fact9 q
  have f8 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_11 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 1) : False := by
  have f0 := fact20 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact21 h
  have f4 := fact3 h; have f5 := fact12 h; have f6 := fact14 h; have f7 := fact22 h
  have f8 := fact23 n; have f9 := fact24 n; have f10 := fact7 q; have f11 := fact8 q
  have f12 := fact9 q; have f13 := fact25 p; have f14 := fact26 p; have f15 := fact27 p
  have f16 := fact10 p; have f17 := fact28 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_12 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 1) (m : No r 1 false 0 6 2) : False := by
  have f0 := fact1 h; have f1 := fact29 h; have f2 := fact21 h; have f3 := fact22 h
  have f4 := fact23 n; have f5 := fact24 n; have f6 := fact15 m; have f7 := fact7 q
  have f8 := fact30 q; have f9 := fact8 q; have f10 := fact31 p; have f11 := fact27 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_13 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 1) (m : No r 1 false 0 6 3) : False := by
  have f0 := fact20 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact14 h; have f6 := fact23 n; have f7 := fact32 m
  have f8 := fact7 q; have f9 := fact8 q; have f10 := fact26 p; have f11 := fact27 p
  have f12 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_20 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (m : No r 1 false 0 6 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact6 m; have f6 := fact7 q; have f7 := fact8 q; have f8 := fact9 q
  have f9 := fact33 p; have f10 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_21 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 2) (m : No r 1 false 0 6 1) : False := by
  have f0 := fact20 h; have f1 := fact29 h; have f2 := fact14 h; have f3 := fact34 n
  have f4 := fact35 n; have f5 := fact13 m; have f6 := fact7 q; have f7 := fact8 q
  have f8 := fact26 p; have f9 := fact27 p; have f10 := fact10 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_22 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 2) (m : No r 1 false 0 6 2) : False := by
  have f0 := fact20 h; have f1 := fact29 h; have f2 := fact14 h; have f3 := fact34 n
  have f4 := fact35 n; have f5 := fact15 m; have f6 := fact7 q; have f7 := fact8 q
  have f8 := fact31 p; have f9 := fact26 p; have f10 := fact27 p; have f11 := fact10 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_23 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 2) (m : No r 1 false 0 6 3) : False := by
  have f0 := fact1 h; have f1 := fact17 h; have f2 := fact3 h; have f3 := fact12 h
  have f4 := fact34 n; have f5 := fact32 m; have f6 := fact7 q; have f7 := fact25 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_31 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 3) (m : No r 1 false 0 6 1) : False := by
  have f0 := fact1 h; have f1 := fact17 h; have f2 := fact29 h; have f3 := fact36 h
  have f4 := fact3 h; have f5 := fact4 h; have f6 := fact37 n; have f7 := fact13 m
  have f8 := fact7 q; have f9 := fact30 q; have f10 := fact8 q; have f11 := fact9 q
  have f12 := fact25 p; have f13 := fact33 p; have f14 := fact38 p; have f15 := fact39 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_32 {r : Register} (h : Frame r 1 false 0) (n : No r 1 false 0 5 3) (m : No r 1 false 0 6 2) : False := by
  have f0 := fact29 h; have f1 := fact14 h; have f2 := fact40 n; have f3 := fact15 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_33 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 3) : False := by
  have f0 := fact1 h; have f1 := fact17 h; have f2 := fact29 h; have f3 := fact3 h
  have f4 := fact37 n; have f5 := fact7 q; have f6 := fact8 q; have f7 := fact9 q
  have f8 := fact25 p; have f9 := fact39 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_00 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (m : No r 1 false 0 6 0) : False := by
  have f0 := fact12 h; have f1 := fact14 h; have f2 := fact6 m; have f3 := fact41 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_01 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 0) (m : No r 1 false 0 6 1) : False := by
  have f0 := fact0 h; have f1 := fact18 h; have f2 := fact21 h; have f3 := fact5 n
  have f4 := fact13 m; have f5 := fact41 q; have f6 := fact25 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_02 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 0) (m : No r 1 false 0 6 2) : False := by
  have f0 := fact16 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact21 h
  have f4 := fact3 h; have f5 := fact5 n; have f6 := fact15 m; have f7 := fact42 q
  have f8 := fact31 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_03 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 4) : False := by
  have f0 := fact16 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact21 h
  have f4 := fact3 h; have f5 := fact41 q; have f6 := fact25 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_12 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (m : No r 1 false 0 6 2) : False := by
  have f0 := fact16 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact21 h
  have f4 := fact3 h; have f5 := fact15 m; have f6 := fact42 q; have f7 := fact43 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_21 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 2) (m : No r 1 false 0 6 1) : False := by
  have f0 := fact16 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact21 h
  have f4 := fact3 h; have f5 := fact34 n; have f6 := fact13 m; have f7 := fact42 q
  have f8 := fact43 q; have f9 := fact25 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_22 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 2) (m : No r 1 false 0 6 2) : False := by
  have f0 := fact16 h; have f1 := fact17 h; have f2 := fact2 h; have f3 := fact21 h
  have f4 := fact3 h; have f5 := fact34 n; have f6 := fact15 m; have f7 := fact42 q
  have f8 := fact31 p; have f9 := fact25 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_32 {r : Register} (h : Frame r 1 false 0) (n : No r 1 false 0 5 3) (m : No r 1 false 0 6 2) : False := by
  have f0 := fact29 h; have f1 := fact14 h; have f2 := fact40 n; have f3 := fact15 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_00 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 4) (m : No r 1 false 0 6 0) : False := by
  have f0 := fact0 h; have f1 := fact44 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact6 m; have f6 := fact45 q; have f7 := fact46 q
  have f8 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_01 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 0) (m : No r 1 false 0 6 1) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact18 h
  have f4 := fact36 h; have f5 := fact2 h; have f6 := fact12 h; have f7 := fact5 n
  have f8 := fact47 n; have f9 := fact13 m; have f10 := fact46 q; have f11 := fact48 q
  have f12 := fact25 p; have f13 := fact39 p; have f14 := fact49 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_02 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (m : No r 1 false 0 6 2) : False := by
  have f0 := fact14 h; have f1 := fact15 m; have f2 := fact46 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_03 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 0) (m : No r 1 false 0 6 3) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact17 h
  have f4 := fact18 h; have f5 := fact36 h; have f6 := fact2 h; have f7 := fact21 h
  have f8 := fact3 h; have f9 := fact12 h; have f10 := fact5 n; have f11 := fact32 m
  have f12 := fact50 q; have f13 := fact51 q; have f14 := fact46 q; have f15 := fact48 q
  have f16 := fact31 p; have f17 := fact25 p; have f18 := fact10 p; have f19 := fact38 p
  have f20 := fact39 p; have f21 := fact49 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_11 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 1) (m : No r 1 false 0 6 1) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact17 h
  have f4 := fact18 h; have f5 := fact2 h; have f6 := fact3 h; have f7 := fact12 h
  have f8 := fact23 n; have f9 := fact13 m; have f10 := fact46 q; have f11 := fact48 q
  have f12 := fact27 p; have f13 := fact10 p; have f14 := fact28 p; have f15 := fact38 p
  have f16 := fact39 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_13 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 1) (m : No r 1 false 0 6 3) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact17 h
  have f4 := fact18 h; have f5 := fact2 h; have f6 := fact3 h; have f7 := fact12 h
  have f8 := fact4 h; have f9 := fact23 n; have f10 := fact32 m; have f11 := fact45 q
  have f12 := fact46 q; have f13 := fact48 q; have f14 := fact31 p; have f15 := fact27 p
  have f16 := fact10 p; have f17 := fact38 p; have f18 := fact39 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_21 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 2) : False := by
  have f0 := fact16 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact11 h
  have f4 := fact12 h; have f5 := fact34 n; have f6 := fact46 q; have f7 := fact10 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_31 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 3) (m : No r 1 false 0 6 1) : False := by
  have f0 := fact0 h; have f1 := fact16 h; have f2 := fact1 h; have f3 := fact17 h
  have f4 := fact18 h; have f5 := fact2 h; have f6 := fact3 h; have f7 := fact37 n
  have f8 := fact52 n; have f9 := fact13 m; have f10 := fact46 q; have f11 := fact48 q
  have f12 := fact27 p; have f13 := fact10 p; have f14 := fact28 p; have f15 := fact38 p
  have f16 := fact39 p; have f17 := fact49 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_33 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 3) (m : No r 1 false 0 6 3) : False := by
  have f0 := fact0 h; have f1 := fact44 h; have f2 := fact16 h; have f3 := fact1 h
  have f4 := fact53 h; have f5 := fact18 h; have f6 := fact36 h; have f7 := fact2 h
  have f8 := fact21 h; have f9 := fact3 h; have f10 := fact37 n; have f11 := fact32 m
  have f12 := fact50 q; have f13 := fact46 q; have f14 := fact48 q; have f15 := fact27 p
  have f16 := fact10 p; have f17 := fact28 p; have f18 := fact38 p; have f19 := fact39 p
  have f20 := fact49 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_00 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (m : No r 1 false 0 6 0) : False := by
  have f0 := fact14 h; have f1 := fact6 m; have f2 := fact54 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_01 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 4) (n : No r 1 false 0 5 0) (m : No r 1 false 0 6 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact18 h; have f3 := fact5 n
  have f4 := fact13 m; have f5 := fact55 q; have f6 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_02 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 4) : False := by
  have f0 := fact16 h; have f1 := fact1 h; have f2 := fact17 h; have f3 := fact2 h
  have f4 := fact3 h; have f5 := fact55 q; have f6 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_32 {r : Register} (h : Frame r 1 false 0) (n : No r 1 false 0 5 3) (m : No r 1 false 0 6 2) : False := by
  have f0 := fact29 h; have f1 := fact14 h; have f2 := fact40 n; have f3 := fact15 m
  clear * - f0 f1 f2 f3
  close_case

private theorem case_p00 {r : Register} (h : Frame r 1 false 0) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) false i.val).contains r false 0) (h4 : (shape r false 1 (decide (orientation false 1 ≠ 1)) false 4).contains r false 0) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) false 5).contains r false 0 ∨ (shape r false 1 (decide (orientation false 1 ≠ 1)) false 6).contains r false 0 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p00_0_00 h q p n m
    · exact cell_p00_0_01 h q n m
    · exact cell_p00_0_02 h q n m
    · exact cell_p00_0_03 h q p n
    · exact cell_p00_0_10 h q p n m
    · exact cell_p00_0_11 h q p n
    · exact cell_p00_0_12 h q p n m
    · exact cell_p00_0_13 h q p n m
    · exact cell_p00_0_20 h q p m
    · exact cell_p00_0_21 h q p n m
    · exact cell_p00_0_22 h q p n m
    · exact cell_p00_0_23 h q p n m
    · exact cell_p00_0_20 h q p m
    · exact cell_p00_0_31 h q p n m
    · exact cell_p00_0_32 h n m
    · exact cell_p00_0_33 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p00_1_00 h q m
    · exact cell_p00_1_01 h q p n m
    · exact cell_p00_1_02 h q p n m
    · exact cell_p00_1_03 h q p
    · exact cell_p00_1_00 h q m
    · exact cell_p00_1_03 h q p
    · exact cell_p00_1_12 h q m
    · exact cell_p00_1_03 h q p
    · exact cell_p00_1_00 h q m
    · exact cell_p00_1_21 h q p n m
    · exact cell_p00_1_22 h q p n m
    · exact cell_p00_1_03 h q p
    · exact cell_p00_1_00 h q m
    · exact cell_p00_1_03 h q p
    · exact cell_p00_1_32 h n m
    · exact cell_p00_1_03 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p00_2_00 h q p m
    · exact cell_p00_2_01 h q p n m
    · exact cell_p00_2_02 h q m
    · exact cell_p00_2_03 h q p n m
    · exact cell_p00_2_00 h q p m
    · exact cell_p00_2_11 h q p n m
    · exact cell_p00_2_02 h q m
    · exact cell_p00_2_13 h q p n m
    · exact cell_p00_2_00 h q p m
    · exact cell_p00_2_21 h q p n
    · exact cell_p00_2_02 h q m
    · exact cell_p00_2_21 h q p n
    · exact cell_p00_2_00 h q p m
    · exact cell_p00_2_31 h q p n m
    · exact cell_p00_2_02 h q m
    · exact cell_p00_2_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p00_3_00 h q m
    · exact cell_p00_3_01 h q p n m
    · exact cell_p00_3_02 h q p
    · exact cell_p00_3_02 h q p
    · exact cell_p00_3_00 h q m
    · exact cell_p00_3_02 h q p
    · exact cell_p00_3_02 h q p
    · exact cell_p00_3_02 h q p
    · exact cell_p00_3_00 h q m
    · exact cell_p00_3_02 h q p
    · exact cell_p00_3_02 h q p
    · exact cell_p00_3_02 h q p
    · exact cell_p00_3_00 h q m
    · exact cell_p00_3_02 h q p
    · exact cell_p00_3_32 h n m
    · exact cell_p00_3_02 h q p

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_00 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (m : No r 1 false 1 6 0) : False := by
  have f0 := fact56 h; have f1 := fact57 h; have f2 := fact58 h; have f3 := fact59 h
  have f4 := fact60 h; have f5 := fact61 h; have f6 := fact62 h; have f7 := fact63 m
  have f8 := fact64 q; have f9 := fact65 q; have f10 := fact66 q; have f11 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_01 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 5 0) : False := by
  have f0 := fact56 h; have f1 := fact57 h; have f2 := fact58 h; have f3 := fact59 h
  have f4 := fact60 h; have f5 := fact61 h; have f6 := fact68 h; have f7 := fact69 n
  have f8 := fact64 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_02 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 5 0) (m : No r 1 false 1 6 2) : False := by
  have f0 := fact58 h; have f1 := fact59 h; have f2 := fact61 h; have f3 := fact62 h
  have f4 := fact69 n; have f5 := fact70 m; have f6 := fact64 q; have f7 := fact71 q
  have f8 := fact65 q; have f9 := fact66 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_10 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 1) (m : No r 1 false 1 6 0) : False := by
  have f0 := fact72 h; have f1 := fact57 h; have f2 := fact58 h; have f3 := fact59 h
  have f4 := fact73 h; have f5 := fact60 h; have f6 := fact61 h; have f7 := fact74 n
  have f8 := fact63 m; have f9 := fact65 q; have f10 := fact66 q; have f11 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_11 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 1) (m : No r 1 false 1 6 1) : False := by
  have f0 := fact72 h; have f1 := fact58 h; have f2 := fact59 h; have f3 := fact61 h
  have f4 := fact75 n; have f5 := fact76 n; have f6 := fact77 m; have f7 := fact64 q
  have f8 := fact71 q; have f9 := fact65 q; have f10 := fact66 q; have f11 := fact78 p
  have f12 := fact79 p; have f13 := fact80 p; have f14 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_12 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 1) (m : No r 1 false 1 6 2) : False := by
  have f0 := fact58 h; have f1 := fact59 h; have f2 := fact61 h; have f3 := fact76 n
  have f4 := fact70 m; have f5 := fact64 q; have f6 := fact65 q; have f7 := fact66 q
  have f8 := fact80 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_13 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 1) (m : No r 1 false 1 6 3) : False := by
  have f0 := fact72 h; have f1 := fact56 h; have f2 := fact57 h; have f3 := fact58 h
  have f4 := fact59 h; have f5 := fact60 h; have f6 := fact61 h; have f7 := fact81 h
  have f8 := fact75 n; have f9 := fact82 m; have f10 := fact64 q; have f11 := fact65 q
  have f12 := fact79 p; have f13 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_21 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 2) : False := by
  have f0 := fact72 h; have f1 := fact57 h; have f2 := fact58 h; have f3 := fact59 h
  have f4 := fact60 h; have f5 := fact61 h; have f6 := fact68 h; have f7 := fact83 n
  have f8 := fact84 n; have f9 := fact64 q; have f10 := fact65 q; have f11 := fact80 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_22 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 2) (m : No r 1 false 1 6 2) : False := by
  have f0 := fact58 h; have f1 := fact59 h; have f2 := fact61 h; have f3 := fact84 n
  have f4 := fact70 m; have f5 := fact64 q; have f6 := fact65 q; have f7 := fact66 q
  have f8 := fact80 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_23 {r : Register} (h : Frame r 1 false 1) (n : No r 1 false 1 5 2) (m : No r 1 false 1 6 3) : False := by
  have f0 := fact72 h; have f1 := fact57 h; have f2 := fact58 h; have f3 := fact59 h
  have f4 := fact60 h; have f5 := fact61 h; have f6 := fact68 h; have f7 := fact83 n
  have f8 := fact82 m; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_31 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 3) (m : No r 1 false 1 6 1) : False := by
  have f0 := fact72 h; have f1 := fact58 h; have f2 := fact59 h; have f3 := fact61 h
  have f4 := fact85 n; have f5 := fact86 n; have f6 := fact77 m; have f7 := fact64 q
  have f8 := fact71 q; have f9 := fact66 q; have f10 := fact78 p; have f11 := fact79 p
  have f12 := fact67 p; have f13 := fact87 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_32 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 5 3) (m : No r 1 false 1 6 2) : False := by
  have f0 := fact72 h; have f1 := fact57 h; have f2 := fact58 h; have f3 := fact59 h
  have f4 := fact73 h; have f5 := fact60 h; have f6 := fact61 h; have f7 := fact85 n
  have f8 := fact70 m; have f9 := fact66 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_33 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 3) : False := by
  have f0 := fact72 h; have f1 := fact56 h; have f2 := fact57 h; have f3 := fact58 h
  have f4 := fact59 h; have f5 := fact60 h; have f6 := fact61 h; have f7 := fact81 h
  have f8 := fact86 n; have f9 := fact64 q; have f10 := fact71 q; have f11 := fact65 q
  have f12 := fact66 q; have f13 := fact79 p; have f14 := fact88 p; have f15 := fact67 p
  have f16 := fact89 p; have f17 := fact87 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_00 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 4) : False := by
  have f0 := fact72 h; have f1 := fact57 h; have f2 := fact58 h; have f3 := fact60 h
  have f4 := fact61 h; have f5 := fact81 h; have f6 := fact90 q; have f7 := fact91 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_02 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (m : No r 1 false 1 6 2) : False := by
  have f0 := fact72 h; have f1 := fact57 h; have f2 := fact58 h; have f3 := fact73 h
  have f4 := fact60 h; have f5 := fact61 h; have f6 := fact81 h; have f7 := fact70 m
  have f8 := fact92 q; have f9 := fact93 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_00 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (m : No r 1 false 1 6 0) : False := by
  have f0 := fact56 h; have f1 := fact57 h; have f2 := fact58 h; have f3 := fact59 h
  have f4 := fact60 h; have f5 := fact61 h; have f6 := fact63 m; have f7 := fact94 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_01 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 0) (m : No r 1 false 1 6 1) : False := by
  have f0 := fact56 h; have f1 := fact57 h; have f2 := fact58 h; have f3 := fact59 h
  have f4 := fact60 h; have f5 := fact61 h; have f6 := fact68 h; have f7 := fact69 n
  have f8 := fact95 n; have f9 := fact77 m; have f10 := fact96 q; have f11 := fact97 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_02 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (m : No r 1 false 1 6 2) : False := by
  have f0 := fact57 h; have f1 := fact58 h; have f2 := fact59 h; have f3 := fact60 h
  have f4 := fact61 h; have f5 := fact70 m; have f6 := fact96 q; have f7 := fact98 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_03 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 0) (m : No r 1 false 1 6 3) : False := by
  have f0 := fact99 h; have f1 := fact56 h; have f2 := fact57 h; have f3 := fact58 h
  have f4 := fact59 h; have f5 := fact60 h; have f6 := fact61 h; have f7 := fact68 h
  have f8 := fact69 n; have f9 := fact82 m; have f10 := fact94 q; have f11 := fact96 q
  have f12 := fact98 q; have f13 := fact91 p; have f14 := fact87 p; have f15 := fact97 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_11 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 1) (m : No r 1 false 1 6 1) : False := by
  have f0 := fact56 h; have f1 := fact57 h; have f2 := fact58 h; have f3 := fact59 h
  have f4 := fact60 h; have f5 := fact61 h; have f6 := fact75 n; have f7 := fact77 m
  have f8 := fact100 q; have f9 := fact96 q; have f10 := fact98 q; have f11 := fact101 p
  have f12 := fact87 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_13 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 1) (m : No r 1 false 1 6 3) : False := by
  have f0 := fact99 h; have f1 := fact56 h; have f2 := fact57 h; have f3 := fact58 h
  have f4 := fact60 h; have f5 := fact61 h; have f6 := fact75 n; have f7 := fact82 m
  have f8 := fact100 q; have f9 := fact96 q; have f10 := fact97 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_21 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (n : No r 1 false 1 5 2) : False := by
  have f0 := fact72 h; have f1 := fact57 h; have f2 := fact58 h; have f3 := fact59 h
  have f4 := fact60 h; have f5 := fact61 h; have f6 := fact68 h; have f7 := fact83 n
  have f8 := fact96 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_23 {r : Register} (h : Frame r 1 false 1) (n : No r 1 false 1 5 2) (m : No r 1 false 1 6 3) : False := by
  have f0 := fact72 h; have f1 := fact57 h; have f2 := fact58 h; have f3 := fact59 h
  have f4 := fact60 h; have f5 := fact61 h; have f6 := fact68 h; have f7 := fact83 n
  have f8 := fact82 m; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_31 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 3) (m : No r 1 false 1 6 1) : False := by
  have f0 := fact56 h; have f1 := fact57 h; have f2 := fact58 h; have f3 := fact59 h
  have f4 := fact60 h; have f5 := fact61 h; have f6 := fact86 n; have f7 := fact102 n
  have f8 := fact77 m; have f9 := fact100 q; have f10 := fact96 q; have f11 := fact98 q
  have f12 := fact101 p; have f13 := fact87 p; have f14 := fact97 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_33 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 4) (n : No r 1 false 1 5 3) (m : No r 1 false 1 6 3) : False := by
  have f0 := fact72 h; have f1 := fact56 h; have f2 := fact57 h; have f3 := fact58 h
  have f4 := fact59 h; have f5 := fact73 h; have f6 := fact60 h; have f7 := fact61 h
  have f8 := fact86 n; have f9 := fact82 m; have f10 := fact103 q; have f11 := fact100 q
  have f12 := fact96 q; have f13 := fact98 q; have f14 := fact101 p; have f15 := fact67 p
  have f16 := fact87 p; have f17 := fact97 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_00 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 4) : False := by
  have f0 := fact72 h; have f1 := fact57 h; have f2 := fact58 h; have f3 := fact59 h
  have f4 := fact60 h; have f5 := fact61 h; have f6 := fact104 q; have f7 := fact67 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_02 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (m : No r 1 false 1 6 2) : False := by
  have f0 := fact57 h; have f1 := fact58 h; have f2 := fact59 h; have f3 := fact60 h
  have f4 := fact61 h; have f5 := fact70 m; have f6 := fact104 q; have f7 := fact105 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

private theorem case_p01 {r : Register} (h : Frame r 1 false 1) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) false i.val).contains r false 1) (h4 : (shape r false 1 (decide (orientation false 1 ≠ 1)) false 4).contains r false 1) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) false 5).contains r false 1 ∨ (shape r false 1 (decide (orientation false 1 ≠ 1)) false 6).contains r false 1 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p01_0_00 h q p m
    · exact cell_p01_0_01 h q n
    · exact cell_p01_0_02 h q n m
    · exact cell_p01_0_01 h q n
    · exact cell_p01_0_10 h q p n m
    · exact cell_p01_0_11 h q p n m
    · exact cell_p01_0_12 h q p n m
    · exact cell_p01_0_13 h q p n m
    · exact cell_p01_0_00 h q p m
    · exact cell_p01_0_21 h q p n
    · exact cell_p01_0_22 h q p n m
    · exact cell_p01_0_23 h n m
    · exact cell_p01_0_00 h q p m
    · exact cell_p01_0_31 h q p n m
    · exact cell_p01_0_32 h q n m
    · exact cell_p01_0_33 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_02 h q m
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_02 h q m
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_02 h q m
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_00 h q p
    · exact cell_p01_1_02 h q m
    · exact cell_p01_1_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p01_2_00 h q m
    · exact cell_p01_2_01 h q p n m
    · exact cell_p01_2_02 h q m
    · exact cell_p01_2_03 h q p n m
    · exact cell_p01_2_00 h q m
    · exact cell_p01_2_11 h q p n m
    · exact cell_p01_2_02 h q m
    · exact cell_p01_2_13 h q p n m
    · exact cell_p01_2_00 h q m
    · exact cell_p01_2_21 h q n
    · exact cell_p01_2_02 h q m
    · exact cell_p01_2_23 h n m
    · exact cell_p01_2_00 h q m
    · exact cell_p01_2_31 h q p n m
    · exact cell_p01_2_02 h q m
    · exact cell_p01_2_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p01_3_00 h q p
    · exact cell_p01_3_00 h q p
    · exact cell_p01_3_02 h q m
    · exact cell_p01_3_00 h q p
    · exact cell_p01_3_00 h q p
    · exact cell_p01_3_00 h q p
    · exact cell_p01_3_02 h q m
    · exact cell_p01_3_00 h q p
    · exact cell_p01_3_00 h q p
    · exact cell_p01_3_00 h q p
    · exact cell_p01_3_02 h q m
    · exact cell_p01_3_00 h q p
    · exact cell_p01_3_00 h q p
    · exact cell_p01_3_00 h q p
    · exact cell_p01_3_02 h q m
    · exact cell_p01_3_00 h q p

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_00 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (m : No r 1 false 2 6 0) : False := by
  have f0 := fact106 h; have f1 := fact107 h; have f2 := fact108 h; have f3 := fact109 m
  have f4 := fact110 q; have f5 := fact111 q; have f6 := fact112 q; have f7 := fact113 p
  have f8 := fact114 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_01 {r : Register} (h : Frame r 1 false 2) (n : No r 1 false 2 5 0) (m : No r 1 false 2 6 1) : False := by
  have f0 := fact106 h; have f1 := fact115 h; have f2 := fact108 h; have f3 := fact116 h
  have f4 := fact117 n; have f5 := fact118 m; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_02 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (n : No r 1 false 2 5 0) (m : No r 1 false 2 6 2) : False := by
  have f0 := fact119 h; have f1 := fact117 n; have f2 := fact120 m; have f3 := fact110 q
  have f4 := fact111 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_03 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 0) : False := by
  have f0 := fact106 h; have f1 := fact115 h; have f2 := fact107 h; have f3 := fact121 h
  have f4 := fact122 h; have f5 := fact117 n; have f6 := fact110 q; have f7 := fact113 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_11 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 1) (m : No r 1 false 2 6 1) : False := by
  have f0 := fact106 h; have f1 := fact107 h; have f2 := fact123 h; have f3 := fact108 h
  have f4 := fact124 h; have f5 := fact125 n; have f6 := fact126 n; have f7 := fact118 m
  have f8 := fact111 q; have f9 := fact112 q; have f10 := fact127 p; have f11 := fact113 p
  have f12 := fact128 p; have f13 := fact129 p; have f14 := fact130 p; have f15 := fact131 p
  have f16 := fact114 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_12 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 1) (m : No r 1 false 2 6 2) : False := by
  have f0 := fact107 h; have f1 := fact123 h; have f2 := fact108 h; have f3 := fact124 h
  have f4 := fact126 n; have f5 := fact120 m; have f6 := fact111 q; have f7 := fact112 q
  have f8 := fact131 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_13 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 1) (m : No r 1 false 2 6 3) : False := by
  have f0 := fact106 h; have f1 := fact107 h; have f2 := fact123 h; have f3 := fact108 h
  have f4 := fact132 h; have f5 := fact124 h; have f6 := fact125 n; have f7 := fact133 m
  have f8 := fact110 q; have f9 := fact111 q; have f10 := fact112 q; have f11 := fact127 p
  have f12 := fact113 p; have f13 := fact128 p; have f14 := fact130 p; have f15 := fact114 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_21 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 2) : False := by
  have f0 := fact134 h; have f1 := fact106 h; have f2 := fact115 h; have f3 := fact107 h
  have f4 := fact121 h; have f5 := fact122 h; have f6 := fact135 n; have f7 := fact136 n
  have f8 := fact110 q; have f9 := fact111 q; have f10 := fact113 p; have f11 := fact131 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_22 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 2) (m : No r 1 false 2 6 2) : False := by
  have f0 := fact134 h; have f1 := fact107 h; have f2 := fact136 n; have f3 := fact120 m
  have f4 := fact111 q; have f5 := fact112 q; have f6 := fact131 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_23 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 2) (m : No r 1 false 2 6 3) : False := by
  have f0 := fact106 h; have f1 := fact115 h; have f2 := fact107 h; have f3 := fact121 h
  have f4 := fact122 h; have f5 := fact135 n; have f6 := fact133 m; have f7 := fact110 q
  have f8 := fact113 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_31 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 3) : False := by
  have f0 := fact134 h; have f1 := fact106 h; have f2 := fact107 h; have f3 := fact108 h
  have f4 := fact137 n; have f5 := fact110 q; have f6 := fact111 q; have f7 := fact112 q
  have f8 := fact127 p; have f9 := fact113 p; have f10 := fact138 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_32 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 3) (m : No r 1 false 2 6 2) : False := by
  have f0 := fact134 h; have f1 := fact119 h; have f2 := fact139 n; have f3 := fact120 m
  have f4 := fact110 q; have f5 := fact113 p; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_00 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (m : No r 1 false 2 6 0) : False := by
  have f0 := fact122 h; have f1 := fact119 h; have f2 := fact109 m; have f3 := fact140 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_01 {r : Register} (h : Frame r 1 false 2) (n : No r 1 false 2 5 0) (m : No r 1 false 2 6 1) : False := by
  have f0 := fact106 h; have f1 := fact115 h; have f2 := fact108 h; have f3 := fact116 h
  have f4 := fact117 n; have f5 := fact118 m; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_02 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 0) (m : No r 1 false 2 6 2) : False := by
  have f0 := fact106 h; have f1 := fact115 h; have f2 := fact108 h; have f3 := fact116 h
  have f4 := fact132 h; have f5 := fact117 n; have f6 := fact120 m; have f7 := fact141 q
  have f8 := fact127 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_03 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 4) : False := by
  have f0 := fact106 h; have f1 := fact115 h; have f2 := fact108 h; have f3 := fact116 h
  have f4 := fact132 h; have f5 := fact140 q; have f6 := fact113 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_12 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (m : No r 1 false 2 6 2) : False := by
  have f0 := fact106 h; have f1 := fact115 h; have f2 := fact108 h; have f3 := fact116 h
  have f4 := fact132 h; have f5 := fact120 m; have f6 := fact141 q; have f7 := fact142 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_21 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 2) (m : No r 1 false 2 6 1) : False := by
  have f0 := fact106 h; have f1 := fact115 h; have f2 := fact108 h; have f3 := fact116 h
  have f4 := fact132 h; have f5 := fact135 n; have f6 := fact118 m; have f7 := fact141 q
  have f8 := fact142 q; have f9 := fact113 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_32 {r : Register} (h : Frame r 1 false 2) (n : No r 1 false 2 5 3) (m : No r 1 false 2 6 2) : False := by
  have f0 := fact143 h; have f1 := fact119 h; have f2 := fact139 n; have f3 := fact120 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_00 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (m : No r 1 false 2 6 0) : False := by
  have f0 := fact106 h; have f1 := fact115 h; have f2 := fact107 h; have f3 := fact108 h
  have f4 := fact116 h; have f5 := fact109 m; have f6 := fact144 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_01 {r : Register} (h : Frame r 1 false 2) (n : No r 1 false 2 5 0) (m : No r 1 false 2 6 1) : False := by
  have f0 := fact106 h; have f1 := fact115 h; have f2 := fact108 h; have f3 := fact116 h
  have f4 := fact117 n; have f5 := fact118 m; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_02 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (m : No r 1 false 2 6 2) : False := by
  have f0 := fact119 h; have f1 := fact120 m; have f2 := fact145 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_03 {r : Register} (h : Frame r 1 false 2) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 0) (m : No r 1 false 2 6 3) : False := by
  have f0 := fact134 h; have f1 := fact115 h; have f2 := fact107 h; have f3 := fact116 h
  have f4 := fact122 h; have f5 := fact117 n; have f6 := fact133 m; have f7 := fact146 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_11 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (n : No r 1 false 2 5 1) : False := by
  have f0 := fact134 h; have f1 := fact123 h; have f2 := fact143 h; have f3 := fact108 h
  have f4 := fact124 h; have f5 := fact125 n; have f6 := fact147 q; have f7 := fact145 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_13 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (n : No r 1 false 2 5 1) (m : No r 1 false 2 6 3) : False := by
  have f0 := fact134 h; have f1 := fact123 h; have f2 := fact143 h; have f3 := fact108 h
  have f4 := fact124 h; have f5 := fact125 n; have f6 := fact133 m; have f7 := fact147 q
  have f8 := fact145 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_21 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 2) : False := by
  have f0 := fact106 h; have f1 := fact115 h; have f2 := fact107 h; have f3 := fact121 h
  have f4 := fact122 h; have f5 := fact135 n; have f6 := fact145 q; have f7 := fact114 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_31 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 3) (m : No r 1 false 2 6 1) : False := by
  have f0 := fact106 h; have f1 := fact107 h; have f2 := fact108 h; have f3 := fact137 n
  have f4 := fact148 n; have f5 := fact118 m; have f6 := fact144 q; have f7 := fact145 q
  have f8 := fact149 q; have f9 := fact127 p; have f10 := fact113 p; have f11 := fact150 p
  have f12 := fact138 p; have f13 := fact146 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_33 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 4) (n : No r 1 false 2 5 3) (m : No r 1 false 2 6 3) : False := by
  have f0 := fact134 h; have f1 := fact106 h; have f2 := fact107 h; have f3 := fact108 h
  have f4 := fact137 n; have f5 := fact133 m; have f6 := fact151 q; have f7 := fact145 q
  have f8 := fact149 q; have f9 := fact127 p; have f10 := fact113 p; have f11 := fact138 p
  have f12 := fact146 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_00 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (m : No r 1 false 2 6 0) : False := by
  have f0 := fact119 h; have f1 := fact109 m; have f2 := fact152 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_01 {r : Register} (h : Frame r 1 false 2) (n : No r 1 false 2 5 0) (m : No r 1 false 2 6 1) : False := by
  have f0 := fact106 h; have f1 := fact115 h; have f2 := fact108 h; have f3 := fact116 h
  have f4 := fact117 n; have f5 := fact118 m; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_02 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 4) : False := by
  have f0 := fact106 h; have f1 := fact115 h; have f2 := fact107 h; have f3 := fact108 h
  have f4 := fact116 h; have f5 := fact153 q; have f6 := fact114 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_32 {r : Register} (h : Frame r 1 false 2) (n : No r 1 false 2 5 3) (m : No r 1 false 2 6 2) : False := by
  have f0 := fact143 h; have f1 := fact119 h; have f2 := fact139 n; have f3 := fact120 m
  clear * - f0 f1 f2 f3
  close_case

private theorem case_p02 {r : Register} (h : Frame r 1 false 2) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) false i.val).contains r false 2) (h4 : (shape r false 1 (decide (orientation false 1 ≠ 1)) false 4).contains r false 2) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) false 5).contains r false 2 ∨ (shape r false 1 (decide (orientation false 1 ≠ 1)) false 6).contains r false 2 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p02_0_00 h q p m
    · exact cell_p02_0_01 h n m
    · exact cell_p02_0_02 h q n m
    · exact cell_p02_0_03 h q p n
    · exact cell_p02_0_00 h q p m
    · exact cell_p02_0_11 h q p n m
    · exact cell_p02_0_12 h q p n m
    · exact cell_p02_0_13 h q p n m
    · exact cell_p02_0_00 h q p m
    · exact cell_p02_0_21 h q p n
    · exact cell_p02_0_22 h q p n m
    · exact cell_p02_0_23 h q p n m
    · exact cell_p02_0_00 h q p m
    · exact cell_p02_0_31 h q p n
    · exact cell_p02_0_32 h q p n m
    · exact cell_p02_0_31 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p02_1_00 h q m
    · exact cell_p02_1_01 h n m
    · exact cell_p02_1_02 h q p n m
    · exact cell_p02_1_03 h q p
    · exact cell_p02_1_00 h q m
    · exact cell_p02_1_03 h q p
    · exact cell_p02_1_12 h q m
    · exact cell_p02_1_03 h q p
    · exact cell_p02_1_00 h q m
    · exact cell_p02_1_21 h q p n m
    · exact cell_p02_1_12 h q m
    · exact cell_p02_1_03 h q p
    · exact cell_p02_1_00 h q m
    · exact cell_p02_1_03 h q p
    · exact cell_p02_1_32 h n m
    · exact cell_p02_1_03 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p02_2_00 h q m
    · exact cell_p02_2_01 h n m
    · exact cell_p02_2_02 h q m
    · exact cell_p02_2_03 h p n m
    · exact cell_p02_2_00 h q m
    · exact cell_p02_2_11 h q n
    · exact cell_p02_2_02 h q m
    · exact cell_p02_2_13 h q n m
    · exact cell_p02_2_00 h q m
    · exact cell_p02_2_21 h q p n
    · exact cell_p02_2_02 h q m
    · exact cell_p02_2_21 h q p n
    · exact cell_p02_2_00 h q m
    · exact cell_p02_2_31 h q p n m
    · exact cell_p02_2_02 h q m
    · exact cell_p02_2_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p02_3_00 h q m
    · exact cell_p02_3_01 h n m
    · exact cell_p02_3_02 h q p
    · exact cell_p02_3_02 h q p
    · exact cell_p02_3_00 h q m
    · exact cell_p02_3_02 h q p
    · exact cell_p02_3_02 h q p
    · exact cell_p02_3_02 h q p
    · exact cell_p02_3_00 h q m
    · exact cell_p02_3_02 h q p
    · exact cell_p02_3_02 h q p
    · exact cell_p02_3_02 h q p
    · exact cell_p02_3_00 h q m
    · exact cell_p02_3_02 h q p
    · exact cell_p02_3_32 h n m
    · exact cell_p02_3_02 h q p

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_00 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (m : No r 1 true 0 6 0) : False := by
  have f0 := fact154 h; have f1 := fact155 h; have f2 := fact156 h; have f3 := fact157 m
  have f4 := fact158 q; have f5 := fact159 q; have f6 := fact160 q; have f7 := fact161 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_01 {r : Register} (h : Frame r 1 true 0) (n : No r 1 true 0 5 0) (m : No r 1 true 0 6 1) : False := by
  have f0 := fact162 h; have f1 := fact163 h; have f2 := fact164 n; have f3 := fact165 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_02 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 5 0) (m : No r 1 true 0 6 2) : False := by
  have f0 := fact166 h; have f1 := fact164 n; have f2 := fact167 m; have f3 := fact158 q
  have f4 := fact159 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_03 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 5 0) : False := by
  have f0 := fact168 h; have f1 := fact154 h; have f2 := fact155 h; have f3 := fact169 h
  have f4 := fact156 h; have f5 := fact170 h; have f6 := fact164 n; have f7 := fact158 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_11 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 1) (m : No r 1 true 0 6 1) : False := by
  have f0 := fact154 h; have f1 := fact155 h; have f2 := fact171 h; have f3 := fact172 h
  have f4 := fact156 h; have f5 := fact170 h; have f6 := fact166 h; have f7 := fact173 h
  have f8 := fact174 h; have f9 := fact175 n; have f10 := fact176 n; have f11 := fact165 m
  have f12 := fact158 q; have f13 := fact177 q; have f14 := fact159 q; have f15 := fact178 p
  have f16 := fact179 p; have f17 := fact180 p; have f18 := fact181 p; have f19 := fact182 p
  have f20 := fact161 p; have f21 := fact183 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_12 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 1) (m : No r 1 true 0 6 2) : False := by
  have f0 := fact154 h; have f1 := fact184 h; have f2 := fact155 h; have f3 := fact163 h
  have f4 := fact172 h; have f5 := fact156 h; have f6 := fact173 h; have f7 := fact174 h
  have f8 := fact175 n; have f9 := fact176 n; have f10 := fact167 m; have f11 := fact158 q
  have f12 := fact177 q; have f13 := fact159 q; have f14 := fact178 p; have f15 := fact182 p
  have f16 := fact161 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_13 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (m : No r 1 true 0 6 3) : False := by
  have f0 := fact154 h; have f1 := fact155 h; have f2 := fact171 h; have f3 := fact156 h
  have f4 := fact185 m; have f5 := fact158 q; have f6 := fact177 q; have f7 := fact159 q
  have f8 := fact160 q; have f9 := fact186 p; have f10 := fact181 p; have f11 := fact161 p
  have f12 := fact183 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_21 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 2) (m : No r 1 true 0 6 1) : False := by
  have f0 := fact162 h; have f1 := fact154 h; have f2 := fact155 h; have f3 := fact171 h
  have f4 := fact163 h; have f5 := fact172 h; have f6 := fact156 h; have f7 := fact170 h
  have f8 := fact166 h; have f9 := fact187 h; have f10 := fact173 h; have f11 := fact188 n
  have f12 := fact189 n; have f13 := fact165 m; have f14 := fact158 q; have f15 := fact177 q
  have f16 := fact159 q; have f17 := fact179 p; have f18 := fact180 p; have f19 := fact181 p
  have f20 := fact182 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_22 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 2) (m : No r 1 true 0 6 2) : False := by
  have f0 := fact154 h; have f1 := fact155 h; have f2 := fact171 h; have f3 := fact172 h
  have f4 := fact156 h; have f5 := fact187 h; have f6 := fact173 h; have f7 := fact189 n
  have f8 := fact167 m; have f9 := fact158 q; have f10 := fact177 q; have f11 := fact159 q
  have f12 := fact182 p; have f13 := fact161 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_23 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 2) (m : No r 1 true 0 6 3) : False := by
  have f0 := fact168 h; have f1 := fact154 h; have f2 := fact155 h; have f3 := fact190 h
  have f4 := fact170 h; have f5 := fact188 n; have f6 := fact185 m; have f7 := fact158 q
  have f8 := fact178 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_31 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 3) (m : No r 1 true 0 6 1) : False := by
  have f0 := fact154 h; have f1 := fact171 h; have f2 := fact170 h; have f3 := fact166 h
  have f4 := fact191 n; have f5 := fact165 m; have f6 := fact158 q; have f7 := fact178 p
  have f8 := fact179 p; have f9 := fact180 p; have f10 := fact181 p; have f11 := fact161 p
  have f12 := fact183 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_32 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 5 3) (m : No r 1 true 0 6 2) : False := by
  have f0 := fact162 h; have f1 := fact154 h; have f2 := fact192 h; have f3 := fact169 h
  have f4 := fact156 h; have f5 := fact193 n; have f6 := fact167 m; have f7 := fact158 q
  have f8 := fact177 q; have f9 := fact160 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_00 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (m : No r 1 true 0 6 0) : False := by
  have f0 := fact170 h; have f1 := fact166 h; have f2 := fact157 m; have f3 := fact194 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_01 {r : Register} (h : Frame r 1 true 0) (n : No r 1 true 0 5 0) (m : No r 1 true 0 6 1) : False := by
  have f0 := fact162 h; have f1 := fact163 h; have f2 := fact164 n; have f3 := fact165 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_02 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 0) (m : No r 1 true 0 6 2) : False := by
  have f0 := fact168 h; have f1 := fact155 h; have f2 := fact169 h; have f3 := fact172 h
  have f4 := fact156 h; have f5 := fact164 n; have f6 := fact167 m; have f7 := fact195 q
  have f8 := fact186 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_03 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 4) : False := by
  have f0 := fact168 h; have f1 := fact155 h; have f2 := fact169 h; have f3 := fact172 h
  have f4 := fact156 h; have f5 := fact194 q; have f6 := fact178 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_12 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (m : No r 1 true 0 6 2) : False := by
  have f0 := fact168 h; have f1 := fact155 h; have f2 := fact169 h; have f3 := fact172 h
  have f4 := fact156 h; have f5 := fact167 m; have f6 := fact195 q; have f7 := fact196 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_21 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 2) (m : No r 1 true 0 6 1) : False := by
  have f0 := fact168 h; have f1 := fact155 h; have f2 := fact169 h; have f3 := fact172 h
  have f4 := fact156 h; have f5 := fact188 n; have f6 := fact165 m; have f7 := fact195 q
  have f8 := fact196 q; have f9 := fact178 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_32 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (n : No r 1 true 0 5 3) (m : No r 1 true 0 6 2) : False := by
  have f0 := fact162 h; have f1 := fact197 h; have f2 := fact154 h; have f3 := fact192 h
  have f4 := fact169 h; have f5 := fact172 h; have f6 := fact156 h; have f7 := fact198 h
  have f8 := fact193 n; have f9 := fact167 m; have f10 := fact196 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_00 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 4) (m : No r 1 true 0 6 0) : False := by
  have f0 := fact154 h; have f1 := fact155 h; have f2 := fact156 h; have f3 := fact157 m
  have f4 := fact199 q; have f5 := fact200 q; have f6 := fact161 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_01 {r : Register} (h : Frame r 1 true 0) (n : No r 1 true 0 5 0) (m : No r 1 true 0 6 1) : False := by
  have f0 := fact162 h; have f1 := fact163 h; have f2 := fact164 n; have f3 := fact165 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_02 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (m : No r 1 true 0 6 2) : False := by
  have f0 := fact166 h; have f1 := fact167 m; have f2 := fact200 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_03 {r : Register} (h : Frame r 1 true 0) (p : Yes r 1 true 0 4) (m : No r 1 true 0 6 3) : False := by
  have f0 := fact184 h; have f1 := fact171 h; have f2 := fact163 h; have f3 := fact156 h
  have f4 := fact185 m; have f5 := fact178 p; have f6 := fact183 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_11 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 1) (m : No r 1 true 0 6 1) : False := by
  have f0 := fact154 h; have f1 := fact155 h; have f2 := fact171 h; have f3 := fact172 h
  have f4 := fact156 h; have f5 := fact170 h; have f6 := fact166 h; have f7 := fact175 n
  have f8 := fact165 m; have f9 := fact201 q; have f10 := fact202 q; have f11 := fact200 q
  have f12 := fact203 q; have f13 := fact182 p; have f14 := fact204 p; have f15 := fact161 p
  have f16 := fact205 p; have f17 := fact206 p; have f18 := fact207 p; have f19 := fact183 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_13 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 4) (m : No r 1 true 0 6 3) : False := by
  have f0 := fact154 h; have f1 := fact155 h; have f2 := fact171 h; have f3 := fact172 h
  have f4 := fact156 h; have f5 := fact198 h; have f6 := fact185 m; have f7 := fact199 q
  have f8 := fact202 q; have f9 := fact200 q; have f10 := fact203 q; have f11 := fact178 p
  have f12 := fact161 p; have f13 := fact205 p; have f14 := fact206 p; have f15 := fact207 p
  have f16 := fact183 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_21 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 2) : False := by
  have f0 := fact154 h; have f1 := fact155 h; have f2 := fact156 h; have f3 := fact170 h
  have f4 := fact188 n; have f5 := fact200 q; have f6 := fact161 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_23 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (n : No r 1 true 0 5 2) (m : No r 1 true 0 6 3) : False := by
  have f0 := fact168 h; have f1 := fact154 h; have f2 := fact155 h; have f3 := fact190 h
  have f4 := fact170 h; have f5 := fact188 n; have f6 := fact185 m; have f7 := fact200 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_31 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 4) (n : No r 1 true 0 5 3) (m : No r 1 true 0 6 1) : False := by
  have f0 := fact154 h; have f1 := fact155 h; have f2 := fact171 h; have f3 := fact172 h
  have f4 := fact156 h; have f5 := fact170 h; have f6 := fact166 h; have f7 := fact208 h
  have f8 := fact191 n; have f9 := fact209 n; have f10 := fact165 m; have f11 := fact201 q
  have f12 := fact202 q; have f13 := fact200 q; have f14 := fact203 q; have f15 := fact204 p
  have f16 := fact161 p; have f17 := fact205 p; have f18 := fact206 p; have f19 := fact207 p
  have f20 := fact183 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_33 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 4) (m : No r 1 true 0 6 3) : False := by
  have f0 := fact154 h; have f1 := fact155 h; have f2 := fact172 h; have f3 := fact156 h
  have f4 := fact198 h; have f5 := fact185 m; have f6 := fact199 q; have f7 := fact202 q
  have f8 := fact200 q; have f9 := fact203 q; have f10 := fact178 p; have f11 := fact161 p
  have f12 := fact207 p; have f13 := fact183 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_00 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (m : No r 1 true 0 6 0) : False := by
  have f0 := fact166 h; have f1 := fact157 m; have f2 := fact210 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_01 {r : Register} (h : Frame r 1 true 0) (n : No r 1 true 0 5 0) (m : No r 1 true 0 6 1) : False := by
  have f0 := fact162 h; have f1 := fact163 h; have f2 := fact164 n; have f3 := fact165 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_02 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 4) : False := by
  have f0 := fact168 h; have f1 := fact154 h; have f2 := fact155 h; have f3 := fact169 h
  have f4 := fact156 h; have f5 := fact211 q; have f6 := fact161 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_32 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 5 3) (m : No r 1 true 0 6 2) : False := by
  have f0 := fact162 h; have f1 := fact154 h; have f2 := fact192 h; have f3 := fact169 h
  have f4 := fact156 h; have f5 := fact193 n; have f6 := fact167 m; have f7 := fact211 q
  have f8 := fact212 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

private theorem case_p10 {r : Register} (h : Frame r 1 true 0) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) false i.val).contains r true 0) (h4 : (shape r false 1 (decide (orientation false 1 ≠ 1)) false 4).contains r true 0) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) false 5).contains r true 0 ∨ (shape r false 1 (decide (orientation false 1 ≠ 1)) false 6).contains r true 0 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p10_0_00 h q p m
    · exact cell_p10_0_01 h n m
    · exact cell_p10_0_02 h q n m
    · exact cell_p10_0_03 h q n
    · exact cell_p10_0_00 h q p m
    · exact cell_p10_0_11 h q p n m
    · exact cell_p10_0_12 h q p n m
    · exact cell_p10_0_13 h q p m
    · exact cell_p10_0_00 h q p m
    · exact cell_p10_0_21 h q p n m
    · exact cell_p10_0_22 h q p n m
    · exact cell_p10_0_23 h q p n m
    · exact cell_p10_0_00 h q p m
    · exact cell_p10_0_31 h q p n m
    · exact cell_p10_0_32 h q n m
    · exact cell_p10_0_13 h q p m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p10_1_00 h q m
    · exact cell_p10_1_01 h n m
    · exact cell_p10_1_02 h q p n m
    · exact cell_p10_1_03 h q p
    · exact cell_p10_1_00 h q m
    · exact cell_p10_1_03 h q p
    · exact cell_p10_1_12 h q m
    · exact cell_p10_1_03 h q p
    · exact cell_p10_1_00 h q m
    · exact cell_p10_1_21 h q p n m
    · exact cell_p10_1_12 h q m
    · exact cell_p10_1_03 h q p
    · exact cell_p10_1_00 h q m
    · exact cell_p10_1_03 h q p
    · exact cell_p10_1_32 h q n m
    · exact cell_p10_1_03 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p10_2_00 h q p m
    · exact cell_p10_2_01 h n m
    · exact cell_p10_2_02 h q m
    · exact cell_p10_2_03 h p m
    · exact cell_p10_2_00 h q p m
    · exact cell_p10_2_11 h q p n m
    · exact cell_p10_2_02 h q m
    · exact cell_p10_2_13 h q p m
    · exact cell_p10_2_00 h q p m
    · exact cell_p10_2_21 h q p n
    · exact cell_p10_2_02 h q m
    · exact cell_p10_2_23 h q n m
    · exact cell_p10_2_00 h q p m
    · exact cell_p10_2_31 h q p n m
    · exact cell_p10_2_02 h q m
    · exact cell_p10_2_33 h q p m
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p10_3_00 h q m
    · exact cell_p10_3_01 h n m
    · exact cell_p10_3_02 h q p
    · exact cell_p10_3_02 h q p
    · exact cell_p10_3_00 h q m
    · exact cell_p10_3_02 h q p
    · exact cell_p10_3_02 h q p
    · exact cell_p10_3_02 h q p
    · exact cell_p10_3_00 h q m
    · exact cell_p10_3_02 h q p
    · exact cell_p10_3_02 h q p
    · exact cell_p10_3_02 h q p
    · exact cell_p10_3_00 h q m
    · exact cell_p10_3_02 h q p
    · exact cell_p10_3_32 h q n m
    · exact cell_p10_3_02 h q p

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_00 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (m : No r 1 true 1 6 0) : False := by
  have f0 := fact213 h; have f1 := fact214 h; have f2 := fact215 h; have f3 := fact216 h
  have f4 := fact217 h; have f5 := fact218 h; have f6 := fact219 m; have f7 := fact220 q
  have f8 := fact221 q; have f9 := fact222 q; have f10 := fact223 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_01 {r : Register} (h : Frame r 1 true 1) (n : No r 1 true 1 5 0) (m : No r 1 true 1 6 1) : False := by
  have f0 := fact224 h; have f1 := fact214 h; have f2 := fact215 h; have f3 := fact225 h
  have f4 := fact217 h; have f5 := fact218 h; have f6 := fact226 n; have f7 := fact227 m
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_02 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 5 0) (m : No r 1 true 1 6 2) : False := by
  have f0 := fact214 h; have f1 := fact216 h; have f2 := fact217 h; have f3 := fact228 h
  have f4 := fact226 n; have f5 := fact229 m; have f6 := fact220 q; have f7 := fact230 q
  have f8 := fact221 q; have f9 := fact222 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_03 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 5 0) : False := by
  have f0 := fact213 h; have f1 := fact214 h; have f2 := fact215 h; have f3 := fact216 h
  have f4 := fact217 h; have f5 := fact218 h; have f6 := fact231 h; have f7 := fact226 n
  have f8 := fact220 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_10 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 1) (m : No r 1 true 1 6 0) : False := by
  have f0 := fact224 h; have f1 := fact214 h; have f2 := fact215 h; have f3 := fact216 h
  have f4 := fact225 h; have f5 := fact217 h; have f6 := fact218 h; have f7 := fact232 n
  have f8 := fact219 m; have f9 := fact221 q; have f10 := fact222 q; have f11 := fact223 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_11 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 1) (m : No r 1 true 1 6 1) : False := by
  have f0 := fact213 h; have f1 := fact214 h; have f2 := fact215 h; have f3 := fact216 h
  have f4 := fact225 h; have f5 := fact217 h; have f6 := fact218 h; have f7 := fact233 h
  have f8 := fact231 h; have f9 := fact228 h; have f10 := fact234 h; have f11 := fact235 h
  have f12 := fact236 n; have f13 := fact237 n; have f14 := fact227 m; have f15 := fact220 q
  have f16 := fact230 q; have f17 := fact221 q; have f18 := fact222 q; have f19 := fact238 p
  have f20 := fact239 p; have f21 := fact240 p; have f22 := fact223 p; have f23 := fact241 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_12 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 1) (m : No r 1 true 1 6 2) : False := by
  have f0 := fact214 h; have f1 := fact216 h; have f2 := fact217 h; have f3 := fact233 h
  have f4 := fact234 h; have f5 := fact235 h; have f6 := fact236 n; have f7 := fact237 n
  have f8 := fact229 m; have f9 := fact220 q; have f10 := fact230 q; have f11 := fact221 q
  have f12 := fact222 q; have f13 := fact240 p; have f14 := fact223 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_13 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (m : No r 1 true 1 6 3) : False := by
  have f0 := fact213 h; have f1 := fact214 h; have f2 := fact215 h; have f3 := fact216 h
  have f4 := fact217 h; have f5 := fact218 h; have f6 := fact242 m; have f7 := fact221 q
  have f8 := fact222 q; have f9 := fact239 p; have f10 := fact223 p; have f11 := fact241 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_21 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 2) (m : No r 1 true 1 6 1) : False := by
  have f0 := fact224 h; have f1 := fact213 h; have f2 := fact214 h; have f3 := fact215 h
  have f4 := fact216 h; have f5 := fact225 h; have f6 := fact217 h; have f7 := fact218 h
  have f8 := fact233 h; have f9 := fact231 h; have f10 := fact228 h; have f11 := fact243 h
  have f12 := fact234 h; have f13 := fact244 n; have f14 := fact245 n; have f15 := fact227 m
  have f16 := fact220 q; have f17 := fact230 q; have f18 := fact221 q; have f19 := fact239 p
  have f20 := fact240 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_22 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 2) (m : No r 1 true 1 6 2) : False := by
  have f0 := fact214 h; have f1 := fact216 h; have f2 := fact225 h; have f3 := fact217 h
  have f4 := fact233 h; have f5 := fact228 h; have f6 := fact243 h; have f7 := fact234 h
  have f8 := fact245 n; have f9 := fact229 m; have f10 := fact220 q; have f11 := fact230 q
  have f12 := fact221 q; have f13 := fact222 q; have f14 := fact240 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_23 {r : Register} (h : Frame r 1 true 1) (n : No r 1 true 1 5 2) (m : No r 1 true 1 6 3) : False := by
  have f0 := fact224 h; have f1 := fact214 h; have f2 := fact215 h; have f3 := fact216 h
  have f4 := fact217 h; have f5 := fact218 h; have f6 := fact231 h; have f7 := fact244 n
  have f8 := fact242 m; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_31 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 3) (m : No r 1 true 1 6 1) : False := by
  have f0 := fact213 h; have f1 := fact214 h; have f2 := fact215 h; have f3 := fact216 h
  have f4 := fact217 h; have f5 := fact218 h; have f6 := fact231 h; have f7 := fact228 h
  have f8 := fact246 n; have f9 := fact227 m; have f10 := fact220 q; have f11 := fact230 q
  have f12 := fact222 q; have f13 := fact238 p; have f14 := fact239 p; have f15 := fact223 p
  have f16 := fact241 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_32 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 5 3) (m : No r 1 true 1 6 2) : False := by
  have f0 := fact224 h; have f1 := fact214 h; have f2 := fact215 h; have f3 := fact216 h
  have f4 := fact225 h; have f5 := fact217 h; have f6 := fact218 h; have f7 := fact247 n
  have f8 := fact229 m; have f9 := fact222 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_00 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 4) : False := by
  have f0 := fact224 h; have f1 := fact214 h; have f2 := fact215 h; have f3 := fact217 h
  have f4 := fact218 h; have f5 := fact233 h; have f6 := fact228 h; have f7 := fact248 q
  have f8 := fact249 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_01 {r : Register} (h : Frame r 1 true 1) (n : No r 1 true 1 5 0) (m : No r 1 true 1 6 1) : False := by
  have f0 := fact224 h; have f1 := fact214 h; have f2 := fact215 h; have f3 := fact225 h
  have f4 := fact217 h; have f5 := fact218 h; have f6 := fact226 n; have f7 := fact227 m
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_02 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (m : No r 1 true 1 6 2) : False := by
  have f0 := fact224 h; have f1 := fact214 h; have f2 := fact215 h; have f3 := fact225 h
  have f4 := fact217 h; have f5 := fact218 h; have f6 := fact233 h; have f7 := fact229 m
  have f8 := fact250 q; have f9 := fact251 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_00 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (m : No r 1 true 1 6 0) : False := by
  have f0 := fact213 h; have f1 := fact214 h; have f2 := fact215 h; have f3 := fact216 h
  have f4 := fact217 h; have f5 := fact218 h; have f6 := fact219 m; have f7 := fact252 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_01 {r : Register} (h : Frame r 1 true 1) (n : No r 1 true 1 5 0) (m : No r 1 true 1 6 1) : False := by
  have f0 := fact224 h; have f1 := fact214 h; have f2 := fact215 h; have f3 := fact225 h
  have f4 := fact217 h; have f5 := fact218 h; have f6 := fact226 n; have f7 := fact227 m
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_02 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (m : No r 1 true 1 6 2) : False := by
  have f0 := fact214 h; have f1 := fact215 h; have f2 := fact216 h; have f3 := fact217 h
  have f4 := fact218 h; have f5 := fact229 m; have f6 := fact253 q; have f7 := fact254 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_03 {r : Register} (h : Frame r 1 true 1) (p : Yes r 1 true 1 4) (m : No r 1 true 1 6 3) : False := by
  have f0 := fact224 h; have f1 := fact214 h; have f2 := fact215 h; have f3 := fact217 h
  have f4 := fact218 h; have f5 := fact242 m; have f6 := fact249 p; have f7 := fact241 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_11 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 1) : False := by
  have f0 := fact213 h; have f1 := fact214 h; have f2 := fact215 h; have f3 := fact216 h
  have f4 := fact225 h; have f5 := fact217 h; have f6 := fact218 h; have f7 := fact233 h
  have f8 := fact231 h; have f9 := fact228 h; have f10 := fact236 n; have f11 := fact252 q
  have f12 := fact255 q; have f13 := fact253 q; have f14 := fact254 q; have f15 := fact249 p
  have f16 := fact240 p; have f17 := fact256 p; have f18 := fact241 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_13 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 4) (m : No r 1 true 1 6 3) : False := by
  have f0 := fact213 h; have f1 := fact214 h; have f2 := fact215 h; have f3 := fact216 h
  have f4 := fact225 h; have f5 := fact217 h; have f6 := fact218 h; have f7 := fact233 h
  have f8 := fact228 h; have f9 := fact242 m; have f10 := fact252 q; have f11 := fact255 q
  have f12 := fact253 q; have f13 := fact254 q; have f14 := fact249 p; have f15 := fact256 p
  have f16 := fact241 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_21 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (n : No r 1 true 1 5 2) : False := by
  have f0 := fact224 h; have f1 := fact214 h; have f2 := fact215 h; have f3 := fact216 h
  have f4 := fact217 h; have f5 := fact218 h; have f6 := fact231 h; have f7 := fact244 n
  have f8 := fact253 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_23 {r : Register} (h : Frame r 1 true 1) (n : No r 1 true 1 5 2) (m : No r 1 true 1 6 3) : False := by
  have f0 := fact224 h; have f1 := fact214 h; have f2 := fact215 h; have f3 := fact216 h
  have f4 := fact217 h; have f5 := fact218 h; have f6 := fact231 h; have f7 := fact244 n
  have f8 := fact242 m; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_31 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 4) (n : No r 1 true 1 5 3) (m : No r 1 true 1 6 1) : False := by
  have f0 := fact213 h; have f1 := fact214 h; have f2 := fact215 h; have f3 := fact216 h
  have f4 := fact225 h; have f5 := fact217 h; have f6 := fact218 h; have f7 := fact233 h
  have f8 := fact231 h; have f9 := fact228 h; have f10 := fact257 h; have f11 := fact258 h
  have f12 := fact246 n; have f13 := fact259 n; have f14 := fact227 m; have f15 := fact252 q
  have f16 := fact255 q; have f17 := fact253 q; have f18 := fact254 q; have f19 := fact249 p
  have f20 := fact256 p; have f21 := fact241 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_33 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 4) (m : No r 1 true 1 6 3) : False := by
  have f0 := fact214 h; have f1 := fact215 h; have f2 := fact216 h; have f3 := fact225 h
  have f4 := fact217 h; have f5 := fact218 h; have f6 := fact233 h; have f7 := fact228 h
  have f8 := fact242 m; have f9 := fact260 q; have f10 := fact255 q; have f11 := fact253 q
  have f12 := fact254 q; have f13 := fact223 p; have f14 := fact256 p; have f15 := fact241 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_00 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 4) : False := by
  have f0 := fact224 h; have f1 := fact214 h; have f2 := fact215 h; have f3 := fact216 h
  have f4 := fact217 h; have f5 := fact218 h; have f6 := fact261 q; have f7 := fact223 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_01 {r : Register} (h : Frame r 1 true 1) (n : No r 1 true 1 5 0) (m : No r 1 true 1 6 1) : False := by
  have f0 := fact224 h; have f1 := fact214 h; have f2 := fact215 h; have f3 := fact225 h
  have f4 := fact217 h; have f5 := fact218 h; have f6 := fact226 n; have f7 := fact227 m
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_02 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (m : No r 1 true 1 6 2) : False := by
  have f0 := fact214 h; have f1 := fact215 h; have f2 := fact216 h; have f3 := fact217 h
  have f4 := fact218 h; have f5 := fact229 m; have f6 := fact261 q; have f7 := fact262 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

private theorem case_p11 {r : Register} (h : Frame r 1 true 1) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) false i.val).contains r true 1) (h4 : (shape r false 1 (decide (orientation false 1 ≠ 1)) false 4).contains r true 1) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) false 5).contains r true 1 ∨ (shape r false 1 (decide (orientation false 1 ≠ 1)) false 6).contains r true 1 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p11_0_00 h q p m
    · exact cell_p11_0_01 h n m
    · exact cell_p11_0_02 h q n m
    · exact cell_p11_0_03 h q n
    · exact cell_p11_0_10 h q p n m
    · exact cell_p11_0_11 h q p n m
    · exact cell_p11_0_12 h q p n m
    · exact cell_p11_0_13 h q p m
    · exact cell_p11_0_00 h q p m
    · exact cell_p11_0_21 h q p n m
    · exact cell_p11_0_22 h q p n m
    · exact cell_p11_0_23 h n m
    · exact cell_p11_0_00 h q p m
    · exact cell_p11_0_31 h q p n m
    · exact cell_p11_0_32 h q n m
    · exact cell_p11_0_13 h q p m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_01 h n m
    · exact cell_p11_1_02 h q m
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_02 h q m
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_02 h q m
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_00 h q p
    · exact cell_p11_1_02 h q m
    · exact cell_p11_1_00 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p11_2_00 h q m
    · exact cell_p11_2_01 h n m
    · exact cell_p11_2_02 h q m
    · exact cell_p11_2_03 h p m
    · exact cell_p11_2_00 h q m
    · exact cell_p11_2_11 h q p n
    · exact cell_p11_2_02 h q m
    · exact cell_p11_2_13 h q p m
    · exact cell_p11_2_00 h q m
    · exact cell_p11_2_21 h q n
    · exact cell_p11_2_02 h q m
    · exact cell_p11_2_23 h n m
    · exact cell_p11_2_00 h q m
    · exact cell_p11_2_31 h q p n m
    · exact cell_p11_2_02 h q m
    · exact cell_p11_2_33 h q p m
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p11_3_00 h q p
    · exact cell_p11_3_01 h n m
    · exact cell_p11_3_02 h q m
    · exact cell_p11_3_00 h q p
    · exact cell_p11_3_00 h q p
    · exact cell_p11_3_00 h q p
    · exact cell_p11_3_02 h q m
    · exact cell_p11_3_00 h q p
    · exact cell_p11_3_00 h q p
    · exact cell_p11_3_00 h q p
    · exact cell_p11_3_02 h q m
    · exact cell_p11_3_00 h q p
    · exact cell_p11_3_00 h q p
    · exact cell_p11_3_00 h q p
    · exact cell_p11_3_02 h q m
    · exact cell_p11_3_00 h q p

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_00 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 0) (m : No r 1 true 2 6 0) : False := by
  have f0 := fact263 h; have f1 := fact264 h; have f2 := fact265 h; have f3 := fact266 n
  have f4 := fact267 m; have f5 := fact268 q; have f6 := fact269 q; have f7 := fact270 q
  have f8 := fact271 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_01 {r : Register} (h : Frame r 1 true 2) (n : No r 1 true 2 5 0) (m : No r 1 true 2 6 1) : False := by
  have f0 := fact263 h; have f1 := fact265 h; have f2 := fact266 n; have f3 := fact272 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_02 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 5 0) (m : No r 1 true 2 6 2) : False := by
  have f0 := fact273 h; have f1 := fact264 h; have f2 := fact274 h; have f3 := fact275 h
  have f4 := fact266 n; have f5 := fact276 m; have f6 := fact268 q; have f7 := fact277 q
  have f8 := fact269 q; have f9 := fact270 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_03 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 0) : False := by
  have f0 := fact263 h; have f1 := fact273 h; have f2 := fact264 h; have f3 := fact278 h
  have f4 := fact279 h; have f5 := fact266 n; have f6 := fact268 q; have f7 := fact269 q
  have f8 := fact271 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_10 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 1) (m : No r 1 true 2 6 0) : False := by
  have f0 := fact263 h; have f1 := fact264 h; have f2 := fact265 h; have f3 := fact280 n
  have f4 := fact267 m; have f5 := fact269 q; have f6 := fact270 q; have f7 := fact281 p
  have f8 := fact271 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_11 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 1) (m : No r 1 true 2 6 1) : False := by
  have f0 := fact282 h; have f1 := fact264 h; have f2 := fact283 h; have f3 := fact279 h
  have f4 := fact284 h; have f5 := fact275 h; have f6 := fact285 h; have f7 := fact286 n
  have f8 := fact287 n; have f9 := fact272 m; have f10 := fact268 q; have f11 := fact277 q
  have f12 := fact269 q; have f13 := fact270 q; have f14 := fact288 p; have f15 := fact289 p
  have f16 := fact290 p; have f17 := fact291 p; have f18 := fact271 p; have f19 := fact292 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_12 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 1) (m : No r 1 true 2 6 2) : False := by
  have f0 := fact273 h; have f1 := fact264 h; have f2 := fact274 h; have f3 := fact283 h
  have f4 := fact285 h; have f5 := fact286 n; have f6 := fact287 n; have f7 := fact276 m
  have f8 := fact268 q; have f9 := fact277 q; have f10 := fact269 q; have f11 := fact270 q
  have f12 := fact291 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_13 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 1) (m : No r 1 true 2 6 3) : False := by
  have f0 := fact282 h; have f1 := fact263 h; have f2 := fact264 h; have f3 := fact265 h
  have f4 := fact279 h; have f5 := fact280 n; have f6 := fact286 n; have f7 := fact293 m
  have f8 := fact268 q; have f9 := fact277 q; have f10 := fact269 q; have f11 := fact270 q
  have f12 := fact294 p; have f13 := fact288 p; have f14 := fact290 p; have f15 := fact291 p
  have f16 := fact281 p; have f17 := fact271 p; have f18 := fact295 p; have f19 := fact296 p
  have f20 := fact292 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_20 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (m : No r 1 true 2 6 0) : False := by
  have f0 := fact263 h; have f1 := fact264 h; have f2 := fact265 h; have f3 := fact267 m
  have f4 := fact268 q; have f5 := fact269 q; have f6 := fact270 q; have f7 := fact281 p
  have f8 := fact271 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_21 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 2) (m : No r 1 true 2 6 1) : False := by
  have f0 := fact297 h; have f1 := fact263 h; have f2 := fact273 h; have f3 := fact265 h
  have f4 := fact274 h; have f5 := fact284 h; have f6 := fact275 h; have f7 := fact298 n
  have f8 := fact299 n; have f9 := fact272 m; have f10 := fact268 q; have f11 := fact277 q
  have f12 := fact269 q; have f13 := fact288 p; have f14 := fact289 p; have f15 := fact290 p
  have f16 := fact291 p; have f17 := fact271 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_22 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 2) (m : No r 1 true 2 6 2) : False := by
  have f0 := fact273 h; have f1 := fact274 h; have f2 := fact299 n; have f3 := fact276 m
  have f4 := fact268 q; have f5 := fact277 q; have f6 := fact269 q; have f7 := fact291 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_23 {r : Register} (h : Frame r 1 true 2) (n : No r 1 true 2 5 2) (m : No r 1 true 2 6 3) : False := by
  have f0 := fact263 h; have f1 := fact273 h; have f2 := fact264 h; have f3 := fact274 h
  have f4 := fact278 h; have f5 := fact279 h; have f6 := fact298 n; have f7 := fact293 m
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_31 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 3) (m : No r 1 true 2 6 1) : False := by
  have f0 := fact264 h; have f1 := fact300 h; have f2 := fact284 h; have f3 := fact275 h
  have f4 := fact301 n; have f5 := fact302 n; have f6 := fact272 m; have f7 := fact268 q
  have f8 := fact277 q; have f9 := fact269 q; have f10 := fact270 q; have f11 := fact288 p
  have f12 := fact289 p; have f13 := fact290 p; have f14 := fact271 p; have f15 := fact292 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_32 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 5 3) (m : No r 1 true 2 6 2) : False := by
  have f0 := fact263 h; have f1 := fact273 h; have f2 := fact264 h; have f3 := fact265 h
  have f4 := fact274 h; have f5 := fact301 n; have f6 := fact276 m; have f7 := fact270 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_33 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 3) : False := by
  have f0 := fact263 h; have f1 := fact264 h; have f2 := fact300 h; have f3 := fact265 h
  have f4 := fact302 n; have f5 := fact268 q; have f6 := fact277 q; have f7 := fact269 q
  have f8 := fact270 q; have f9 := fact294 p; have f10 := fact290 p; have f11 := fact281 p
  have f12 := fact271 p; have f13 := fact295 p; have f14 := fact296 p; have f15 := fact292 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_00 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (m : No r 1 true 2 6 0) : False := by
  have f0 := fact279 h; have f1 := fact284 h; have f2 := fact267 m; have f3 := fact303 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_01 {r : Register} (h : Frame r 1 true 2) (n : No r 1 true 2 5 0) (m : No r 1 true 2 6 1) : False := by
  have f0 := fact263 h; have f1 := fact265 h; have f2 := fact266 n; have f3 := fact272 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_02 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 0) (m : No r 1 true 2 6 2) : False := by
  have f0 := fact263 h; have f1 := fact273 h; have f2 := fact265 h; have f3 := fact274 h
  have f4 := fact283 h; have f5 := fact266 n; have f6 := fact276 m; have f7 := fact304 q
  have f8 := fact305 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_03 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 0) : False := by
  have f0 := fact263 h; have f1 := fact273 h; have f2 := fact265 h; have f3 := fact274 h
  have f4 := fact283 h; have f5 := fact266 n; have f6 := fact304 q; have f7 := fact305 p
  have f8 := fact271 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_11 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 4) : False := by
  have f0 := fact263 h; have f1 := fact273 h; have f2 := fact265 h; have f3 := fact274 h
  have f4 := fact283 h; have f5 := fact304 q; have f6 := fact306 q; have f7 := fact271 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_12 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (m : No r 1 true 2 6 2) : False := by
  have f0 := fact263 h; have f1 := fact273 h; have f2 := fact265 h; have f3 := fact274 h
  have f4 := fact283 h; have f5 := fact276 m; have f6 := fact304 q; have f7 := fact306 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_00 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 4) (m : No r 1 true 2 6 0) : False := by
  have f0 := fact263 h; have f1 := fact264 h; have f2 := fact265 h; have f3 := fact267 m
  have f4 := fact307 q; have f5 := fact308 q; have f6 := fact271 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_01 {r : Register} (h : Frame r 1 true 2) (n : No r 1 true 2 5 0) (m : No r 1 true 2 6 1) : False := by
  have f0 := fact263 h; have f1 := fact265 h; have f2 := fact266 n; have f3 := fact272 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_02 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (m : No r 1 true 2 6 2) : False := by
  have f0 := fact284 h; have f1 := fact276 m; have f2 := fact308 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_03 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 0) (m : No r 1 true 2 6 3) : False := by
  have f0 := fact282 h; have f1 := fact263 h; have f2 := fact273 h; have f3 := fact264 h
  have f4 := fact265 h; have f5 := fact274 h; have f6 := fact283 h; have f7 := fact279 h
  have f8 := fact266 n; have f9 := fact293 m; have f10 := fact309 q; have f11 := fact310 q
  have f12 := fact311 q; have f13 := fact308 q; have f14 := fact312 q; have f15 := fact305 p
  have f16 := fact294 p; have f17 := fact271 p; have f18 := fact295 p; have f19 := fact296 p
  have f20 := fact292 p; have f21 := fact313 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_11 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 1) (m : No r 1 true 2 6 1) : False := by
  have f0 := fact282 h; have f1 := fact263 h; have f2 := fact264 h; have f3 := fact265 h
  have f4 := fact283 h; have f5 := fact279 h; have f6 := fact286 n; have f7 := fact272 m
  have f8 := fact314 q; have f9 := fact315 q; have f10 := fact308 q; have f11 := fact312 q
  have f12 := fact291 p; have f13 := fact271 p; have f14 := fact295 p; have f15 := fact296 p
  have f16 := fact292 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_13 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 1) (m : No r 1 true 2 6 3) : False := by
  have f0 := fact282 h; have f1 := fact263 h; have f2 := fact264 h; have f3 := fact265 h
  have f4 := fact283 h; have f5 := fact279 h; have f6 := fact275 h; have f7 := fact286 n
  have f8 := fact293 m; have f9 := fact307 q; have f10 := fact315 q; have f11 := fact308 q
  have f12 := fact312 q; have f13 := fact294 p; have f14 := fact291 p; have f15 := fact271 p
  have f16 := fact295 p; have f17 := fact296 p; have f18 := fact292 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_21 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 2) : False := by
  have f0 := fact263 h; have f1 := fact273 h; have f2 := fact264 h; have f3 := fact278 h
  have f4 := fact279 h; have f5 := fact298 n; have f6 := fact308 q; have f7 := fact271 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_31 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 3) (m : No r 1 true 2 6 1) : False := by
  have f0 := fact263 h; have f1 := fact264 h; have f2 := fact316 h; have f3 := fact265 h
  have f4 := fact283 h; have f5 := fact317 h; have f6 := fact302 n; have f7 := fact318 n
  have f8 := fact272 m; have f9 := fact314 q; have f10 := fact315 q; have f11 := fact308 q
  have f12 := fact312 q; have f13 := fact271 p; have f14 := fact295 p; have f15 := fact296 p
  have f16 := fact292 p; have f17 := fact313 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_33 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 4) (n : No r 1 true 2 5 3) (m : No r 1 true 2 6 3) : False := by
  have f0 := fact263 h; have f1 := fact264 h; have f2 := fact265 h; have f3 := fact302 n
  have f4 := fact293 m; have f5 := fact307 q; have f6 := fact308 q; have f7 := fact312 q
  have f8 := fact294 p; have f9 := fact271 p; have f10 := fact292 p; have f11 := fact313 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_00 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (m : No r 1 true 2 6 0) : False := by
  have f0 := fact284 h; have f1 := fact267 m; have f2 := fact319 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_01 {r : Register} (h : Frame r 1 true 2) (n : No r 1 true 2 5 0) (m : No r 1 true 2 6 1) : False := by
  have f0 := fact263 h; have f1 := fact265 h; have f2 := fact266 n; have f3 := fact272 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_02 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 4) : False := by
  have f0 := fact263 h; have f1 := fact273 h; have f2 := fact264 h; have f3 := fact265 h
  have f4 := fact274 h; have f5 := fact320 q; have f6 := fact271 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_p12 {r : Register} (h : Frame r 1 true 2) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) false i.val).contains r true 2) (h4 : (shape r false 1 (decide (orientation false 1 ≠ 1)) false 4).contains r true 2) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) false 5).contains r true 2 ∨ (shape r false 1 (decide (orientation false 1 ≠ 1)) false 6).contains r true 2 := by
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
    · exact cell_p12_0_01 h n m
    · exact cell_p12_0_02 h q n m
    · exact cell_p12_0_03 h q p n
    · exact cell_p12_0_10 h q p n m
    · exact cell_p12_0_11 h q p n m
    · exact cell_p12_0_12 h q p n m
    · exact cell_p12_0_13 h q p n m
    · exact cell_p12_0_20 h q p m
    · exact cell_p12_0_21 h q p n m
    · exact cell_p12_0_22 h q p n m
    · exact cell_p12_0_23 h n m
    · exact cell_p12_0_20 h q p m
    · exact cell_p12_0_31 h q p n m
    · exact cell_p12_0_32 h q n m
    · exact cell_p12_0_33 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p12_1_00 h q m
    · exact cell_p12_1_01 h n m
    · exact cell_p12_1_02 h q p n m
    · exact cell_p12_1_03 h q p n
    · exact cell_p12_1_00 h q m
    · exact cell_p12_1_11 h q p
    · exact cell_p12_1_12 h q m
    · exact cell_p12_1_11 h q p
    · exact cell_p12_1_00 h q m
    · exact cell_p12_1_11 h q p
    · exact cell_p12_1_12 h q m
    · exact cell_p12_1_11 h q p
    · exact cell_p12_1_00 h q m
    · exact cell_p12_1_11 h q p
    · exact cell_p12_1_12 h q m
    · exact cell_p12_1_11 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p12_2_00 h q p m
    · exact cell_p12_2_01 h n m
    · exact cell_p12_2_02 h q m
    · exact cell_p12_2_03 h q p n m
    · exact cell_p12_2_00 h q p m
    · exact cell_p12_2_11 h q p n m
    · exact cell_p12_2_02 h q m
    · exact cell_p12_2_13 h q p n m
    · exact cell_p12_2_00 h q p m
    · exact cell_p12_2_21 h q p n
    · exact cell_p12_2_02 h q m
    · exact cell_p12_2_21 h q p n
    · exact cell_p12_2_00 h q p m
    · exact cell_p12_2_31 h q p n m
    · exact cell_p12_2_02 h q m
    · exact cell_p12_2_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_p12_3_00 h q m
    · exact cell_p12_3_01 h n m
    · exact cell_p12_3_02 h q p
    · exact cell_p12_3_02 h q p
    · exact cell_p12_3_00 h q m
    · exact cell_p12_3_02 h q p
    · exact cell_p12_3_02 h q p
    · exact cell_p12_3_02 h q p
    · exact cell_p12_3_00 h q m
    · exact cell_p12_3_02 h q p
    · exact cell_p12_3_02 h q p
    · exact cell_p12_3_02 h q p
    · exact cell_p12_3_00 h q m
    · exact cell_p12_3_02 h q p
    · exact cell_p12_3_02 h q p
    · exact cell_p12_3_02 h q p

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_00 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (m : No r (-1) false 0 6 0) : False := by
  have f0 := fact321 h; have f1 := fact322 h; have f2 := fact323 h; have f3 := fact324 h
  have f4 := fact325 m; have f5 := fact326 q; have f6 := fact327 q; have f7 := fact328 q
  have f8 := fact329 p; have f9 := fact330 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_01 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 5 0) (m : No r (-1) false 0 6 1) : False := by
  have f0 := fact321 h; have f1 := fact322 h; have f2 := fact323 h; have f3 := fact331 h
  have f4 := fact332 h; have f5 := fact333 n; have f6 := fact334 m; have f7 := fact326 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_02 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 0) : False := by
  have f0 := fact335 h; have f1 := fact322 h; have f2 := fact336 h; have f3 := fact331 h
  have f4 := fact332 h; have f5 := fact333 n; have f6 := fact326 q; have f7 := fact328 q
  have f8 := fact330 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_03 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 5 0) (m : No r (-1) false 0 6 3) : False := by
  have f0 := fact337 h; have f1 := fact333 n; have f2 := fact338 m; have f3 := fact326 q
  have f4 := fact328 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_10 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 1) (m : No r (-1) false 0 6 0) : False := by
  have f0 := fact321 h; have f1 := fact322 h; have f2 := fact339 h; have f3 := fact340 n
  have f4 := fact325 m; have f5 := fact326 q; have f6 := fact327 q; have f7 := fact328 q
  have f8 := fact330 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_11 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 1) (m : No r (-1) false 0 6 1) : False := by
  have f0 := fact335 h; have f1 := fact322 h; have f2 := fact336 h; have f3 := fact341 h
  have f4 := fact323 h; have f5 := fact324 h; have f6 := fact342 h; have f7 := fact340 n
  have f8 := fact343 n; have f9 := fact344 n; have f10 := fact334 m; have f11 := fact326 q
  have f12 := fact345 q; have f13 := fact327 q; have f14 := fact328 q; have f15 := fact346 p
  have f16 := fact347 p; have f17 := fact348 p; have f18 := fact349 p; have f19 := fact330 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_12 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (m : No r (-1) false 0 6 2) : False := by
  have f0 := fact321 h; have f1 := fact322 h; have f2 := fact350 h; have f3 := fact323 h
  have f4 := fact324 h; have f5 := fact351 m; have f6 := fact327 q; have f7 := fact328 q
  have f8 := fact348 p; have f9 := fact330 p; have f10 := fact352 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_13 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 1) (m : No r (-1) false 0 6 3) : False := by
  have f0 := fact322 h; have f1 := fact353 h; have f2 := fact339 h; have f3 := fact324 h
  have f4 := fact344 n; have f5 := fact338 m; have f6 := fact327 q; have f7 := fact328 q
  have f8 := fact349 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_21 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 2) (m : No r (-1) false 0 6 1) : False := by
  have f0 := fact321 h; have f1 := fact335 h; have f2 := fact322 h; have f3 := fact350 h
  have f4 := fact339 h; have f5 := fact341 h; have f6 := fact323 h; have f7 := fact332 h
  have f8 := fact342 h; have f9 := fact354 n; have f10 := fact334 m; have f11 := fact326 q
  have f12 := fact345 q; have f13 := fact327 q; have f14 := fact347 p; have f15 := fact348 p
  have f16 := fact330 p; have f17 := fact352 p; have f18 := fact355 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_23 {r : Register} (h : Frame r (-1) false 0) (n : No r (-1) false 0 5 2) (m : No r (-1) false 0 6 3) : False := by
  have f0 := fact350 h; have f1 := fact337 h; have f2 := fact356 n; have f3 := fact338 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_31 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 3) (m : No r (-1) false 0 6 1) : False := by
  have f0 := fact335 h; have f1 := fact322 h; have f2 := fact336 h; have f3 := fact350 h
  have f4 := fact323 h; have f5 := fact357 h; have f6 := fact324 h; have f7 := fact332 h
  have f8 := fact358 h; have f9 := fact359 n; have f10 := fact360 n; have f11 := fact334 m
  have f12 := fact326 q; have f13 := fact345 q; have f14 := fact328 q; have f15 := fact346 p
  have f16 := fact349 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_32 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 3) (m : No r (-1) false 0 6 2) : False := by
  have f0 := fact322 h; have f1 := fact336 h; have f2 := fact324 h; have f3 := fact332 h
  have f4 := fact359 n; have f5 := fact351 m; have f6 := fact326 q; have f7 := fact346 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_33 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 3) (m : No r (-1) false 0 6 3) : False := by
  have f0 := fact322 h; have f1 := fact336 h; have f2 := fact350 h; have f3 := fact357 h
  have f4 := fact324 h; have f5 := fact358 h; have f6 := fact360 n; have f7 := fact338 m
  have f8 := fact326 q; have f9 := fact345 q; have f10 := fact327 q; have f11 := fact328 q
  have f12 := fact346 p; have f13 := fact349 p; have f14 := fact355 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_00 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (m : No r (-1) false 0 6 0) : False := by
  have f0 := fact332 h; have f1 := fact337 h; have f2 := fact325 m; have f3 := fact361 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_01 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 0) (m : No r (-1) false 0 6 1) : False := by
  have f0 := fact321 h; have f1 := fact322 h; have f2 := fact339 h; have f3 := fact357 h
  have f4 := fact333 n; have f5 := fact334 m; have f6 := fact362 q; have f7 := fact330 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_02 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 4) : False := by
  have f0 := fact335 h; have f1 := fact336 h; have f2 := fact323 h; have f3 := fact357 h
  have f4 := fact324 h; have f5 := fact361 q; have f6 := fact346 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_03 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 0) (m : No r (-1) false 0 6 3) : False := by
  have f0 := fact335 h; have f1 := fact336 h; have f2 := fact323 h; have f3 := fact357 h
  have f4 := fact324 h; have f5 := fact333 n; have f6 := fact338 m; have f7 := fact362 q
  have f8 := fact329 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_13 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (m : No r (-1) false 0 6 3) : False := by
  have f0 := fact335 h; have f1 := fact336 h; have f2 := fact323 h; have f3 := fact357 h
  have f4 := fact324 h; have f5 := fact338 m; have f6 := fact363 q; have f7 := fact362 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_23 {r : Register} (h : Frame r (-1) false 0) (n : No r (-1) false 0 5 2) (m : No r (-1) false 0 6 3) : False := by
  have f0 := fact350 h; have f1 := fact337 h; have f2 := fact356 n; have f3 := fact338 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_31 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 3) (m : No r (-1) false 0 6 1) : False := by
  have f0 := fact335 h; have f1 := fact336 h; have f2 := fact323 h; have f3 := fact357 h
  have f4 := fact324 h; have f5 := fact359 n; have f6 := fact334 m; have f7 := fact363 q
  have f8 := fact362 q; have f9 := fact346 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_33 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 3) (m : No r (-1) false 0 6 3) : False := by
  have f0 := fact335 h; have f1 := fact336 h; have f2 := fact323 h; have f3 := fact357 h
  have f4 := fact324 h; have f5 := fact359 n; have f6 := fact338 m; have f7 := fact362 q
  have f8 := fact329 p; have f9 := fact346 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_00 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 4) (m : No r (-1) false 0 6 0) : False := by
  have f0 := fact321 h; have f1 := fact364 h; have f2 := fact322 h; have f3 := fact341 h
  have f4 := fact323 h; have f5 := fact324 h; have f6 := fact325 m; have f7 := fact365 q
  have f8 := fact366 q; have f9 := fact330 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_01 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 0) (m : No r (-1) false 0 6 1) : False := by
  have f0 := fact335 h; have f1 := fact336 h; have f2 := fact323 h; have f3 := fact324 h
  have f4 := fact367 n; have f5 := fact334 m; have f6 := fact368 q; have f7 := fact366 q
  have f8 := fact352 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_02 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 4) (m : No r (-1) false 0 6 2) : False := by
  have f0 := fact336 h; have f1 := fact324 h; have f2 := fact351 m; have f3 := fact368 q
  have f4 := fact352 p; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_03 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (m : No r (-1) false 0 6 3) : False := by
  have f0 := fact337 h; have f1 := fact338 m; have f2 := fact366 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_11 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 1) (m : No r (-1) false 0 6 1) : False := by
  have f0 := fact369 h; have f1 := fact335 h; have f2 := fact350 h; have f3 := fact323 h
  have f4 := fact337 h; have f5 := fact343 n; have f6 := fact334 m; have f7 := fact370 q
  have f8 := fact366 q; have f9 := fact330 p; have f10 := fact371 p; have f11 := fact372 p
  have f12 := fact373 p; have f13 := fact352 p; have f14 := fact355 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_12 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 4) (m : No r (-1) false 0 6 2) : False := by
  have f0 := fact369 h; have f1 := fact321 h; have f2 := fact322 h; have f3 := fact336 h
  have f4 := fact350 h; have f5 := fact339 h; have f6 := fact324 h; have f7 := fact351 m
  have f8 := fact365 q; have f9 := fact368 q; have f10 := fact370 q; have f11 := fact374 q
  have f12 := fact366 q; have f13 := fact329 p; have f14 := fact372 p; have f15 := fact373 p
  have f16 := fact352 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_21 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 2) (m : No r (-1) false 0 6 1) : False := by
  have f0 := fact369 h; have f1 := fact335 h; have f2 := fact322 h; have f3 := fact336 h
  have f4 := fact350 h; have f5 := fact341 h; have f6 := fact323 h; have f7 := fact324 h
  have f8 := fact332 h; have f9 := fact337 h; have f10 := fact375 h; have f11 := fact354 n
  have f12 := fact376 n; have f13 := fact334 m; have f14 := fact365 q; have f15 := fact377 q
  have f16 := fact370 q; have f17 := fact374 q; have f18 := fact366 q; have f19 := fact330 p
  have f20 := fact371 p; have f21 := fact372 p; have f22 := fact373 p; have f23 := fact352 p
  have f24 := fact355 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_22 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 4) (m : No r (-1) false 0 6 2) : False := by
  have f0 := fact335 h; have f1 := fact322 h; have f2 := fact353 h; have f3 := fact336 h
  have f4 := fact339 h; have f5 := fact323 h; have f6 := fact357 h; have f7 := fact324 h
  have f8 := fact351 m; have f9 := fact365 q; have f10 := fact368 q; have f11 := fact370 q
  have f12 := fact366 q; have f13 := fact373 p; have f14 := fact352 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_31 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 3) : False := by
  have f0 := fact335 h; have f1 := fact322 h; have f2 := fact336 h; have f3 := fact331 h
  have f4 := fact332 h; have f5 := fact359 n; have f6 := fact366 q; have f7 := fact330 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_00 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (m : No r (-1) false 0 6 0) : False := by
  have f0 := fact337 h; have f1 := fact325 m; have f2 := fact378 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_01 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 4) (n : No r (-1) false 0 5 0) (m : No r (-1) false 0 6 1) : False := by
  have f0 := fact321 h; have f1 := fact322 h; have f2 := fact339 h; have f3 := fact333 n
  have f4 := fact334 m; have f5 := fact379 q; have f6 := fact330 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_02 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 4) : False := by
  have f0 := fact335 h; have f1 := fact322 h; have f2 := fact336 h; have f3 := fact323 h
  have f4 := fact324 h; have f5 := fact379 q; have f6 := fact330 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_23 {r : Register} (h : Frame r (-1) false 0) (n : No r (-1) false 0 5 2) (m : No r (-1) false 0 6 3) : False := by
  have f0 := fact350 h; have f1 := fact337 h; have f2 := fact356 n; have f3 := fact338 m
  clear * - f0 f1 f2 f3
  close_case

private theorem case_m00 {r : Register} (h : Frame r (-1) false 0) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false i.val).contains r false 0) (h4 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 4).contains r false 0) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 5).contains r false 0 ∨ (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 6).contains r false 0 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m00_0_00 h q p m
    · exact cell_m00_0_01 h q n m
    · exact cell_m00_0_02 h q p n
    · exact cell_m00_0_03 h q n m
    · exact cell_m00_0_10 h q p n m
    · exact cell_m00_0_11 h q p n m
    · exact cell_m00_0_12 h q p m
    · exact cell_m00_0_13 h q p n m
    · exact cell_m00_0_00 h q p m
    · exact cell_m00_0_21 h q p n m
    · exact cell_m00_0_12 h q p m
    · exact cell_m00_0_23 h n m
    · exact cell_m00_0_00 h q p m
    · exact cell_m00_0_31 h q p n m
    · exact cell_m00_0_32 h q p n m
    · exact cell_m00_0_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m00_1_00 h q m
    · exact cell_m00_1_01 h q p n m
    · exact cell_m00_1_02 h q p
    · exact cell_m00_1_03 h q p n m
    · exact cell_m00_1_00 h q m
    · exact cell_m00_1_02 h q p
    · exact cell_m00_1_02 h q p
    · exact cell_m00_1_13 h q m
    · exact cell_m00_1_00 h q m
    · exact cell_m00_1_02 h q p
    · exact cell_m00_1_02 h q p
    · exact cell_m00_1_23 h n m
    · exact cell_m00_1_00 h q m
    · exact cell_m00_1_31 h q p n m
    · exact cell_m00_1_02 h q p
    · exact cell_m00_1_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m00_2_00 h q p m
    · exact cell_m00_2_01 h q p n m
    · exact cell_m00_2_02 h q p m
    · exact cell_m00_2_03 h q m
    · exact cell_m00_2_00 h q p m
    · exact cell_m00_2_11 h q p n m
    · exact cell_m00_2_12 h q p m
    · exact cell_m00_2_03 h q m
    · exact cell_m00_2_00 h q p m
    · exact cell_m00_2_21 h q p n m
    · exact cell_m00_2_22 h q p m
    · exact cell_m00_2_03 h q m
    · exact cell_m00_2_00 h q p m
    · exact cell_m00_2_31 h q p n
    · exact cell_m00_2_31 h q p n
    · exact cell_m00_2_03 h q m
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m00_3_00 h q m
    · exact cell_m00_3_01 h q p n m
    · exact cell_m00_3_02 h q p
    · exact cell_m00_3_02 h q p
    · exact cell_m00_3_00 h q m
    · exact cell_m00_3_02 h q p
    · exact cell_m00_3_02 h q p
    · exact cell_m00_3_02 h q p
    · exact cell_m00_3_00 h q m
    · exact cell_m00_3_02 h q p
    · exact cell_m00_3_02 h q p
    · exact cell_m00_3_23 h n m
    · exact cell_m00_3_00 h q m
    · exact cell_m00_3_02 h q p
    · exact cell_m00_3_02 h q p
    · exact cell_m00_3_02 h q p

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_00 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (m : No r (-1) false 1 6 0) : False := by
  have f0 := fact380 h; have f1 := fact381 h; have f2 := fact382 h; have f3 := fact383 h
  have f4 := fact384 h; have f5 := fact385 h; have f6 := fact386 h; have f7 := fact387 m
  have f8 := fact388 q; have f9 := fact389 q; have f10 := fact390 q; have f11 := fact391 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_01 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 5 0) : False := by
  have f0 := fact380 h; have f1 := fact381 h; have f2 := fact382 h; have f3 := fact383 h
  have f4 := fact384 h; have f5 := fact385 h; have f6 := fact392 h; have f7 := fact393 n
  have f8 := fact388 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_03 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 5 0) (m : No r (-1) false 1 6 3) : False := by
  have f0 := fact382 h; have f1 := fact383 h; have f2 := fact385 h; have f3 := fact386 h
  have f4 := fact393 n; have f5 := fact394 m; have f6 := fact388 q; have f7 := fact395 q
  have f8 := fact389 q; have f9 := fact390 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_10 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 1) (m : No r (-1) false 1 6 0) : False := by
  have f0 := fact396 h; have f1 := fact381 h; have f2 := fact382 h; have f3 := fact383 h
  have f4 := fact397 h; have f5 := fact384 h; have f6 := fact385 h; have f7 := fact398 n
  have f8 := fact387 m; have f9 := fact389 q; have f10 := fact390 q; have f11 := fact391 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_11 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 1) : False := by
  have f0 := fact396 h; have f1 := fact381 h; have f2 := fact382 h; have f3 := fact383 h
  have f4 := fact397 h; have f5 := fact384 h; have f6 := fact385 h; have f7 := fact399 h
  have f8 := fact392 h; have f9 := fact400 h; have f10 := fact401 h; have f11 := fact402 n
  have f12 := fact403 n; have f13 := fact388 q; have f14 := fact390 q; have f15 := fact404 p
  have f16 := fact391 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_12 {r : Register} (h : Frame r (-1) false 1) (p : Yes r (-1) false 1 4) (m : No r (-1) false 1 6 2) : False := by
  have f0 := fact396 h; have f1 := fact405 h; have f2 := fact381 h; have f3 := fact382 h
  have f4 := fact397 h; have f5 := fact384 h; have f6 := fact385 h; have f7 := fact406 m
  have f8 := fact404 p; have f9 := fact391 p; have f10 := fact407 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_13 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 1) (m : No r (-1) false 1 6 3) : False := by
  have f0 := fact396 h; have f1 := fact382 h; have f2 := fact383 h; have f3 := fact385 h
  have f4 := fact399 h; have f5 := fact400 h; have f6 := fact401 h; have f7 := fact402 n
  have f8 := fact403 n; have f9 := fact394 m; have f10 := fact388 q; have f11 := fact395 q
  have f12 := fact390 q; have f13 := fact408 p; have f14 := fact404 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_21 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 2) (m : No r (-1) false 1 6 1) : False := by
  have f0 := fact396 h; have f1 := fact405 h; have f2 := fact381 h; have f3 := fact382 h
  have f4 := fact383 h; have f5 := fact397 h; have f6 := fact384 h; have f7 := fact385 h
  have f8 := fact392 h; have f9 := fact409 n; have f10 := fact410 m; have f11 := fact388 q
  have f12 := fact395 q; have f13 := fact411 p; have f14 := fact404 p; have f15 := fact391 p
  have f16 := fact407 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_23 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 5 2) (m : No r (-1) false 1 6 3) : False := by
  have f0 := fact396 h; have f1 := fact381 h; have f2 := fact382 h; have f3 := fact383 h
  have f4 := fact397 h; have f5 := fact384 h; have f6 := fact385 h; have f7 := fact412 n
  have f8 := fact394 m; have f9 := fact389 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_31 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 3) (m : No r (-1) false 1 6 1) : False := by
  have f0 := fact396 h; have f1 := fact380 h; have f2 := fact381 h; have f3 := fact382 h
  have f4 := fact383 h; have f5 := fact397 h; have f6 := fact384 h; have f7 := fact385 h
  have f8 := fact399 h; have f9 := fact392 h; have f10 := fact386 h; have f11 := fact400 h
  have f12 := fact413 n; have f13 := fact414 n; have f14 := fact410 m; have f15 := fact388 q
  have f16 := fact395 q; have f17 := fact390 q; have f18 := fact415 p; have f19 := fact408 p
  have f20 := fact404 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_32 {r : Register} (h : Frame r (-1) false 1) (n : No r (-1) false 1 5 3) (m : No r (-1) false 1 6 2) : False := by
  have f0 := fact396 h; have f1 := fact381 h; have f2 := fact382 h; have f3 := fact383 h
  have f4 := fact384 h; have f5 := fact385 h; have f6 := fact392 h; have f7 := fact413 n
  have f8 := fact406 m; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_33 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 3) (m : No r (-1) false 1 6 3) : False := by
  have f0 := fact396 h; have f1 := fact382 h; have f2 := fact383 h; have f3 := fact385 h
  have f4 := fact399 h; have f5 := fact386 h; have f6 := fact400 h; have f7 := fact414 n
  have f8 := fact394 m; have f9 := fact388 q; have f10 := fact395 q; have f11 := fact389 q
  have f12 := fact390 q; have f13 := fact408 p; have f14 := fact404 p; have f15 := fact391 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_00 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 4) : False := by
  have f0 := fact396 h; have f1 := fact381 h; have f2 := fact382 h; have f3 := fact384 h
  have f4 := fact385 h; have f5 := fact399 h; have f6 := fact416 q; have f7 := fact417 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_03 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (m : No r (-1) false 1 6 3) : False := by
  have f0 := fact396 h; have f1 := fact381 h; have f2 := fact382 h; have f3 := fact397 h
  have f4 := fact384 h; have f5 := fact385 h; have f6 := fact399 h; have f7 := fact394 m
  have f8 := fact418 q; have f9 := fact419 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_00 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (m : No r (-1) false 1 6 0) : False := by
  have f0 := fact380 h; have f1 := fact381 h; have f2 := fact382 h; have f3 := fact383 h
  have f4 := fact384 h; have f5 := fact385 h; have f6 := fact387 m; have f7 := fact420 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_01 {r : Register} (h : Frame r (-1) false 1) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 0) (m : No r (-1) false 1 6 1) : False := by
  have f0 := fact380 h; have f1 := fact381 h; have f2 := fact382 h; have f3 := fact383 h
  have f4 := fact384 h; have f5 := fact385 h; have f6 := fact392 h; have f7 := fact393 n
  have f8 := fact421 n; have f9 := fact410 m; have f10 := fact417 p; have f11 := fact407 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_02 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 0) (m : No r (-1) false 1 6 2) : False := by
  have f0 := fact405 h; have f1 := fact380 h; have f2 := fact381 h; have f3 := fact382 h
  have f4 := fact383 h; have f5 := fact384 h; have f6 := fact385 h; have f7 := fact392 h
  have f8 := fact393 n; have f9 := fact406 m; have f10 := fact420 q; have f11 := fact422 q
  have f12 := fact423 q; have f13 := fact417 p; have f14 := fact424 p; have f15 := fact407 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_03 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (m : No r (-1) false 1 6 3) : False := by
  have f0 := fact381 h; have f1 := fact382 h; have f2 := fact383 h; have f3 := fact384 h
  have f4 := fact385 h; have f5 := fact394 m; have f6 := fact422 q; have f7 := fact423 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_11 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 1) (m : No r (-1) false 1 6 1) : False := by
  have f0 := fact396 h; have f1 := fact405 h; have f2 := fact380 h; have f3 := fact381 h
  have f4 := fact382 h; have f5 := fact383 h; have f6 := fact397 h; have f7 := fact384 h
  have f8 := fact385 h; have f9 := fact392 h; have f10 := fact402 n; have f11 := fact410 m
  have f12 := fact420 q; have f13 := fact422 q; have f14 := fact423 q; have f15 := fact425 p
  have f16 := fact417 p; have f17 := fact404 p; have f18 := fact391 p; have f19 := fact426 p
  have f20 := fact424 p; have f21 := fact407 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_12 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 4) (m : No r (-1) false 1 6 2) : False := by
  have f0 := fact396 h; have f1 := fact380 h; have f2 := fact381 h; have f3 := fact382 h
  have f4 := fact383 h; have f5 := fact397 h; have f6 := fact384 h; have f7 := fact385 h
  have f8 := fact406 m; have f9 := fact420 q; have f10 := fact422 q; have f11 := fact423 q
  have f12 := fact425 p; have f13 := fact417 p; have f14 := fact404 p; have f15 := fact391 p
  have f16 := fact426 p; have f17 := fact424 p; have f18 := fact407 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_21 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 4) (n : No r (-1) false 1 5 2) (m : No r (-1) false 1 6 1) : False := by
  have f0 := fact396 h; have f1 := fact380 h; have f2 := fact381 h; have f3 := fact382 h
  have f4 := fact383 h; have f5 := fact397 h; have f6 := fact384 h; have f7 := fact385 h
  have f8 := fact392 h; have f9 := fact427 h; have f10 := fact409 n; have f11 := fact428 n
  have f12 := fact410 m; have f13 := fact420 q; have f14 := fact422 q; have f15 := fact423 q
  have f16 := fact425 p; have f17 := fact417 p; have f18 := fact404 p; have f19 := fact391 p
  have f20 := fact426 p; have f21 := fact424 p; have f22 := fact407 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_22 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 4) (m : No r (-1) false 1 6 2) : False := by
  have f0 := fact396 h; have f1 := fact381 h; have f2 := fact382 h; have f3 := fact383 h
  have f4 := fact397 h; have f5 := fact384 h; have f6 := fact385 h; have f7 := fact399 h
  have f8 := fact386 h; have f9 := fact406 m; have f10 := fact429 q; have f11 := fact422 q
  have f12 := fact423 q; have f13 := fact425 p; have f14 := fact404 p; have f15 := fact391 p
  have f16 := fact426 p; have f17 := fact424 p; have f18 := fact407 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_31 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (n : No r (-1) false 1 5 3) : False := by
  have f0 := fact396 h; have f1 := fact381 h; have f2 := fact382 h; have f3 := fact383 h
  have f4 := fact384 h; have f5 := fact385 h; have f6 := fact392 h; have f7 := fact413 n
  have f8 := fact423 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_32 {r : Register} (h : Frame r (-1) false 1) (n : No r (-1) false 1 5 3) (m : No r (-1) false 1 6 2) : False := by
  have f0 := fact396 h; have f1 := fact381 h; have f2 := fact382 h; have f3 := fact383 h
  have f4 := fact384 h; have f5 := fact385 h; have f6 := fact392 h; have f7 := fact413 n
  have f8 := fact406 m; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_00 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 4) : False := by
  have f0 := fact396 h; have f1 := fact381 h; have f2 := fact382 h; have f3 := fact383 h
  have f4 := fact384 h; have f5 := fact385 h; have f6 := fact430 q; have f7 := fact391 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_03 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (m : No r (-1) false 1 6 3) : False := by
  have f0 := fact381 h; have f1 := fact382 h; have f2 := fact383 h; have f3 := fact384 h
  have f4 := fact385 h; have f5 := fact394 m; have f6 := fact431 q; have f7 := fact430 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

private theorem case_m01 {r : Register} (h : Frame r (-1) false 1) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false i.val).contains r false 1) (h4 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 4).contains r false 1) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 5).contains r false 1 ∨ (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 6).contains r false 1 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m01_0_00 h q p m
    · exact cell_m01_0_01 h q n
    · exact cell_m01_0_01 h q n
    · exact cell_m01_0_03 h q n m
    · exact cell_m01_0_10 h q p n m
    · exact cell_m01_0_11 h q p n
    · exact cell_m01_0_12 h p m
    · exact cell_m01_0_13 h q p n m
    · exact cell_m01_0_00 h q p m
    · exact cell_m01_0_21 h q p n m
    · exact cell_m01_0_12 h p m
    · exact cell_m01_0_23 h q n m
    · exact cell_m01_0_00 h q p m
    · exact cell_m01_0_31 h q p n m
    · exact cell_m01_0_32 h n m
    · exact cell_m01_0_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_03 h q m
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_03 h q m
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_03 h q m
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_00 h q p
    · exact cell_m01_1_03 h q m
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m01_2_00 h q m
    · exact cell_m01_2_01 h p n m
    · exact cell_m01_2_02 h q p n m
    · exact cell_m01_2_03 h q m
    · exact cell_m01_2_00 h q m
    · exact cell_m01_2_11 h q p n m
    · exact cell_m01_2_12 h q p m
    · exact cell_m01_2_03 h q m
    · exact cell_m01_2_00 h q m
    · exact cell_m01_2_21 h q p n m
    · exact cell_m01_2_22 h q p m
    · exact cell_m01_2_03 h q m
    · exact cell_m01_2_00 h q m
    · exact cell_m01_2_31 h q n
    · exact cell_m01_2_32 h n m
    · exact cell_m01_2_03 h q m
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m01_3_00 h q p
    · exact cell_m01_3_00 h q p
    · exact cell_m01_3_00 h q p
    · exact cell_m01_3_03 h q m
    · exact cell_m01_3_00 h q p
    · exact cell_m01_3_00 h q p
    · exact cell_m01_3_00 h q p
    · exact cell_m01_3_03 h q m
    · exact cell_m01_3_00 h q p
    · exact cell_m01_3_00 h q p
    · exact cell_m01_3_00 h q p
    · exact cell_m01_3_03 h q m
    · exact cell_m01_3_00 h q p
    · exact cell_m01_3_00 h q p
    · exact cell_m01_3_00 h q p
    · exact cell_m01_3_03 h q m

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_00 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (m : No r (-1) false 2 6 0) : False := by
  have f0 := fact432 h; have f1 := fact433 h; have f2 := fact434 h; have f3 := fact435 m
  have f4 := fact436 q; have f5 := fact437 q; have f6 := fact438 q; have f7 := fact439 p
  have f8 := fact440 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_01 {r : Register} (h : Frame r (-1) false 2) (n : No r (-1) false 2 5 0) (m : No r (-1) false 2 6 1) : False := by
  have f0 := fact432 h; have f1 := fact441 h; have f2 := fact442 h; have f3 := fact434 h
  have f4 := fact443 h; have f5 := fact444 n; have f6 := fact445 m; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_02 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 0) : False := by
  have f0 := fact432 h; have f1 := fact442 h; have f2 := fact433 h; have f3 := fact446 h
  have f4 := fact447 h; have f5 := fact444 n; have f6 := fact436 q; have f7 := fact439 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_03 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (n : No r (-1) false 2 5 0) (m : No r (-1) false 2 6 3) : False := by
  have f0 := fact448 h; have f1 := fact444 n; have f2 := fact449 m; have f3 := fact436 q
  have f4 := fact438 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_11 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 1) : False := by
  have f0 := fact450 h; have f1 := fact432 h; have f2 := fact442 h; have f3 := fact433 h
  have f4 := fact451 h; have f5 := fact434 h; have f6 := fact443 h; have f7 := fact452 h
  have f8 := fact453 h; have f9 := fact447 h; have f10 := fact454 h; have f11 := fact455 h
  have f12 := fact456 h; have f13 := fact457 n; have f14 := fact458 n; have f15 := fact436 q
  have f16 := fact459 q; have f17 := fact438 q; have f18 := fact439 p; have f19 := fact460 p
  have f20 := fact440 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_12 {r : Register} (h : Frame r (-1) false 2) (p : Yes r (-1) false 2 4) (m : No r (-1) false 2 6 2) : False := by
  have f0 := fact450 h; have f1 := fact451 h; have f2 := fact434 h; have f3 := fact453 h
  have f4 := fact461 m; have f5 := fact460 p; have f6 := fact440 p; have f7 := fact462 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_13 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 1) (m : No r (-1) false 2 6 3) : False := by
  have f0 := fact432 h; have f1 := fact433 h; have f2 := fact451 h; have f3 := fact434 h
  have f4 := fact452 h; have f5 := fact453 h; have f6 := fact455 h; have f7 := fact456 h
  have f8 := fact457 n; have f9 := fact458 n; have f10 := fact449 m; have f11 := fact436 q
  have f12 := fact459 q; have f13 := fact438 q; have f14 := fact439 p; have f15 := fact460 p
  have f16 := fact440 p; have f17 := fact463 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_21 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 2) (m : No r (-1) false 2 6 1) : False := by
  have f0 := fact450 h; have f1 := fact433 h; have f2 := fact451 h; have f3 := fact434 h
  have f4 := fact453 h; have f5 := fact447 h; have f6 := fact448 h; have f7 := fact464 n
  have f8 := fact445 m; have f9 := fact436 q; have f10 := fact439 p; have f11 := fact465 p
  have f12 := fact460 p; have f13 := fact440 p; have f14 := fact462 p; have f15 := fact463 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_23 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 2) (m : No r (-1) false 2 6 3) : False := by
  have f0 := fact450 h; have f1 := fact448 h; have f2 := fact466 n; have f3 := fact449 m
  have f4 := fact436 q; have f5 := fact439 p; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_31 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 3) (m : No r (-1) false 2 6 1) : False := by
  have f0 := fact450 h; have f1 := fact432 h; have f2 := fact433 h; have f3 := fact451 h
  have f4 := fact434 h; have f5 := fact452 h; have f6 := fact453 h; have f7 := fact447 h
  have f8 := fact455 h; have f9 := fact467 n; have f10 := fact445 m; have f11 := fact436 q
  have f12 := fact438 q; have f13 := fact460 p; have f14 := fact440 p; have f15 := fact463 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_32 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 3) (m : No r (-1) false 2 6 2) : False := by
  have f0 := fact432 h; have f1 := fact442 h; have f2 := fact433 h; have f3 := fact446 h
  have f4 := fact447 h; have f5 := fact468 n; have f6 := fact461 m; have f7 := fact436 q
  have f8 := fact439 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_33 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 3) (m : No r (-1) false 2 6 3) : False := by
  have f0 := fact450 h; have f1 := fact432 h; have f2 := fact433 h; have f3 := fact451 h
  have f4 := fact434 h; have f5 := fact452 h; have f6 := fact453 h; have f7 := fact455 h
  have f8 := fact467 n; have f9 := fact449 m; have f10 := fact436 q; have f11 := fact437 q
  have f12 := fact438 q; have f13 := fact460 p; have f14 := fact440 p; have f15 := fact463 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_00 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (m : No r (-1) false 2 6 0) : False := by
  have f0 := fact447 h; have f1 := fact448 h; have f2 := fact435 m; have f3 := fact469 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_01 {r : Register} (h : Frame r (-1) false 2) (n : No r (-1) false 2 5 0) (m : No r (-1) false 2 6 1) : False := by
  have f0 := fact432 h; have f1 := fact441 h; have f2 := fact442 h; have f3 := fact434 h
  have f4 := fact443 h; have f5 := fact444 n; have f6 := fact445 m; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_02 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 4) : False := by
  have f0 := fact432 h; have f1 := fact442 h; have f2 := fact434 h; have f3 := fact443 h
  have f4 := fact452 h; have f5 := fact469 q; have f6 := fact439 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_03 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 0) (m : No r (-1) false 2 6 3) : False := by
  have f0 := fact432 h; have f1 := fact442 h; have f2 := fact434 h; have f3 := fact443 h
  have f4 := fact452 h; have f5 := fact444 n; have f6 := fact449 m; have f7 := fact470 q
  have f8 := fact471 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_13 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (m : No r (-1) false 2 6 3) : False := by
  have f0 := fact432 h; have f1 := fact442 h; have f2 := fact434 h; have f3 := fact443 h
  have f4 := fact452 h; have f5 := fact449 m; have f6 := fact472 q; have f7 := fact470 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_23 {r : Register} (h : Frame r (-1) false 2) (n : No r (-1) false 2 5 2) (m : No r (-1) false 2 6 3) : False := by
  have f0 := fact473 h; have f1 := fact448 h; have f2 := fact466 n; have f3 := fact449 m
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_31 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 3) (m : No r (-1) false 2 6 1) : False := by
  have f0 := fact432 h; have f1 := fact442 h; have f2 := fact434 h; have f3 := fact443 h
  have f4 := fact452 h; have f5 := fact468 n; have f6 := fact445 m; have f7 := fact472 q
  have f8 := fact470 q; have f9 := fact439 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_00 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (m : No r (-1) false 2 6 0) : False := by
  have f0 := fact432 h; have f1 := fact442 h; have f2 := fact433 h; have f3 := fact434 h
  have f4 := fact443 h; have f5 := fact435 m; have f6 := fact474 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_01 {r : Register} (h : Frame r (-1) false 2) (n : No r (-1) false 2 5 0) (m : No r (-1) false 2 6 1) : False := by
  have f0 := fact432 h; have f1 := fact441 h; have f2 := fact442 h; have f3 := fact434 h
  have f4 := fact443 h; have f5 := fact444 n; have f6 := fact445 m; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_02 {r : Register} (h : Frame r (-1) false 2) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 0) (m : No r (-1) false 2 6 2) : False := by
  have f0 := fact450 h; have f1 := fact442 h; have f2 := fact433 h; have f3 := fact443 h
  have f4 := fact447 h; have f5 := fact444 n; have f6 := fact461 m; have f7 := fact462 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_03 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (m : No r (-1) false 2 6 3) : False := by
  have f0 := fact448 h; have f1 := fact449 m; have f2 := fact475 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_11 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 1) : False := by
  have f0 := fact450 h; have f1 := fact432 h; have f2 := fact442 h; have f3 := fact433 h
  have f4 := fact434 h; have f5 := fact443 h; have f6 := fact447 h; have f7 := fact457 n
  have f8 := fact475 q; have f9 := fact460 p; have f10 := fact440 p; have f11 := fact462 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_12 {r : Register} (h : Frame r (-1) false 2) (p : Yes r (-1) false 2 4) (m : No r (-1) false 2 6 2) : False := by
  have f0 := fact450 h; have f1 := fact432 h; have f2 := fact442 h; have f3 := fact434 h
  have f4 := fact443 h; have f5 := fact461 m; have f6 := fact460 p; have f7 := fact440 p
  have f8 := fact462 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_21 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 2) (m : No r (-1) false 2 6 1) : False := by
  have f0 := fact450 h; have f1 := fact432 h; have f2 := fact442 h; have f3 := fact433 h
  have f4 := fact434 h; have f5 := fact443 h; have f6 := fact447 h; have f7 := fact476 h
  have f8 := fact464 n; have f9 := fact477 n; have f10 := fact445 m; have f11 := fact474 q
  have f12 := fact475 q; have f13 := fact460 p; have f14 := fact440 p; have f15 := fact462 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_22 {r : Register} (h : Frame r (-1) false 2) (p : Yes r (-1) false 2 4) (m : No r (-1) false 2 6 2) : False := by
  have f0 := fact432 h; have f1 := fact451 h; have f2 := fact434 h; have f3 := fact453 h
  have f4 := fact461 m; have f5 := fact460 p; have f6 := fact440 p; have f7 := fact462 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_31 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 4) (n : No r (-1) false 2 5 3) : False := by
  have f0 := fact432 h; have f1 := fact442 h; have f2 := fact433 h; have f3 := fact446 h
  have f4 := fact447 h; have f5 := fact468 n; have f6 := fact475 q; have f7 := fact440 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_00 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (m : No r (-1) false 2 6 0) : False := by
  have f0 := fact448 h; have f1 := fact435 m; have f2 := fact478 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_01 {r : Register} (h : Frame r (-1) false 2) (n : No r (-1) false 2 5 0) (m : No r (-1) false 2 6 1) : False := by
  have f0 := fact432 h; have f1 := fact441 h; have f2 := fact442 h; have f3 := fact434 h
  have f4 := fact443 h; have f5 := fact444 n; have f6 := fact445 m; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_02 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 4) : False := by
  have f0 := fact432 h; have f1 := fact442 h; have f2 := fact433 h; have f3 := fact434 h
  have f4 := fact443 h; have f5 := fact479 q; have f6 := fact440 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_23 {r : Register} (h : Frame r (-1) false 2) (n : No r (-1) false 2 5 2) (m : No r (-1) false 2 6 3) : False := by
  have f0 := fact473 h; have f1 := fact448 h; have f2 := fact466 n; have f3 := fact449 m
  clear * - f0 f1 f2 f3
  close_case

private theorem case_m02 {r : Register} (h : Frame r (-1) false 2) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false i.val).contains r false 2) (h4 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 4).contains r false 2) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 5).contains r false 2 ∨ (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 6).contains r false 2 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m02_0_00 h q p m
    · exact cell_m02_0_01 h n m
    · exact cell_m02_0_02 h q p n
    · exact cell_m02_0_03 h q n m
    · exact cell_m02_0_00 h q p m
    · exact cell_m02_0_11 h q p n
    · exact cell_m02_0_12 h p m
    · exact cell_m02_0_13 h q p n m
    · exact cell_m02_0_00 h q p m
    · exact cell_m02_0_21 h q p n m
    · exact cell_m02_0_12 h p m
    · exact cell_m02_0_23 h q p n m
    · exact cell_m02_0_00 h q p m
    · exact cell_m02_0_31 h q p n m
    · exact cell_m02_0_32 h q p n m
    · exact cell_m02_0_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m02_1_00 h q m
    · exact cell_m02_1_01 h n m
    · exact cell_m02_1_02 h q p
    · exact cell_m02_1_03 h q p n m
    · exact cell_m02_1_00 h q m
    · exact cell_m02_1_02 h q p
    · exact cell_m02_1_02 h q p
    · exact cell_m02_1_13 h q m
    · exact cell_m02_1_00 h q m
    · exact cell_m02_1_02 h q p
    · exact cell_m02_1_02 h q p
    · exact cell_m02_1_23 h n m
    · exact cell_m02_1_00 h q m
    · exact cell_m02_1_31 h q p n m
    · exact cell_m02_1_02 h q p
    · exact cell_m02_1_13 h q m
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m02_2_00 h q m
    · exact cell_m02_2_01 h n m
    · exact cell_m02_2_02 h p n m
    · exact cell_m02_2_03 h q m
    · exact cell_m02_2_00 h q m
    · exact cell_m02_2_11 h q p n
    · exact cell_m02_2_12 h p m
    · exact cell_m02_2_03 h q m
    · exact cell_m02_2_00 h q m
    · exact cell_m02_2_21 h q p n m
    · exact cell_m02_2_22 h p m
    · exact cell_m02_2_03 h q m
    · exact cell_m02_2_00 h q m
    · exact cell_m02_2_31 h q p n
    · exact cell_m02_2_31 h q p n
    · exact cell_m02_2_03 h q m
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m02_3_00 h q m
    · exact cell_m02_3_01 h n m
    · exact cell_m02_3_02 h q p
    · exact cell_m02_3_02 h q p
    · exact cell_m02_3_00 h q m
    · exact cell_m02_3_02 h q p
    · exact cell_m02_3_02 h q p
    · exact cell_m02_3_02 h q p
    · exact cell_m02_3_00 h q m
    · exact cell_m02_3_02 h q p
    · exact cell_m02_3_02 h q p
    · exact cell_m02_3_23 h n m
    · exact cell_m02_3_00 h q m
    · exact cell_m02_3_02 h q p
    · exact cell_m02_3_02 h q p
    · exact cell_m02_3_02 h q p

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_00 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (m : No r (-1) true 0 6 0) : False := by
  have f0 := fact480 h; have f1 := fact481 h; have f2 := fact482 h; have f3 := fact483 m
  have f4 := fact484 q; have f5 := fact485 q; have f6 := fact486 q; have f7 := fact487 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_01 {r : Register} (h : Frame r (-1) true 0) (n : No r (-1) true 0 5 0) (m : No r (-1) true 0 6 1) : False := by
  have f0 := fact488 h; have f1 := fact489 h; have f2 := fact482 h; have f3 := fact490 n
  have f4 := fact491 m; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_02 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 5 0) : False := by
  have f0 := fact492 h; have f1 := fact480 h; have f2 := fact481 h; have f3 := fact489 h
  have f4 := fact482 h; have f5 := fact493 h; have f6 := fact490 n; have f7 := fact484 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_03 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 5 0) (m : No r (-1) true 0 6 3) : False := by
  have f0 := fact494 h; have f1 := fact490 n; have f2 := fact495 m; have f3 := fact484 q
  have f4 := fact486 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_11 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 1) (m : No r (-1) true 0 6 1) : False := by
  have f0 := fact480 h; have f1 := fact481 h; have f2 := fact482 h; have f3 := fact496 n
  have f4 := fact497 n; have f5 := fact491 m; have f6 := fact485 q; have f7 := fact486 q
  have f8 := fact498 p; have f9 := fact499 p; have f10 := fact500 p; have f11 := fact487 p
  have f12 := fact501 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_12 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 1) (m : No r (-1) true 0 6 2) : False := by
  have f0 := fact502 h; have f1 := fact480 h; have f2 := fact481 h; have f3 := fact482 h
  have f4 := fact496 n; have f5 := fact503 m; have f6 := fact485 q; have f7 := fact486 q
  have f8 := fact499 p; have f9 := fact487 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_13 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 1) (m : No r (-1) true 0 6 3) : False := by
  have f0 := fact480 h; have f1 := fact504 h; have f2 := fact505 n; have f3 := fact497 n
  have f4 := fact495 m; have f5 := fact484 q; have f6 := fact506 q; have f7 := fact485 q
  have f8 := fact486 q; have f9 := fact500 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_21 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 2) (m : No r (-1) true 0 6 1) : False := by
  have f0 := fact480 h; have f1 := fact481 h; have f2 := fact504 h; have f3 := fact482 h
  have f4 := fact507 n; have f5 := fact491 m; have f6 := fact484 q; have f7 := fact485 q
  have f8 := fact486 q; have f9 := fact508 p; have f10 := fact498 p; have f11 := fact499 p
  have f12 := fact487 p; have f13 := fact509 p; have f14 := fact501 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_22 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 2) : False := by
  have f0 := fact480 h; have f1 := fact481 h; have f2 := fact504 h; have f3 := fact482 h
  have f4 := fact507 n; have f5 := fact484 q; have f6 := fact485 q; have f7 := fact486 q
  have f8 := fact508 p; have f9 := fact499 p; have f10 := fact487 p; have f11 := fact509 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_23 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 5 2) (m : No r (-1) true 0 6 3) : False := by
  have f0 := fact488 h; have f1 := fact480 h; have f2 := fact510 h; have f3 := fact489 h
  have f4 := fact482 h; have f5 := fact511 n; have f6 := fact495 m; have f7 := fact484 q
  have f8 := fact506 q; have f9 := fact485 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_31 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 3) : False := by
  have f0 := fact492 h; have f1 := fact480 h; have f2 := fact504 h; have f3 := fact489 h
  have f4 := fact493 h; have f5 := fact512 n; have f6 := fact513 n; have f7 := fact484 q
  have f8 := fact486 q; have f9 := fact500 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_32 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 3) (m : No r (-1) true 0 6 2) : False := by
  have f0 := fact492 h; have f1 := fact480 h; have f2 := fact481 h; have f3 := fact514 h
  have f4 := fact493 h; have f5 := fact512 n; have f6 := fact503 m; have f7 := fact484 q
  have f8 := fact508 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_33 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 3) (m : No r (-1) true 0 6 3) : False := by
  have f0 := fact480 h; have f1 := fact504 h; have f2 := fact512 n; have f3 := fact513 n
  have f4 := fact495 m; have f5 := fact484 q; have f6 := fact506 q; have f7 := fact485 q
  have f8 := fact486 q; have f9 := fact515 p; have f10 := fact500 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_00 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (m : No r (-1) true 0 6 0) : False := by
  have f0 := fact493 h; have f1 := fact494 h; have f2 := fact483 m; have f3 := fact516 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_01 {r : Register} (h : Frame r (-1) true 0) (n : No r (-1) true 0 5 0) (m : No r (-1) true 0 6 1) : False := by
  have f0 := fact488 h; have f1 := fact489 h; have f2 := fact482 h; have f3 := fact490 n
  have f4 := fact491 m; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_02 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 4) : False := by
  have f0 := fact492 h; have f1 := fact481 h; have f2 := fact489 h; have f3 := fact517 h
  have f4 := fact482 h; have f5 := fact516 q; have f6 := fact508 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_03 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 0) (m : No r (-1) true 0 6 3) : False := by
  have f0 := fact492 h; have f1 := fact481 h; have f2 := fact489 h; have f3 := fact517 h
  have f4 := fact482 h; have f5 := fact490 n; have f6 := fact495 m; have f7 := fact518 q
  have f8 := fact515 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_13 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (m : No r (-1) true 0 6 3) : False := by
  have f0 := fact492 h; have f1 := fact481 h; have f2 := fact489 h; have f3 := fact517 h
  have f4 := fact482 h; have f5 := fact495 m; have f6 := fact519 q; have f7 := fact518 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_23 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 5 2) (m : No r (-1) true 0 6 3) : False := by
  have f0 := fact488 h; have f1 := fact520 h; have f2 := fact480 h; have f3 := fact510 h
  have f4 := fact489 h; have f5 := fact517 h; have f6 := fact482 h; have f7 := fact521 h
  have f8 := fact511 n; have f9 := fact495 m; have f10 := fact519 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_31 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 3) (m : No r (-1) true 0 6 1) : False := by
  have f0 := fact492 h; have f1 := fact481 h; have f2 := fact489 h; have f3 := fact517 h
  have f4 := fact482 h; have f5 := fact512 n; have f6 := fact491 m; have f7 := fact519 q
  have f8 := fact518 q; have f9 := fact508 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_00 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 4) (m : No r (-1) true 0 6 0) : False := by
  have f0 := fact480 h; have f1 := fact481 h; have f2 := fact482 h; have f3 := fact483 m
  have f4 := fact522 q; have f5 := fact523 q; have f6 := fact487 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_01 {r : Register} (h : Frame r (-1) true 0) (n : No r (-1) true 0 5 0) (m : No r (-1) true 0 6 1) : False := by
  have f0 := fact488 h; have f1 := fact489 h; have f2 := fact482 h; have f3 := fact490 n
  have f4 := fact491 m; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_02 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 0) (m : No r (-1) true 0 6 2) : False := by
  have f0 := fact480 h; have f1 := fact481 h; have f2 := fact504 h; have f3 := fact482 h
  have f4 := fact493 h; have f5 := fact490 n; have f6 := fact503 m; have f7 := fact522 q
  have f8 := fact524 q; have f9 := fact523 q; have f10 := fact508 p; have f11 := fact487 p
  have f12 := fact509 p; have f13 := fact525 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_03 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (m : No r (-1) true 0 6 3) : False := by
  have f0 := fact494 h; have f1 := fact495 m; have f2 := fact523 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_11 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 5 1) : False := by
  have f0 := fact504 h; have f1 := fact496 n; have f2 := fact526 q; have f3 := fact523 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_12 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 5 1) (m : No r (-1) true 0 6 2) : False := by
  have f0 := fact502 h; have f1 := fact527 h; have f2 := fact528 h; have f3 := fact482 h
  have f4 := fact496 n; have f5 := fact503 m; have f6 := fact526 q; have f7 := fact523 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_21 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 2) (m : No r (-1) true 0 6 1) : False := by
  have f0 := fact480 h; have f1 := fact481 h; have f2 := fact482 h; have f3 := fact507 n
  have f4 := fact529 n; have f5 := fact491 m; have f6 := fact522 q; have f7 := fact524 q
  have f8 := fact523 q; have f9 := fact508 p; have f10 := fact487 p; have f11 := fact509 p
  have f12 := fact525 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_22 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 2) (m : No r (-1) true 0 6 2) : False := by
  have f0 := fact480 h; have f1 := fact481 h; have f2 := fact504 h; have f3 := fact482 h
  have f4 := fact507 n; have f5 := fact503 m; have f6 := fact530 q; have f7 := fact524 q
  have f8 := fact523 q; have f9 := fact508 p; have f10 := fact487 p; have f11 := fact509 p
  have f12 := fact525 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_31 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 4) (n : No r (-1) true 0 5 3) : False := by
  have f0 := fact480 h; have f1 := fact481 h; have f2 := fact482 h; have f3 := fact493 h
  have f4 := fact512 n; have f5 := fact523 q; have f6 := fact487 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_32 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 5 3) (m : No r (-1) true 0 6 2) : False := by
  have f0 := fact492 h; have f1 := fact480 h; have f2 := fact481 h; have f3 := fact514 h
  have f4 := fact493 h; have f5 := fact512 n; have f6 := fact503 m; have f7 := fact523 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_00 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (m : No r (-1) true 0 6 0) : False := by
  have f0 := fact494 h; have f1 := fact483 m; have f2 := fact531 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_01 {r : Register} (h : Frame r (-1) true 0) (n : No r (-1) true 0 5 0) (m : No r (-1) true 0 6 1) : False := by
  have f0 := fact488 h; have f1 := fact489 h; have f2 := fact482 h; have f3 := fact490 n
  have f4 := fact491 m; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_02 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 4) : False := by
  have f0 := fact492 h; have f1 := fact480 h; have f2 := fact481 h; have f3 := fact489 h
  have f4 := fact482 h; have f5 := fact532 q; have f6 := fact487 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_23 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 5 2) (m : No r (-1) true 0 6 3) : False := by
  have f0 := fact488 h; have f1 := fact480 h; have f2 := fact510 h; have f3 := fact489 h
  have f4 := fact482 h; have f5 := fact511 n; have f6 := fact495 m; have f7 := fact533 q
  have f8 := fact532 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

private theorem case_m10 {r : Register} (h : Frame r (-1) true 0) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false i.val).contains r true 0) (h4 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 4).contains r true 0) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 5).contains r true 0 ∨ (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 6).contains r true 0 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m10_0_00 h q p m
    · exact cell_m10_0_01 h n m
    · exact cell_m10_0_02 h q n
    · exact cell_m10_0_03 h q n m
    · exact cell_m10_0_00 h q p m
    · exact cell_m10_0_11 h q p n m
    · exact cell_m10_0_12 h q p n m
    · exact cell_m10_0_13 h q p n m
    · exact cell_m10_0_00 h q p m
    · exact cell_m10_0_21 h q p n m
    · exact cell_m10_0_22 h q p n
    · exact cell_m10_0_23 h q n m
    · exact cell_m10_0_00 h q p m
    · exact cell_m10_0_31 h q p n
    · exact cell_m10_0_32 h q p n m
    · exact cell_m10_0_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m10_1_00 h q m
    · exact cell_m10_1_01 h n m
    · exact cell_m10_1_02 h q p
    · exact cell_m10_1_03 h q p n m
    · exact cell_m10_1_00 h q m
    · exact cell_m10_1_02 h q p
    · exact cell_m10_1_02 h q p
    · exact cell_m10_1_13 h q m
    · exact cell_m10_1_00 h q m
    · exact cell_m10_1_02 h q p
    · exact cell_m10_1_02 h q p
    · exact cell_m10_1_23 h q n m
    · exact cell_m10_1_00 h q m
    · exact cell_m10_1_31 h q p n m
    · exact cell_m10_1_02 h q p
    · exact cell_m10_1_13 h q m
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m10_2_00 h q p m
    · exact cell_m10_2_01 h n m
    · exact cell_m10_2_02 h q p n m
    · exact cell_m10_2_03 h q m
    · exact cell_m10_2_00 h q p m
    · exact cell_m10_2_11 h q n
    · exact cell_m10_2_12 h q n m
    · exact cell_m10_2_03 h q m
    · exact cell_m10_2_00 h q p m
    · exact cell_m10_2_21 h q p n m
    · exact cell_m10_2_22 h q p n m
    · exact cell_m10_2_03 h q m
    · exact cell_m10_2_00 h q p m
    · exact cell_m10_2_31 h q p n
    · exact cell_m10_2_32 h q n m
    · exact cell_m10_2_03 h q m
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m10_3_00 h q m
    · exact cell_m10_3_01 h n m
    · exact cell_m10_3_02 h q p
    · exact cell_m10_3_02 h q p
    · exact cell_m10_3_00 h q m
    · exact cell_m10_3_02 h q p
    · exact cell_m10_3_02 h q p
    · exact cell_m10_3_02 h q p
    · exact cell_m10_3_00 h q m
    · exact cell_m10_3_02 h q p
    · exact cell_m10_3_02 h q p
    · exact cell_m10_3_23 h q n m
    · exact cell_m10_3_00 h q m
    · exact cell_m10_3_02 h q p
    · exact cell_m10_3_02 h q p
    · exact cell_m10_3_02 h q p

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_00 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (m : No r (-1) true 1 6 0) : False := by
  have f0 := fact534 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact537 h
  have f4 := fact538 h; have f5 := fact539 h; have f6 := fact540 m; have f7 := fact541 q
  have f8 := fact542 q; have f9 := fact543 q; have f10 := fact544 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_01 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 5 0) : False := by
  have f0 := fact534 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact537 h
  have f4 := fact538 h; have f5 := fact539 h; have f6 := fact545 h; have f7 := fact546 n
  have f8 := fact541 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_03 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 5 0) (m : No r (-1) true 1 6 3) : False := by
  have f0 := fact535 h; have f1 := fact537 h; have f2 := fact538 h; have f3 := fact547 h
  have f4 := fact546 n; have f5 := fact548 m; have f6 := fact541 q; have f7 := fact549 q
  have f8 := fact542 q; have f9 := fact543 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_10 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 1) (m : No r (-1) true 1 6 0) : False := by
  have f0 := fact550 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact537 h
  have f4 := fact538 h; have f5 := fact539 h; have f6 := fact551 n; have f7 := fact540 m
  have f8 := fact542 q; have f9 := fact543 q; have f10 := fact544 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_11 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 1) (m : No r (-1) true 1 6 1) : False := by
  have f0 := fact534 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact537 h
  have f4 := fact538 h; have f5 := fact539 h; have f6 := fact552 n; have f7 := fact553 n
  have f8 := fact554 m; have f9 := fact541 q; have f10 := fact549 q; have f11 := fact542 q
  have f12 := fact543 q; have f13 := fact555 p; have f14 := fact556 p; have f15 := fact557 p
  have f16 := fact558 p; have f17 := fact544 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_12 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 1) (m : No r (-1) true 1 6 2) : False := by
  have f0 := fact534 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact537 h
  have f4 := fact538 h; have f5 := fact539 h; have f6 := fact552 n; have f7 := fact559 m
  have f8 := fact542 q; have f9 := fact543 q; have f10 := fact557 p; have f11 := fact544 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_13 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 1) (m : No r (-1) true 1 6 3) : False := by
  have f0 := fact535 h; have f1 := fact537 h; have f2 := fact538 h; have f3 := fact551 n
  have f4 := fact553 n; have f5 := fact548 m; have f6 := fact541 q; have f7 := fact549 q
  have f8 := fact542 q; have f9 := fact543 q; have f10 := fact558 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_21 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 2) (m : No r (-1) true 1 6 1) : False := by
  have f0 := fact534 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact537 h
  have f4 := fact538 h; have f5 := fact539 h; have f6 := fact560 n; have f7 := fact554 m
  have f8 := fact541 q; have f9 := fact549 q; have f10 := fact542 q; have f11 := fact543 q
  have f12 := fact555 p; have f13 := fact561 p; have f14 := fact544 p; have f15 := fact562 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_22 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 2) : False := by
  have f0 := fact534 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact537 h
  have f4 := fact563 h; have f5 := fact538 h; have f6 := fact539 h; have f7 := fact560 n
  have f8 := fact541 q; have f9 := fact549 q; have f10 := fact542 q; have f11 := fact543 q
  have f12 := fact557 p; have f13 := fact544 p; have f14 := fact564 p; have f15 := fact565 p
  have f16 := fact562 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_23 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 5 2) (m : No r (-1) true 1 6 3) : False := by
  have f0 := fact550 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact537 h
  have f4 := fact563 h; have f5 := fact538 h; have f6 := fact539 h; have f7 := fact566 n
  have f8 := fact548 m; have f9 := fact542 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_31 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 3) : False := by
  have f0 := fact534 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact537 h
  have f4 := fact538 h; have f5 := fact539 h; have f6 := fact545 h; have f7 := fact567 n
  have f8 := fact568 n; have f9 := fact541 q; have f10 := fact543 q; have f11 := fact558 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_32 {r : Register} (h : Frame r (-1) true 1) (n : No r (-1) true 1 5 3) (m : No r (-1) true 1 6 2) : False := by
  have f0 := fact550 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact537 h
  have f4 := fact538 h; have f5 := fact539 h; have f6 := fact545 h; have f7 := fact567 n
  have f8 := fact559 m; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_33 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 3) (m : No r (-1) true 1 6 3) : False := by
  have f0 := fact535 h; have f1 := fact537 h; have f2 := fact538 h; have f3 := fact567 n
  have f4 := fact568 n; have f5 := fact548 m; have f6 := fact541 q; have f7 := fact549 q
  have f8 := fact542 q; have f9 := fact543 q; have f10 := fact555 p; have f11 := fact558 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_00 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (p : Yes r (-1) true 1 4) : False := by
  have f0 := fact550 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact538 h
  have f4 := fact539 h; have f5 := fact569 h; have f6 := fact547 h; have f7 := fact570 q
  have f8 := fact571 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_03 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (m : No r (-1) true 1 6 3) : False := by
  have f0 := fact550 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact563 h
  have f4 := fact538 h; have f5 := fact539 h; have f6 := fact569 h; have f7 := fact548 m
  have f8 := fact572 q; have f9 := fact573 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_00 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (m : No r (-1) true 1 6 0) : False := by
  have f0 := fact534 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact537 h
  have f4 := fact538 h; have f5 := fact539 h; have f6 := fact540 m; have f7 := fact574 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_01 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 0) (m : No r (-1) true 1 6 1) : False := by
  have f0 := fact550 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact537 h
  have f4 := fact563 h; have f5 := fact538 h; have f6 := fact539 h; have f7 := fact545 h
  have f8 := fact546 n; have f9 := fact575 n; have f10 := fact554 m; have f11 := fact574 q
  have f12 := fact576 q; have f13 := fact577 q; have f14 := fact578 q; have f15 := fact562 p
  have f16 := fact579 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_02 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 0) (m : No r (-1) true 1 6 2) : False := by
  have f0 := fact534 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact537 h
  have f4 := fact563 h; have f5 := fact538 h; have f6 := fact539 h; have f7 := fact545 h
  have f8 := fact546 n; have f9 := fact559 m; have f10 := fact580 q; have f11 := fact576 q
  have f12 := fact577 q; have f13 := fact578 q; have f14 := fact562 p; have f15 := fact579 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_03 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (m : No r (-1) true 1 6 3) : False := by
  have f0 := fact535 h; have f1 := fact536 h; have f2 := fact537 h; have f3 := fact538 h
  have f4 := fact539 h; have f5 := fact548 m; have f6 := fact577 q; have f7 := fact578 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_11 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 1) (m : No r (-1) true 1 6 1) : False := by
  have f0 := fact534 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact537 h
  have f4 := fact538 h; have f5 := fact539 h; have f6 := fact552 n; have f7 := fact554 m
  have f8 := fact581 q; have f9 := fact577 q; have f10 := fact578 q; have f11 := fact555 p
  have f12 := fact562 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_12 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 1) (m : No r (-1) true 1 6 2) : False := by
  have f0 := fact534 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact537 h
  have f4 := fact563 h; have f5 := fact538 h; have f6 := fact539 h; have f7 := fact552 n
  have f8 := fact559 m; have f9 := fact574 q; have f10 := fact581 q; have f11 := fact577 q
  have f12 := fact578 q; have f13 := fact555 p; have f14 := fact562 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_21 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 2) (m : No r (-1) true 1 6 1) : False := by
  have f0 := fact534 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact537 h
  have f4 := fact538 h; have f5 := fact539 h; have f6 := fact560 n; have f7 := fact582 n
  have f8 := fact554 m; have f9 := fact581 q; have f10 := fact577 q; have f11 := fact578 q
  have f12 := fact555 p; have f13 := fact562 p; have f14 := fact579 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_22 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 4) (n : No r (-1) true 1 5 2) (m : No r (-1) true 1 6 2) : False := by
  have f0 := fact583 h; have f1 := fact534 h; have f2 := fact535 h; have f3 := fact536 h
  have f4 := fact537 h; have f5 := fact538 h; have f6 := fact539 h; have f7 := fact560 n
  have f8 := fact559 m; have f9 := fact580 q; have f10 := fact581 q; have f11 := fact577 q
  have f12 := fact578 q; have f13 := fact555 p; have f14 := fact562 p; have f15 := fact579 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_31 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (n : No r (-1) true 1 5 3) : False := by
  have f0 := fact550 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact537 h
  have f4 := fact538 h; have f5 := fact539 h; have f6 := fact545 h; have f7 := fact567 n
  have f8 := fact578 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_32 {r : Register} (h : Frame r (-1) true 1) (n : No r (-1) true 1 5 3) (m : No r (-1) true 1 6 2) : False := by
  have f0 := fact550 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact537 h
  have f4 := fact538 h; have f5 := fact539 h; have f6 := fact545 h; have f7 := fact567 n
  have f8 := fact559 m; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_00 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 4) : False := by
  have f0 := fact550 h; have f1 := fact535 h; have f2 := fact536 h; have f3 := fact537 h
  have f4 := fact538 h; have f5 := fact539 h; have f6 := fact584 q; have f7 := fact544 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_03 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (m : No r (-1) true 1 6 3) : False := by
  have f0 := fact535 h; have f1 := fact536 h; have f2 := fact537 h; have f3 := fact538 h
  have f4 := fact539 h; have f5 := fact548 m; have f6 := fact585 q; have f7 := fact584 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

private theorem case_m11 {r : Register} (h : Frame r (-1) true 1) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false i.val).contains r true 1) (h4 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 4).contains r true 1) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 5).contains r true 1 ∨ (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 6).contains r true 1 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m11_0_00 h q p m
    · exact cell_m11_0_01 h q n
    · exact cell_m11_0_01 h q n
    · exact cell_m11_0_03 h q n m
    · exact cell_m11_0_10 h q p n m
    · exact cell_m11_0_11 h q p n m
    · exact cell_m11_0_12 h q p n m
    · exact cell_m11_0_13 h q p n m
    · exact cell_m11_0_00 h q p m
    · exact cell_m11_0_21 h q p n m
    · exact cell_m11_0_22 h q p n
    · exact cell_m11_0_23 h q n m
    · exact cell_m11_0_00 h q p m
    · exact cell_m11_0_31 h q p n
    · exact cell_m11_0_32 h n m
    · exact cell_m11_0_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_03 h q m
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_03 h q m
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_03 h q m
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_00 h q p
    · exact cell_m11_1_03 h q m
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m11_2_00 h q m
    · exact cell_m11_2_01 h q p n m
    · exact cell_m11_2_02 h q p n m
    · exact cell_m11_2_03 h q m
    · exact cell_m11_2_00 h q m
    · exact cell_m11_2_11 h q p n m
    · exact cell_m11_2_12 h q p n m
    · exact cell_m11_2_03 h q m
    · exact cell_m11_2_00 h q m
    · exact cell_m11_2_21 h q p n m
    · exact cell_m11_2_22 h q p n m
    · exact cell_m11_2_03 h q m
    · exact cell_m11_2_00 h q m
    · exact cell_m11_2_31 h q n
    · exact cell_m11_2_32 h n m
    · exact cell_m11_2_03 h q m
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m11_3_00 h q p
    · exact cell_m11_3_00 h q p
    · exact cell_m11_3_00 h q p
    · exact cell_m11_3_03 h q m
    · exact cell_m11_3_00 h q p
    · exact cell_m11_3_00 h q p
    · exact cell_m11_3_00 h q p
    · exact cell_m11_3_03 h q m
    · exact cell_m11_3_00 h q p
    · exact cell_m11_3_00 h q p
    · exact cell_m11_3_00 h q p
    · exact cell_m11_3_03 h q m
    · exact cell_m11_3_00 h q p
    · exact cell_m11_3_00 h q p
    · exact cell_m11_3_00 h q p
    · exact cell_m11_3_03 h q m

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_00 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 0) (m : No r (-1) true 2 6 0) : False := by
  have f0 := fact586 h; have f1 := fact587 h; have f2 := fact588 h; have f3 := fact589 n
  have f4 := fact590 m; have f5 := fact591 q; have f6 := fact592 q; have f7 := fact593 q
  have f8 := fact594 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_01 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 5 0) (m : No r (-1) true 2 6 1) : False := by
  have f0 := fact586 h; have f1 := fact595 h; have f2 := fact587 h; have f3 := fact596 h
  have f4 := fact597 h; have f5 := fact589 n; have f6 := fact598 m; have f7 := fact591 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_02 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 0) : False := by
  have f0 := fact586 h; have f1 := fact595 h; have f2 := fact587 h; have f3 := fact596 h
  have f4 := fact597 h; have f5 := fact589 n; have f6 := fact591 q; have f7 := fact593 q
  have f8 := fact594 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_03 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 5 0) (m : No r (-1) true 2 6 3) : False := by
  have f0 := fact595 h; have f1 := fact587 h; have f2 := fact599 h; have f3 := fact600 h
  have f4 := fact589 n; have f5 := fact601 m; have f6 := fact591 q; have f7 := fact602 q
  have f8 := fact592 q; have f9 := fact593 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_10 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 1) (m : No r (-1) true 2 6 0) : False := by
  have f0 := fact586 h; have f1 := fact587 h; have f2 := fact588 h; have f3 := fact603 n
  have f4 := fact590 m; have f5 := fact592 q; have f6 := fact593 q; have f7 := fact594 p
  have f8 := fact604 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_11 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 1) (m : No r (-1) true 2 6 1) : False := by
  have f0 := fact605 h; have f1 := fact586 h; have f2 := fact587 h; have f3 := fact588 h
  have f4 := fact603 n; have f5 := fact606 n; have f6 := fact607 n; have f7 := fact598 m
  have f8 := fact602 q; have f9 := fact592 q; have f10 := fact593 q; have f11 := fact608 p
  have f12 := fact609 p; have f13 := fact594 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_12 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (m : No r (-1) true 2 6 2) : False := by
  have f0 := fact586 h; have f1 := fact587 h; have f2 := fact610 h; have f3 := fact588 h
  have f4 := fact611 m; have f5 := fact591 q; have f6 := fact592 q; have f7 := fact593 q
  have f8 := fact608 p; have f9 := fact594 p; have f10 := fact612 p; have f11 := fact604 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_13 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 1) (m : No r (-1) true 2 6 3) : False := by
  have f0 := fact595 h; have f1 := fact587 h; have f2 := fact599 h; have f3 := fact607 n
  have f4 := fact601 m; have f5 := fact591 q; have f6 := fact602 q; have f7 := fact592 q
  have f8 := fact593 q; have f9 := fact609 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_20 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (m : No r (-1) true 2 6 0) : False := by
  have f0 := fact586 h; have f1 := fact587 h; have f2 := fact588 h; have f3 := fact590 m
  have f4 := fact591 q; have f5 := fact592 q; have f6 := fact593 q; have f7 := fact594 p
  have f8 := fact604 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_21 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 2) (m : No r (-1) true 2 6 1) : False := by
  have f0 := fact586 h; have f1 := fact587 h; have f2 := fact610 h; have f3 := fact588 h
  have f4 := fact597 h; have f5 := fact613 n; have f6 := fact598 m; have f7 := fact591 q
  have f8 := fact602 q; have f9 := fact592 q; have f10 := fact608 p; have f11 := fact594 p
  have f12 := fact612 p; have f13 := fact604 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_23 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 5 2) (m : No r (-1) true 2 6 3) : False := by
  have f0 := fact586 h; have f1 := fact595 h; have f2 := fact587 h; have f3 := fact588 h
  have f4 := fact599 h; have f5 := fact614 n; have f6 := fact601 m; have f7 := fact592 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_31 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 3) (m : No r (-1) true 2 6 1) : False := by
  have f0 := fact605 h; have f1 := fact615 h; have f2 := fact595 h; have f3 := fact587 h
  have f4 := fact599 h; have f5 := fact616 h; have f6 := fact597 h; have f7 := fact600 h
  have f8 := fact617 h; have f9 := fact618 n; have f10 := fact619 n; have f11 := fact598 m
  have f12 := fact591 q; have f13 := fact593 q; have f14 := fact609 p; have f15 := fact594 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_32 {r : Register} (h : Frame r (-1) true 2) (n : No r (-1) true 2 5 3) (m : No r (-1) true 2 6 2) : False := by
  have f0 := fact586 h; have f1 := fact595 h; have f2 := fact587 h; have f3 := fact599 h
  have f4 := fact596 h; have f5 := fact597 h; have f6 := fact618 n; have f7 := fact611 m
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_33 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 3) (m : No r (-1) true 2 6 3) : False := by
  have f0 := fact615 h; have f1 := fact595 h; have f2 := fact587 h; have f3 := fact599 h
  have f4 := fact616 h; have f5 := fact600 h; have f6 := fact617 h; have f7 := fact618 n
  have f8 := fact619 n; have f9 := fact601 m; have f10 := fact591 q; have f11 := fact602 q
  have f12 := fact592 q; have f13 := fact593 q; have f14 := fact620 p; have f15 := fact609 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_00 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (m : No r (-1) true 2 6 0) : False := by
  have f0 := fact597 h; have f1 := fact621 h; have f2 := fact590 m; have f3 := fact622 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_01 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 0) : False := by
  have f0 := fact586 h; have f1 := fact595 h; have f2 := fact588 h; have f3 := fact599 h
  have f4 := fact616 h; have f5 := fact589 n; have f6 := fact623 q; have f7 := fact620 p
  have f8 := fact594 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_03 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 0) (m : No r (-1) true 2 6 3) : False := by
  have f0 := fact586 h; have f1 := fact595 h; have f2 := fact588 h; have f3 := fact599 h
  have f4 := fact616 h; have f5 := fact589 n; have f6 := fact601 m; have f7 := fact623 q
  have f8 := fact620 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_11 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 4) : False := by
  have f0 := fact586 h; have f1 := fact595 h; have f2 := fact588 h; have f3 := fact599 h
  have f4 := fact616 h; have f5 := fact624 q; have f6 := fact623 q; have f7 := fact594 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_13 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (m : No r (-1) true 2 6 3) : False := by
  have f0 := fact586 h; have f1 := fact595 h; have f2 := fact588 h; have f3 := fact599 h
  have f4 := fact616 h; have f5 := fact601 m; have f6 := fact624 q; have f7 := fact623 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_00 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 4) (m : No r (-1) true 2 6 0) : False := by
  have f0 := fact586 h; have f1 := fact587 h; have f2 := fact588 h; have f3 := fact590 m
  have f4 := fact625 q; have f5 := fact626 q; have f6 := fact594 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_01 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 0) (m : No r (-1) true 2 6 1) : False := by
  have f0 := fact605 h; have f1 := fact586 h; have f2 := fact588 h; have f3 := fact621 h
  have f4 := fact627 n; have f5 := fact598 m; have f6 := fact626 q; have f7 := fact628 p
  have f8 := fact594 p; have f9 := fact629 p; have f10 := fact630 p; have f11 := fact631 p
  have f12 := fact612 p; have f13 := fact604 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_02 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 4) (m : No r (-1) true 2 6 2) : False := by
  have f0 := fact632 h; have f1 := fact588 h; have f2 := fact633 h; have f3 := fact611 m
  have f4 := fact626 q; have f5 := fact628 p; have f6 := fact594 p; have f7 := fact612 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_03 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (m : No r (-1) true 2 6 3) : False := by
  have f0 := fact621 h; have f1 := fact601 m; have f2 := fact626 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_11 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (n : No r (-1) true 2 5 1) : False := by
  have f0 := fact605 h; have f1 := fact606 n; have f2 := fact634 q; have f3 := fact626 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_21 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 2) (m : No r (-1) true 2 6 1) : False := by
  have f0 := fact605 h; have f1 := fact586 h; have f2 := fact595 h; have f3 := fact587 h
  have f4 := fact632 h; have f5 := fact588 h; have f6 := fact599 h; have f7 := fact616 h
  have f8 := fact633 h; have f9 := fact597 h; have f10 := fact635 h; have f11 := fact613 n
  have f12 := fact636 n; have f13 := fact598 m; have f14 := fact625 q; have f15 := fact637 q
  have f16 := fact626 q; have f17 := fact628 p; have f18 := fact594 p; have f19 := fact612 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_22 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 4) (m : No r (-1) true 2 6 2) : False := by
  have f0 := fact586 h; have f1 := fact595 h; have f2 := fact588 h; have f3 := fact599 h
  have f4 := fact611 m; have f5 := fact638 q; have f6 := fact612 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_31 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 4) (n : No r (-1) true 2 5 3) : False := by
  have f0 := fact586 h; have f1 := fact595 h; have f2 := fact587 h; have f3 := fact596 h
  have f4 := fact597 h; have f5 := fact618 n; have f6 := fact626 q; have f7 := fact594 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_00 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (m : No r (-1) true 2 6 0) : False := by
  have f0 := fact621 h; have f1 := fact590 m; have f2 := fact639 q; clear * - f0 f1 f2
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_01 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 4) : False := by
  have f0 := fact586 h; have f1 := fact595 h; have f2 := fact587 h; have f3 := fact588 h
  have f4 := fact599 h; have f5 := fact640 q; have f6 := fact594 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

private theorem case_m12 {r : Register} (h : Frame r (-1) true 2) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false i.val).contains r true 2) (h4 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 4).contains r true 2) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 5).contains r true 2 ∨ (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 6).contains r true 2 := by
  by_contra hn
  obtain ⟨n5,n6⟩ := not_or.mp hn
  have ok := valid h (by decide)
  have no5 := Shape.outside_bounds _ _ _ _ (ok 5) n5
  have no6 := Shape.outside_bounds _ _ _ _ (ok 6) n6
  have p := Shape.inside_bounds _ _ _ _ (ok 4) h4
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m12_0_00 h q p n m
    · exact cell_m12_0_01 h q n m
    · exact cell_m12_0_02 h q p n
    · exact cell_m12_0_03 h q n m
    · exact cell_m12_0_10 h q p n m
    · exact cell_m12_0_11 h q p n m
    · exact cell_m12_0_12 h q p m
    · exact cell_m12_0_13 h q p n m
    · exact cell_m12_0_20 h q p m
    · exact cell_m12_0_21 h q p n m
    · exact cell_m12_0_12 h q p m
    · exact cell_m12_0_23 h q n m
    · exact cell_m12_0_20 h q p m
    · exact cell_m12_0_31 h q p n m
    · exact cell_m12_0_32 h n m
    · exact cell_m12_0_33 h q p n m
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m12_1_00 h q m
    · exact cell_m12_1_01 h q p n
    · exact cell_m12_1_01 h q p n
    · exact cell_m12_1_03 h q p n m
    · exact cell_m12_1_00 h q m
    · exact cell_m12_1_11 h q p
    · exact cell_m12_1_11 h q p
    · exact cell_m12_1_13 h q m
    · exact cell_m12_1_00 h q m
    · exact cell_m12_1_11 h q p
    · exact cell_m12_1_11 h q p
    · exact cell_m12_1_13 h q m
    · exact cell_m12_1_00 h q m
    · exact cell_m12_1_11 h q p
    · exact cell_m12_1_11 h q p
    · exact cell_m12_1_13 h q m
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m12_2_00 h q p m
    · exact cell_m12_2_01 h q p n m
    · exact cell_m12_2_02 h q p m
    · exact cell_m12_2_03 h q m
    · exact cell_m12_2_00 h q p m
    · exact cell_m12_2_11 h q n
    · exact cell_m12_2_02 h q p m
    · exact cell_m12_2_03 h q m
    · exact cell_m12_2_00 h q p m
    · exact cell_m12_2_21 h q p n m
    · exact cell_m12_2_22 h q p m
    · exact cell_m12_2_03 h q m
    · exact cell_m12_2_00 h q p m
    · exact cell_m12_2_31 h q p n
    · exact cell_m12_2_31 h q p n
    · exact cell_m12_2_03 h q m
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no5 with n|n|n|n <;> rcases no6 with m|m|m|m
    · exact cell_m12_3_00 h q m
    · exact cell_m12_3_01 h q p
    · exact cell_m12_3_01 h q p
    · exact cell_m12_3_01 h q p
    · exact cell_m12_3_00 h q m
    · exact cell_m12_3_01 h q p
    · exact cell_m12_3_01 h q p
    · exact cell_m12_3_01 h q p
    · exact cell_m12_3_00 h q m
    · exact cell_m12_3_01 h q p
    · exact cell_m12_3_01 h q p
    · exact cell_m12_3_01 h q p
    · exact cell_m12_3_00 h q m
    · exact cell_m12_3_01 h q p
    · exact cell_m12_3_01 h q p
    · exact cell_m12_3_01 h q p

/-- **The short L entry of sign `-` against the opposite copy** at a `2` exit, in register
coordinates. -/
theorem arith : Arith false false := by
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
theorem bridge_arith : BridgeArith false false := by
  intro r prev par sec h sign m lat hb ho
  have F : Frame r prev par sec := ⟨h, m, lat⟩
  have q : Yes r prev par sec 1 := Shape.inside_bounds _ _ _ _ (valid F sign 1) hb
  have p : Yes r prev par sec 4 := Shape.inside_bounds _ _ _ _ (valid F sign 4) ho
  rcases sign with rfl | rfl <;> cases par <;> fin_cases sec
  · exact cell_p00_1_03 F q p
  · exact cell_p01_1_00 F q p
  · exact cell_p02_1_03 F q p
  · exact cell_p10_1_03 F q p
  · exact cell_p11_1_00 F q p
  · exact cell_p12_1_11 F q p
  · exact cell_m00_1_02 F q p
  · exact cell_m01_1_00 F q p
  · exact cell_m02_1_02 F q p
  · exact cell_m10_1_02 F q p
  · exact cell_m11_1_00 F q p
  · exact cell_m12_1_11 F q p

end FLatticePaper.Tiles.LOpp2TestsMinus
