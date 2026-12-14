import FLatticePaper.Tiles.LAltFrame
import Mathlib.Tactic.ClearExcept

/-! The register contradictions for the pieces of the elongated L entry of sign `-` at a `2` exit: a piece and the slot
translated by the alternate shift against the faces of the slot, and the slot and its alternate translate against the
faces of its standard translate (generated from the integer-set cuts). -/

namespace FLatticePaper.Tiles.LAltTestsTwoMinus

open FLatticePaper.Farey CorrectedRegisterDiagram CorrectedLevelTests LAltFrame Lean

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
  all_goals norm_num [shape,corrected,orientation,Shape.line,Shape.probe,Probe.line,Line.valid] at p q s m ⊢ <;> omega

set_option maxHeartbeats 400000 in
local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [shape,corrected,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,bias,displacement, oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,mulI] at x; exact x))

set_option hygiene false in
local macro "close_case" : tactic =>
  `(tactic| (all_goals first | omega | (rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;> rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;> omega)))

private theorem fact0 {r : Register} (b0 : Frame r 1 false 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact1 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact2 {r : Register} (b0 : Frame r 1 false 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact3 {r : Register} (b0 : Frame r 1 false 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact4 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact5 {r : Register} (b0 : Yes r 1 false 0 0) :
    r.X ≤ r.S + r.n + (1 - r.T - r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact6 {r : Register} (b0 : Yes r 1 false 0 5) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact7 {r : Register} (b0 : No r 1 false 0 4 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S - r.T) + -r.n) := by
  normalize_fact b0 0

private theorem fact8 {r : Register} (b0 : Frame r 1 false 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact9 {r : Register} (b0 : Frame r 1 false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact10 {r : Register} (b0 : No r 1 false 0 4 0) :
    r.Y - (r.M - 1 + r.M) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact11 {r : Register} (b0 : Yes r 1 false 0 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact12 {r : Register} (b0 : Frame r 1 false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact13 {r : Register} (b0 : Yes r 1 false 0 5) :
    r.Y - r.M + 2 * r.n ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact14 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact15 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact16 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact17 {r : Register} (b0 : Frame r 1 false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact18 {r : Register} (b0 : Frame r 1 false 0) :
    1 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.Y - (r.M - 1 + r.M) + (r.d - r.n) < 1 ∨ r.X - (r.M - r.S - r.T) + r.d ≤ r.S + r.T ∨ r.S + r.M ≤ r.X - (r.M - r.S - r.T) + r.d - r.T := by
  normalize_fact gap b0 4 0 1 0 1

private theorem fact19 {r : Register} (b0 : Frame r 1 false 0) :
    r.S + r.T < 1 + (r.X - (r.M - r.S - r.T) + -r.n) ∨ r.X - (r.M - r.S - r.T) + -r.n - (r.S + r.T) < -1 ∨ r.Y - (r.M - 1 + r.M) + (r.d + r.n) - 1 + 2 * r.T ≤ 0 ∨ r.M ≤ r.Y - (r.M - 1 + r.M) + (r.d + r.n) - 1 + 2 * r.T := by
  normalize_fact gap b0 4 3 (-1) 0 0

private theorem fact20 {r : Register} (b0 : Frame r 1 false 0) :
    r.S + r.T + r.n < r.X - (r.M - r.S - r.T) ∨ r.X - (r.M - r.S - r.T) < r.S + r.T + r.n ∨ r.Y - (r.M - 1 + r.M) + (r.d + r.n) ≤ 1 ∨ r.M ≤ r.Y - (r.M - 1 + r.M) + (r.d + r.n) - 1 := by
  normalize_fact gap b0 4 3 0 0 0

private theorem fact21 {r : Register} (b0 : Frame r 1 false 0) :
    1 < r.X - r.M ∨ r.X - r.M < 1 ∨ r.Y ≤ 2 * r.T + r.M ∨ r.M ≤ r.Y - r.M - 2 * r.T := by
  normalize_fact gap b0 5 2 1 0 0

private theorem fact22 {r : Register} (b0 : No r 1 false 0 4 0) :
    r.Y - (r.M - 1 + r.M) + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T) < r.X - (r.M - r.S - r.T) + r.d := by
  normalize_fact b0 7

private theorem fact23 {r : Register} (b0 : Yes r 1 false 0 3) :
    -4 ≤ r.Y - (r.M + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact24 {r : Register} (b0 : Yes r 1 false 0 3) :
    -2 < r.Y - (r.M + 1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact25 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact26 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact27 {r : Register} (b0 : Yes r 1 false 0 5) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact28 {r : Register} (b0 : Yes r 1 false 0 5) :
    r.M < 2 + r.X ∨ 2 * (2 * (r.S + r.T)) + r.Y ≤ r.M := by
  normalize_fact b0 2 3

private theorem fact29 {r : Register} (b0 : Yes r 1 false 0 5) :
    r.M < 1 + r.X ∨ 2 * (r.S + r.T) + r.Y ≤ r.M := by
  normalize_fact b0 2 4

private theorem fact30 {r : Register} (b0 : Yes r 1 false 0 5) :
    r.M < r.X ∨ r.Y ≤ r.M := by
  normalize_fact b0 2 5

private theorem fact31 {r : Register} (b0 : No r 1 false 0 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1 + r.M) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact32 {r : Register} (b0 : No r 1 false 0 4 2) :
    r.X ≤ 4 + (r.M - r.S - r.T) := by
  normalize_fact b0 0

private theorem fact33 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.Y - (r.M + 1 + r.M) + 2 * r.n ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem fact34 {r : Register} (b0 : Frame r 1 false 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact35 {r : Register} (b0 : Frame r 1 false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact36 {r : Register} (b0 : No r 1 false 0 4 3) :
    r.S + r.T + r.n < r.X - (r.M - r.S - r.T) ∨ r.Y - (r.M - 1 + r.M) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact37 {r : Register} (b0 : Yes r 1 false 0 5) :
    r.Y - r.M + 2 * r.n < 2 * (r.S + r.T) ∨ 1 ≤ r.X - r.M + (-r.d + -r.n) := by
  normalize_fact b0 1 5

private theorem fact38 {r : Register} (b0 : Frame r 1 false 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact39 {r : Register} (b0 : No r 1 false 0 6 0) :
    r.Y - (r.M - 1 + r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact40 {r : Register} (b0 : No r 1 false 0 6 0) :
    r.Y - (r.M - 1 + r.M + 1) + (r.d - r.n) < 1 ∨ r.S + r.T < r.X - r.M + r.d := by
  normalize_fact b0 6

private theorem fact41 {r : Register} (b0 : Yes r 1 false 0 4) :
    -4 ≤ r.Y - (r.M - 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact42 {r : Register} (b0 : Yes r 1 false 0 4) :
    1 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ r.S + r.T := by
  normalize_fact b0 0 6

private theorem fact43 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.Y - (r.M - 1 + r.M) + 2 * r.n ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact44 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.M ≤ r.X + 4 + r.T + r.S := by
  normalize_fact b0 2 0

private theorem fact45 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.X - (r.M - r.S - r.T) < 2 + (r.S + r.T) + r.n ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y - (r.M - 1 + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact46 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.X - (r.M - r.S - r.T) < 1 + (r.S + r.T) + r.n ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - (r.M - 1 + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact47 {r : Register} (b0 : No r 1 false 0 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1 + r.M + 1) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact48 {r : Register} (b0 : No r 1 false 0 6 2) :
    r.X - r.M < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M - 1 + r.M + 1) := by
  normalize_fact b0 6

private theorem fact49 {r : Register} (b0 : No r 1 false 0 6 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + -r.n) := by
  normalize_fact b0 0

private theorem fact50 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.X ≤ r.S + r.T + 4 + r.n + (r.M - r.S - r.T) := by
  normalize_fact b0 3 0

private theorem fact51 {r : Register} (b0 : Frame r 1 false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact52 {r : Register} (b0 : Frame r 1 false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact53 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact54 {r : Register} (b0 : Frame r 1 false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact55 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact56 {r : Register} (b0 : Frame r 1 false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact57 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.X ≤ r.S + r.n + (1 - r.T - r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact58 {r : Register} (b0 : Yes r 1 false 1 5) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact59 {r : Register} (b0 : No r 1 false 1 4 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S - r.T) + -r.n) := by
  normalize_fact b0 0

private theorem fact60 {r : Register} (b0 : Frame r 1 false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact61 {r : Register} (b0 : Yes r 1 false 1 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact62 {r : Register} (b0 : Yes r 1 false 1 5) :
    r.Y - r.M + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact63 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact64 {r : Register} (b0 : Frame r 1 false 1) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact65 {r : Register} (b0 : Frame r 1 false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact66 {r : Register} (b0 : Frame r 1 false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact67 {r : Register} (b0 : No r 1 false 1 4 0) :
    r.Y - (r.M - 1 + r.M) + 2 * r.n < 1 ∨ r.S + r.T < r.X - (r.M - r.S - r.T) + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact68 {r : Register} (b0 : Yes r 1 false 1 3) :
    -4 ≤ r.Y - (r.M + 1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact69 {r : Register} (b0 : Yes r 1 false 1 3) :
    -1 < r.Y - (r.M + 1 + r.M) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact70 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.Y - (r.M + 1 + r.M) + (r.d - r.n) ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem fact71 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact72 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact73 {r : Register} (b0 : Yes r 1 false 1 5) :
    r.M < 2 + r.X ∨ 2 * (2 * (r.S + r.T)) + r.Y ≤ r.M := by
  normalize_fact b0 2 3

private theorem fact74 {r : Register} (b0 : Yes r 1 false 1 5) :
    r.M < 1 + r.X ∨ 2 * (r.S + r.T) + r.Y ≤ r.M := by
  normalize_fact b0 2 4

private theorem fact75 {r : Register} (b0 : Yes r 1 false 1 5) :
    r.M < r.X ∨ r.Y ≤ r.M := by
  normalize_fact b0 2 5

private theorem fact76 {r : Register} (b0 : No r 1 false 1 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1 + r.M) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact77 {r : Register} (b0 : No r 1 false 1 4 2) :
    r.X ≤ 4 + (r.M - r.S - r.T) := by
  normalize_fact b0 0

private theorem fact78 {r : Register} (b0 : No r 1 false 1 4 3) :
    r.S + r.T + r.n < r.X - (r.M - r.S - r.T) ∨ r.Y - (r.M - 1 + r.M) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact79 {r : Register} (b0 : No r 1 false 1 6 0) :
    r.Y - (r.M - 1 + r.M + 1) + 2 * r.n < 0 ∨ 0 < r.X - r.M + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact80 {r : Register} (b0 : Yes r 1 false 1 4) :
    -4 ≤ r.Y - (r.M - 1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact81 {r : Register} (b0 : Yes r 1 false 1 4) :
    -4 < r.Y - (r.M - 1 + r.M) + 2 * r.n ∨ r.X - (r.M - r.S - r.T) + (-r.d + -r.n) ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 0 1

private theorem fact82 {r : Register} (b0 : Yes r 1 false 1 4) :
    -3 < r.Y - (r.M - 1 + r.M) + 2 * r.n ∨ r.X - (r.M - r.S - r.T) + (-r.d + -r.n) ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 0 2

private theorem fact83 {r : Register} (b0 : Yes r 1 false 1 4) :
    -2 < r.Y - (r.M - 1 + r.M) + 2 * r.n ∨ r.X - (r.M - r.S - r.T) + (-r.d + -r.n) ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 0 3

private theorem fact84 {r : Register} (b0 : Yes r 1 false 1 4) :
    -1 < r.Y - (r.M - 1 + r.M) + 2 * r.n ∨ r.X - (r.M - r.S - r.T) + (-r.d + -r.n) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact85 {r : Register} (b0 : Yes r 1 false 1 4) :
    0 < r.Y - (r.M - 1 + r.M) + 2 * r.n ∨ r.X - (r.M - r.S - r.T) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact86 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.X - (r.M - r.S - r.T) < 1 + (r.S + r.T) + r.n ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - (r.M - 1 + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact87 {r : Register} (b0 : No r 1 false 1 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1 + r.M + 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact88 {r : Register} (b0 : No r 1 false 1 6 2) :
    r.X - r.M < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M - 1 + r.M + 1) := by
  normalize_fact b0 6

private theorem fact89 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.Y - (r.M - 1 + r.M) + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact90 {r : Register} (b0 : No r 1 false 1 6 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + -r.n) := by
  normalize_fact b0 0

private theorem fact91 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.X ≤ r.S + r.T + 4 + r.n + (r.M - r.S - r.T) := by
  normalize_fact b0 3 0

private theorem fact92 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact93 {r : Register} (b0 : Frame r 1 false 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact94 {r : Register} (b0 : Frame r 1 false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact95 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact96 {r : Register} (b0 : Frame r 1 false 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact97 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.X ≤ r.S + r.n + (1 - r.T - r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact98 {r : Register} (b0 : Yes r 1 false 2 5) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact99 {r : Register} (b0 : No r 1 false 2 4 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S - r.T) + -r.n) := by
  normalize_fact b0 0

private theorem fact100 {r : Register} (b0 : Frame r 1 false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact101 {r : Register} (b0 : Yes r 1 false 2 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact102 {r : Register} (b0 : Yes r 1 false 2 5) :
    r.Y - r.M + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact103 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact104 {r : Register} (b0 : Frame r 1 false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact105 {r : Register} (b0 : Frame r 1 false 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact106 {r : Register} (b0 : Frame r 1 false 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact107 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact108 {r : Register} (b0 : No r 1 false 2 4 0) :
    r.Y - (r.M - 1 + r.M) + 2 * r.n < 1 ∨ r.S + r.T < r.X - (r.M - r.S - r.T) + (-r.d + -r.n) := by
  normalize_fact b0 6

private theorem fact109 {r : Register} (b0 : Yes r 1 false 2 3) :
    -1 < r.Y - (r.M + 1 + r.M) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact110 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact111 {r : Register} (b0 : No r 1 false 2 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1 + r.M) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact112 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact113 {r : Register} (b0 : No r 1 false 2 4 2) :
    r.X ≤ 4 + (r.M - r.S - r.T) := by
  normalize_fact b0 0

private theorem fact114 {r : Register} (b0 : Yes r 1 false 2 3) :
    -4 ≤ r.Y - (r.M + 1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact115 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.Y - (r.M + 1 + r.M) + (r.d - r.n) ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem fact116 {r : Register} (b0 : No r 1 false 2 4 3) :
    r.S + r.T + r.n < r.X - (r.M - r.S - r.T) ∨ r.Y - (r.M - 1 + r.M) + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact117 {r : Register} (b0 : No r 1 false 2 6 0) :
    r.Y - (r.M - 1 + r.M + 1) + 2 * r.n < 0 ∨ 0 < r.X - r.M + (-r.d + -r.n) := by
  normalize_fact b0 5

private theorem fact118 {r : Register} (b0 : Yes r 1 false 2 4) :
    -4 ≤ r.Y - (r.M - 1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact119 {r : Register} (b0 : Yes r 1 false 2 4) :
    -4 < r.Y - (r.M - 1 + r.M) + 2 * r.n ∨ r.X - (r.M - r.S - r.T) + (-r.d + -r.n) ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 0 1

private theorem fact120 {r : Register} (b0 : Yes r 1 false 2 4) :
    -3 < r.Y - (r.M - 1 + r.M) + 2 * r.n ∨ r.X - (r.M - r.S - r.T) + (-r.d + -r.n) ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 0 2

private theorem fact121 {r : Register} (b0 : Yes r 1 false 2 4) :
    -2 < r.Y - (r.M - 1 + r.M) + 2 * r.n ∨ r.X - (r.M - r.S - r.T) + (-r.d + -r.n) ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 0 3

private theorem fact122 {r : Register} (b0 : Yes r 1 false 2 4) :
    -1 < r.Y - (r.M - 1 + r.M) + 2 * r.n ∨ r.X - (r.M - r.S - r.T) + (-r.d + -r.n) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact123 {r : Register} (b0 : Yes r 1 false 2 4) :
    0 < r.Y - (r.M - 1 + r.M) + 2 * r.n ∨ r.X - (r.M - r.S - r.T) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact124 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.Y - (r.M - 1 + r.M) + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact125 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.X - (r.M - r.S - r.T) < 1 + (r.S + r.T) + r.n ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - (r.M - 1 + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact126 {r : Register} (b0 : Yes r 1 false 2 5) :
    -4 ≤ r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact127 {r : Register} (b0 : Yes r 1 false 2 5) :
    r.M < 3 + r.X ∨ 3 * (2 * (r.S + r.T)) + r.Y ≤ r.M := by
  normalize_fact b0 2 2

private theorem fact128 {r : Register} (b0 : No r 1 false 2 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1 + r.M + 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact129 {r : Register} (b0 : No r 1 false 2 6 2) :
    r.X - r.M < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M - 1 + r.M + 1) := by
  normalize_fact b0 6

private theorem fact130 {r : Register} (b0 : Yes r 1 false 2 5) :
    r.M < r.X ∨ r.Y ≤ r.M := by
  normalize_fact b0 2 5

private theorem fact131 {r : Register} (b0 : No r 1 false 2 6 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + -r.n) := by
  normalize_fact b0 0

private theorem fact132 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.X ≤ r.S + r.T + 4 + r.n + (r.M - r.S - r.T) := by
  normalize_fact b0 3 0

private theorem fact133 {r : Register} (b0 : Frame r 1 true 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact134 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact135 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact136 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact137 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact138 {r : Register} (b0 : Yes r 1 true 0 0) :
    r.X - (1 - r.T - r.S + r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact139 {r : Register} (b0 : Yes r 1 true 0 5) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact140 {r : Register} (b0 : No r 1 true 0 4 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S - r.T) + r.n) := by
  normalize_fact b0 0

private theorem fact141 {r : Register} (b0 : Frame r 1 true 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact142 {r : Register} (b0 : Frame r 1 true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact143 {r : Register} (b0 : No r 1 true 0 4 0) :
    r.Y - (r.M - 1 + r.M) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact144 {r : Register} (b0 : Yes r 1 true 0 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact145 {r : Register} (b0 : Frame r 1 true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact146 {r : Register} (b0 : Yes r 1 true 0 5) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact147 {r : Register} (b0 : Yes r 1 true 0 2) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact148 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact149 {r : Register} (b0 : Frame r 1 true 0) :
    1 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.Y - (r.M - 1 + r.M) + (r.d - r.n) < 1 ∨ r.X - (r.M - r.S - r.T) + r.d ≤ r.S + r.T ∨ r.S + r.M ≤ r.X - (r.M - r.S - r.T) + r.d - r.T := by
  normalize_fact gap b0 4 0 1 0 1

private theorem fact150 {r : Register} (b0 : No r 1 true 0 4 0) :
    r.Y - (r.M - 1 + r.M) + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T) < r.X - (r.M - r.S - r.T) + r.d := by
  normalize_fact b0 7

private theorem fact151 {r : Register} (b0 : Yes r 1 true 0 3) :
    -4 ≤ r.Y - (r.M + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact152 {r : Register} (b0 : Yes r 1 true 0 3) :
    -2 < r.Y - (r.M + 1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact153 {r : Register} (b0 : Yes r 1 true 0 3) :
    r.Y ≤ 2 * r.S + 4 + (r.M + 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact154 {r : Register} (b0 : Yes r 1 true 0 3) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact155 {r : Register} (b0 : Yes r 1 true 0 3) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact156 {r : Register} (b0 : Yes r 1 true 0 5) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact157 {r : Register} (b0 : Yes r 1 true 0 5) :
    0 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact158 {r : Register} (b0 : Yes r 1 true 0 5) :
    r.X - r.M + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact159 {r : Register} (b0 : No r 1 true 0 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1 + r.M)) := by
  normalize_fact b0 0

private theorem fact160 {r : Register} (b0 : Frame r 1 true 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact161 {r : Register} (b0 : No r 1 true 0 4 2) :
    r.X - (r.M - r.S - r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact162 {r : Register} (b0 : Frame r 1 true 0) :
    r.S + r.T < r.X - (r.M - r.S - r.T) + r.n ∨ r.X - (r.M - r.S - r.T) + r.n < r.S + r.T ∨ r.M + (r.Y - (r.M - 1 + r.M) + (-r.d - r.n)) ≤ 1 ∨ 1 ≤ r.Y - (r.M - 1 + r.M) + (-r.d - r.n) := by
  normalize_fact gap b0 4 3 0 (-1) 0

private theorem fact163 {r : Register} (b0 : No r 1 true 0 4 3) :
    r.S + r.T < r.X - (r.M - r.S - r.T) + r.n ∨ r.Y - (r.M - 1 + r.M) + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact164 {r : Register} (b0 : No r 1 true 0 4 3) :
    r.S + r.T - (r.X - (r.M - r.S - r.T) + r.n) < 1 ∨ 2 * (r.S + r.T) < 1 - (r.Y - (r.M - 1 + r.M) + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact165 {r : Register} (b0 : Frame r 1 true 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact166 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact167 {r : Register} (b0 : No r 1 true 0 6 0) :
    r.Y - (r.M - 1 + r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact168 {r : Register} (b0 : No r 1 true 0 6 0) :
    r.Y - (r.M - 1 + r.M + 1) + (r.d - r.n) < 1 ∨ r.S + r.T < r.X - r.M + r.d := by
  normalize_fact b0 6

private theorem fact169 {r : Register} (b0 : Yes r 1 true 0 4) :
    -4 ≤ r.Y - (r.M - 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact170 {r : Register} (b0 : Yes r 1 true 0 4) :
    -4 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 0 1

private theorem fact171 {r : Register} (b0 : Yes r 1 true 0 4) :
    -3 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 0 2

private theorem fact172 {r : Register} (b0 : Yes r 1 true 0 4) :
    -2 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 0 3

private theorem fact173 {r : Register} (b0 : Yes r 1 true 0 4) :
    -1 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact174 {r : Register} (b0 : Yes r 1 true 0 4) :
    0 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact175 {r : Register} (b0 : Yes r 1 true 0 4) :
    1 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ r.S + r.T := by
  normalize_fact b0 0 6

private theorem fact176 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.X - (r.M - r.S - r.T) + r.n < r.S + r.T ∨ 1 ≤ r.Y - (r.M - 1 + r.M) + (-r.d - r.n) := by
  normalize_fact b0 3 5

private theorem fact177 {r : Register} (b0 : Yes r 1 true 0 5) :
    -3 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(3 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 2

private theorem fact178 {r : Register} (b0 : No r 1 true 0 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1 + r.M + 1)) := by
  normalize_fact b0 0

private theorem fact179 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact180 {r : Register} (b0 : No r 1 true 0 6 2) :
    r.X - r.M + (r.d + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M - 1 + r.M + 1) + 2 * r.d := by
  normalize_fact b0 6

private theorem fact181 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.X - (r.M - r.S - r.T) + r.n < 1 + (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - (r.M - 1 + r.M) + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact182 {r : Register} (b0 : Yes r 1 true 0 5) :
    r.Y - r.M < 2 * (r.S + r.T) ∨ 1 ≤ r.X - r.M := by
  normalize_fact b0 1 5

private theorem fact183 {r : Register} (b0 : No r 1 true 0 6 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + r.n) := by
  normalize_fact b0 0

private theorem fact184 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.X - (r.M - r.S - r.T) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact185 {r : Register} (b0 : Frame r 1 true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact186 {r : Register} (b0 : Frame r 1 true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact187 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact188 {r : Register} (b0 : Frame r 1 true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact189 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact190 {r : Register} (b0 : Frame r 1 true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact191 {r : Register} (b0 : Yes r 1 true 1 0) :
    r.X - (1 - r.T - r.S + r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact192 {r : Register} (b0 : Yes r 1 true 1 5) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact193 {r : Register} (b0 : No r 1 true 1 4 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S - r.T) + r.n) := by
  normalize_fact b0 0

private theorem fact194 {r : Register} (b0 : Frame r 1 true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact195 {r : Register} (b0 : Frame r 1 true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact196 {r : Register} (b0 : Yes r 1 true 1 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact197 {r : Register} (b0 : Yes r 1 true 1 5) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact198 {r : Register} (b0 : Yes r 1 true 1 2) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact199 {r : Register} (b0 : Frame r 1 true 1) :
    1 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.Y - (r.M - 1 + r.M) + (r.d - r.n) < 1 ∨ r.X - (r.M - r.S - r.T) + r.d ≤ r.S + r.T ∨ r.S + r.M ≤ r.X - (r.M - r.S - r.T) + r.d - r.T := by
  normalize_fact gap b0 4 0 1 0 1

private theorem fact200 {r : Register} (b0 : No r 1 true 1 4 0) :
    r.Y - (r.M - 1 + r.M) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact201 {r : Register} (b0 : No r 1 true 1 4 0) :
    r.Y - (r.M - 1 + r.M) + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T) < r.X - (r.M - r.S - r.T) + r.d := by
  normalize_fact b0 7

private theorem fact202 {r : Register} (b0 : Yes r 1 true 1 3) :
    -2 < r.Y - (r.M + 1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact203 {r : Register} (b0 : Yes r 1 true 1 3) :
    r.Y ≤ 2 * r.S + 4 + (r.M + 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact204 {r : Register} (b0 : Yes r 1 true 1 3) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact205 {r : Register} (b0 : Yes r 1 true 1 3) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact206 {r : Register} (b0 : Yes r 1 true 1 5) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact207 {r : Register} (b0 : Yes r 1 true 1 5) :
    0 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact208 {r : Register} (b0 : No r 1 true 1 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1 + r.M)) := by
  normalize_fact b0 0

private theorem fact209 {r : Register} (b0 : No r 1 true 1 4 2) :
    r.X - (r.M - r.S - r.T) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact210 {r : Register} (b0 : Yes r 1 true 1 3) :
    -4 ≤ r.Y - (r.M + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact211 {r : Register} (b0 : Frame r 1 true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact212 {r : Register} (b0 : Frame r 1 true 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact213 {r : Register} (b0 : Frame r 1 true 1) :
    r.S + r.T < r.X - (r.M - r.S - r.T) + r.n ∨ r.X - (r.M - r.S - r.T) + r.n < r.S + r.T ∨ r.M + (r.Y - (r.M - 1 + r.M) + (-r.d - r.n)) ≤ 1 ∨ 1 ≤ r.Y - (r.M - 1 + r.M) + (-r.d - r.n) := by
  normalize_fact gap b0 4 3 0 (-1) 0

private theorem fact214 {r : Register} (b0 : No r 1 true 1 4 3) :
    r.S + r.T < r.X - (r.M - r.S - r.T) + r.n ∨ r.Y - (r.M - 1 + r.M) + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact215 {r : Register} (b0 : No r 1 true 1 4 3) :
    r.S + r.T - (r.X - (r.M - r.S - r.T) + r.n) < 1 ∨ 2 * (r.S + r.T) < 1 - (r.Y - (r.M - 1 + r.M) + (-r.d - r.n)) := by
  normalize_fact b0 6

private theorem fact216 {r : Register} (b0 : No r 1 true 1 6 0) :
    r.Y - (r.M - 1 + r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact217 {r : Register} (b0 : No r 1 true 1 6 0) :
    r.Y - (r.M - 1 + r.M + 1) + (r.d - r.n) < 1 ∨ r.S + r.T < r.X - r.M + r.d := by
  normalize_fact b0 6

private theorem fact218 {r : Register} (b0 : Yes r 1 true 1 4) :
    -4 ≤ r.Y - (r.M - 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact219 {r : Register} (b0 : Yes r 1 true 1 4) :
    -4 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 0 1

private theorem fact220 {r : Register} (b0 : Yes r 1 true 1 4) :
    -3 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 0 2

private theorem fact221 {r : Register} (b0 : Yes r 1 true 1 4) :
    -2 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 0 3

private theorem fact222 {r : Register} (b0 : Yes r 1 true 1 4) :
    -1 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact223 {r : Register} (b0 : Yes r 1 true 1 4) :
    0 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact224 {r : Register} (b0 : Yes r 1 true 1 4) :
    1 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ r.S + r.T := by
  normalize_fact b0 0 6

private theorem fact225 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.X - (r.M - r.S - r.T) + r.n < r.S + r.T ∨ 1 ≤ r.Y - (r.M - 1 + r.M) + (-r.d - r.n) := by
  normalize_fact b0 3 5

private theorem fact226 {r : Register} (b0 : No r 1 true 1 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1 + r.M + 1)) := by
  normalize_fact b0 0

private theorem fact227 {r : Register} (b0 : No r 1 true 1 6 2) :
    r.X - r.M + (r.d + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M - 1 + r.M + 1) + 2 * r.d := by
  normalize_fact b0 6

private theorem fact228 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + (r.M - 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact229 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.X - (r.M - r.S - r.T) + r.n < 1 + (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - (r.M - 1 + r.M) + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact230 {r : Register} (b0 : Yes r 1 true 1 5) :
    r.Y - r.M < 2 * (r.S + r.T) ∨ 1 ≤ r.X - r.M := by
  normalize_fact b0 1 5

private theorem fact231 {r : Register} (b0 : No r 1 true 1 6 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + r.n) := by
  normalize_fact b0 0

private theorem fact232 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.X - (r.M - r.S - r.T) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact233 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact234 {r : Register} (b0 : Frame r 1 true 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact235 {r : Register} (b0 : Frame r 1 true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact236 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact237 {r : Register} (b0 : Frame r 1 true 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact238 {r : Register} (b0 : Yes r 1 true 2 0) :
    r.X - (1 - r.T - r.S + r.M) + (r.d + -r.n) ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact239 {r : Register} (b0 : Yes r 1 true 2 5) :
    -4 ≤ r.X - r.M + r.n := by
  normalize_fact b0 2 0

private theorem fact240 {r : Register} (b0 : No r 1 true 2 4 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S - r.T) + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact241 {r : Register} (b0 : Frame r 1 true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact242 {r : Register} (b0 : Yes r 1 true 2 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) - 1 - 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact243 {r : Register} (b0 : Yes r 1 true 2 5) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact244 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.X - 1 + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact245 {r : Register} (b0 : Frame r 1 true 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact246 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact247 {r : Register} (b0 : Frame r 1 true 2) :
    1 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.Y - (r.M - 1 + r.M) + (r.d - r.n) < 1 ∨ r.X - (r.M - r.S - r.T) + r.d ≤ r.S + r.T ∨ r.S + r.M ≤ r.X - (r.M - r.S - r.T) + r.d - r.T := by
  normalize_fact gap b0 4 0 1 0 1

private theorem fact248 {r : Register} (b0 : Frame r 1 true 2) :
    r.S + r.T < 1 + (r.X - (r.M - r.S - r.T) + (r.d + -r.n)) ∨ r.X - (r.M - r.S - r.T) + (r.d + -r.n) - (r.S + r.T) < -1 ∨ r.Y - (r.M - 1 + r.M) + 2 * r.d - 1 + 2 * r.T ≤ 0 ∨ r.M ≤ r.Y - (r.M - 1 + r.M) + 2 * r.d - 1 + 2 * r.T := by
  normalize_fact gap b0 4 3 (-1) 0 0

private theorem fact249 {r : Register} (b0 : Frame r 1 true 2) :
    r.S + r.T < r.X - (r.M - r.S - r.T) + (r.d + -r.n) ∨ r.X - (r.M - r.S - r.T) + (r.d + -r.n) < r.S + r.T ∨ r.Y - (r.M - 1 + r.M) + 2 * r.d ≤ 1 ∨ r.M ≤ r.Y - (r.M - 1 + r.M) + 2 * r.d - 1 := by
  normalize_fact gap b0 4 3 0 0 0

private theorem fact250 {r : Register} (b0 : Frame r 1 true 2) :
    1 < r.X - r.M + r.n ∨ r.X - r.M + r.n < 1 ∨ r.Y - r.M + (-r.d - r.n) ≤ 2 * r.T ∨ r.M ≤ r.Y - r.M + (-r.d - r.n) - 2 * r.T := by
  normalize_fact gap b0 5 2 1 0 0

private theorem fact251 {r : Register} (b0 : No r 1 true 2 4 0) :
    r.Y - (r.M - 1 + r.M) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact252 {r : Register} (b0 : No r 1 true 2 4 0) :
    r.Y - (r.M - 1 + r.M) + (r.d - r.n) < 2 ∨ 2 * (r.S + r.T) < r.X - (r.M - r.S - r.T) + r.d := by
  normalize_fact b0 7

private theorem fact253 {r : Register} (b0 : Yes r 1 true 2 3) :
    -4 ≤ r.Y - (r.M + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact254 {r : Register} (b0 : Yes r 1 true 2 3) :
    -2 < r.Y - (r.M + 1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact255 {r : Register} (b0 : Yes r 1 true 2 3) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact256 {r : Register} (b0 : Yes r 1 true 2 3) :
    r.X - r.T + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact257 {r : Register} (b0 : Yes r 1 true 2 5) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact258 {r : Register} (b0 : Yes r 1 true 2 5) :
    0 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact259 {r : Register} (b0 : No r 1 true 2 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1 + r.M)) := by
  normalize_fact b0 0

private theorem fact260 {r : Register} (b0 : No r 1 true 2 4 2) :
    r.X - (r.M - r.S - r.T) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact261 {r : Register} (b0 : Yes r 1 true 2 3) :
    r.Y ≤ 2 * r.S + 4 + (r.M + 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact262 {r : Register} (b0 : No r 1 true 2 4 3) :
    r.S + r.T < r.X - (r.M - r.S - r.T) + (r.d + -r.n) ∨ r.Y - (r.M - 1 + r.M) + 2 * r.d < 1 := by
  normalize_fact b0 5

private theorem fact263 {r : Register} (b0 : No r 1 true 2 6 0) :
    r.Y - (r.M - 1 + r.M + 1) + (r.d - r.n) < 1 ∨ r.S + r.T < r.X - r.M + r.d := by
  normalize_fact b0 6

private theorem fact264 {r : Register} (b0 : Yes r 1 true 2 4) :
    -4 ≤ r.Y - (r.M - 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact265 {r : Register} (b0 : Yes r 1 true 2 4) :
    -4 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 0 1

private theorem fact266 {r : Register} (b0 : Yes r 1 true 2 4) :
    -3 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 0 2

private theorem fact267 {r : Register} (b0 : Yes r 1 true 2 4) :
    -2 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 0 3

private theorem fact268 {r : Register} (b0 : Yes r 1 true 2 4) :
    -1 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact269 {r : Register} (b0 : Yes r 1 true 2 4) :
    0 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact270 {r : Register} (b0 : Yes r 1 true 2 4) :
    1 < r.Y - (r.M - 1 + r.M) + (r.d - r.n) ∨ r.X - (r.M - r.S - r.T) + r.d ≤ r.S + r.T := by
  normalize_fact b0 0 6

private theorem fact271 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.X - (r.M - r.S - r.T) + (r.d + -r.n) < 1 + (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - (r.M - 1 + r.M) + 2 * r.d := by
  normalize_fact b0 3 4

private theorem fact272 {r : Register} (b0 : Yes r 1 true 2 5) :
    -4 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(4 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 1

private theorem fact273 {r : Register} (b0 : Yes r 1 true 2 5) :
    -3 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(3 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 2

private theorem fact274 {r : Register} (b0 : No r 1 true 2 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M - 1 + r.M + 1)) := by
  normalize_fact b0 0

private theorem fact275 {r : Register} (b0 : No r 1 true 2 6 2) :
    r.X - r.M + r.n < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M - 1 + r.M + 1) + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact276 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + (r.M - 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact277 {r : Register} (b0 : No r 1 true 2 6 3) :
    r.S + r.T ≤ 4 + (r.X - r.M + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact278 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.X - (r.M - r.S - r.T) + (r.d + -r.n) ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact279 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact280 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact281 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact282 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact283 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact284 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.M + -1 + (r.T + r.T) ≤ r.X + r.M := by
  normalize_fact b0 2 0

private theorem fact285 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.X + r.S ≤ r.S + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact286 {r : Register} (b0 : No r (-1) false 0 4 2) :
    r.X ≤ 4 + r.T := by
  normalize_fact b0 0

private theorem fact287 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact288 {r : Register} (b0 : Frame r (-1) false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact289 {r : Register} (b0 : No r (-1) false 0 4 0) :
    r.Y - (r.M + -1 + r.M) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact290 {r : Register} (b0 : Yes r (-1) false 0 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact291 {r : Register} (b0 : Frame r (-1) false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact292 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.Y - r.M + 2 * r.n ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact293 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact294 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact295 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact296 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact297 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact298 {r : Register} (b0 : No r (-1) false 0 4 0) :
    r.Y - (r.M + -1 + r.M) + (r.d - r.n) < 0 ∨ r.d < r.T - r.X := by
  normalize_fact b0 5

private theorem fact299 {r : Register} (b0 : Yes r (-1) false 0 3) :
    -4 ≤ r.Y - (-2 + r.M + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact300 {r : Register} (b0 : Yes r (-1) false 0 3) :
    0 < r.Y - (-2 + r.M + 1 + r.M) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact301 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.Y - (-2 + r.M + 1 + r.M) + 2 * r.n ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem fact302 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact303 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact304 {r : Register} (b0 : Yes r (-1) false 0 5) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact305 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.X + r.S < 2 + (r.S + r.T) + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(2 * (2 * (r.S + r.T))) := by
  normalize_fact b0 3 3

private theorem fact306 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.X + r.S < 1 + (r.S + r.T) + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact307 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.X + r.S < r.S + r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact308 {r : Register} (b0 : No r (-1) false 0 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1 + r.M) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact309 {r : Register} (b0 : Frame r (-1) false 0) :
    r.T < r.X ∨ r.X < r.T ∨ r.Y + 1 ≤ r.M ∨ r.M + -1 + r.M ≤ r.Y := by
  normalize_fact gap b0 4 2 0 (-1) 0

private theorem fact310 {r : Register} (b0 : No r (-1) false 0 4 2) :
    r.X < r.T ∨ r.Y < r.M + -1 + r.M := by
  normalize_fact b0 5

private theorem fact311 {r : Register} (b0 : No r (-1) false 0 4 2) :
    r.X - r.T < 1 ∨ 2 * (r.S + r.T) < r.M + -1 + r.M - r.Y := by
  normalize_fact b0 6

private theorem fact312 {r : Register} (b0 : No r (-1) false 0 4 3) :
    r.S + r.T ≤ 4 + (r.X - r.T + -r.n) := by
  normalize_fact b0 0

private theorem fact313 {r : Register} (b0 : No r (-1) false 0 6 0) :
    r.Y - (r.M + -1 + r.M + 1) + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S) + r.X < -r.S := by
  normalize_fact b0 4

private theorem fact314 {r : Register} (b0 : Yes r (-1) false 0 4) :
    -4 ≤ r.Y - (r.M + -1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact315 {r : Register} (b0 : Yes r (-1) false 0 4) :
    -4 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 4 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact316 {r : Register} (b0 : Yes r (-1) false 0 4) :
    -3 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 3 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact317 {r : Register} (b0 : Yes r (-1) false 0 4) :
    -2 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 2 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact318 {r : Register} (b0 : Yes r (-1) false 0 4) :
    -1 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ -r.d + (r.T - r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact319 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.T < 1 + r.X ∨ 2 * (r.S + r.T) + (r.M + -1 + r.M) ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact320 {r : Register} (b0 : No r (-1) false 0 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1 + r.M + 1) + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact321 {r : Register} (b0 : No r (-1) false 0 6 2) :
    r.X + r.S ≤ 4 := by
  normalize_fact b0 0

private theorem fact322 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact323 {r : Register} (b0 : Frame r (-1) false 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact324 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact325 {r : Register} (b0 : No r (-1) false 0 6 3) :
    r.S + r.T - (r.X + r.S + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M + -1 + r.M + 1) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact326 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.X ≤ r.S + r.T + 4 + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact327 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.Y - r.M + 2 * r.n < 4 + 2 * (r.S + r.T) ∨ r.X + r.S + (-r.d + -r.n) + 1 ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 1 1

private theorem fact328 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.Y - r.M + 2 * r.n < 3 + 2 * (r.S + r.T) ∨ r.X + r.S + (-r.d + -r.n) + 1 ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 1 2

private theorem fact329 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.Y - r.M + 2 * r.n < 2 + 2 * (r.S + r.T) ∨ r.X + r.S + (-r.d + -r.n) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 1 3

private theorem fact330 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.Y - r.M + 2 * r.n < 1 + 2 * (r.S + r.T) ∨ r.X + r.S + (-r.d + -r.n) + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact331 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.Y - r.M + 2 * r.n < 2 * (r.S + r.T) ∨ r.X + r.S + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact332 {r : Register} (b0 : Frame r (-1) false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact333 {r : Register} (b0 : Frame r (-1) false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact334 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact335 {r : Register} (b0 : Frame r (-1) false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact336 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact337 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact338 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.M + -1 + (r.T + r.T) ≤ r.X + r.M := by
  normalize_fact b0 2 0

private theorem fact339 {r : Register} (b0 : Yes r (-1) false 1 5) :
    r.X + r.S ≤ r.S + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact340 {r : Register} (b0 : No r (-1) false 1 4 2) :
    r.X ≤ 4 + r.T := by
  normalize_fact b0 0

private theorem fact341 {r : Register} (b0 : Frame r (-1) false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact342 {r : Register} (b0 : Yes r (-1) false 1 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact343 {r : Register} (b0 : Yes r (-1) false 1 5) :
    r.Y - r.M + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact344 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact345 {r : Register} (b0 : Frame r (-1) false 1) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact346 {r : Register} (b0 : Frame r (-1) false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact347 {r : Register} (b0 : Frame r (-1) false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact348 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact349 {r : Register} (b0 : Frame r (-1) false 1) :
    0 < r.Y - (r.M + -1 + r.M) + 2 * r.n ∨ r.Y - (r.M + -1 + r.M) + 2 * r.n < 0 ∨ r.X - r.T + (-r.d + -r.n) ≤ -r.M ∨ 0 ≤ r.X - r.T + (-r.d + -r.n) := by
  normalize_fact gap b0 4 0 0 (-1) 0

private theorem fact350 {r : Register} (b0 : No r (-1) false 1 4 0) :
    r.Y - (r.M + -1 + r.M) + 2 * r.n < 1 ∨ r.S + r.T < r.n + r.d + (r.T - r.X) := by
  normalize_fact b0 6

private theorem fact351 {r : Register} (b0 : Yes r (-1) false 1 3) :
    -4 ≤ r.Y - (-2 + r.M + 1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact352 {r : Register} (b0 : Yes r (-1) false 1 3) :
    -1 < r.Y - (-2 + r.M + 1 + r.M) + 2 * r.n ∨ r.X - r.T + (-r.d + -r.n) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact353 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.Y - (-2 + r.M + 1 + r.M) + (r.d - r.n) ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem fact354 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact355 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact356 {r : Register} (b0 : Yes r (-1) false 1 5) :
    -4 ≤ r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact357 {r : Register} (b0 : Yes r (-1) false 1 5) :
    r.X + r.S < 2 + (r.S + r.T) + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(2 * (2 * (r.S + r.T))) := by
  normalize_fact b0 3 3

private theorem fact358 {r : Register} (b0 : Yes r (-1) false 1 5) :
    r.X + r.S < 1 + (r.S + r.T) + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact359 {r : Register} (b0 : Yes r (-1) false 1 5) :
    r.X + r.S < r.S + r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact360 {r : Register} (b0 : No r (-1) false 1 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1 + r.M) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact361 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact362 {r : Register} (b0 : Frame r (-1) false 1) :
    r.T < r.X ∨ r.X < r.T ∨ r.Y + 1 ≤ r.M ∨ r.M + -1 + r.M ≤ r.Y := by
  normalize_fact gap b0 4 2 0 (-1) 0

private theorem fact363 {r : Register} (b0 : No r (-1) false 1 4 2) :
    r.X < r.T ∨ r.Y < r.M + -1 + r.M := by
  normalize_fact b0 5

private theorem fact364 {r : Register} (b0 : No r (-1) false 1 4 2) :
    r.X - r.T < 1 ∨ 2 * (r.S + r.T) < r.M + -1 + r.M - r.Y := by
  normalize_fact b0 6

private theorem fact365 {r : Register} (b0 : No r (-1) false 1 4 3) :
    r.S + r.T ≤ 4 + (r.X - r.T + -r.n) := by
  normalize_fact b0 0

private theorem fact366 {r : Register} (b0 : No r (-1) false 1 6 0) :
    r.Y - (r.M + -1 + r.M + 1) + 2 * r.n < 0 ∨ 0 < r.n + r.d + (-r.S + -r.X) := by
  normalize_fact b0 5

private theorem fact367 {r : Register} (b0 : Yes r (-1) false 1 4) :
    -4 ≤ r.Y - (r.M + -1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact368 {r : Register} (b0 : Yes r (-1) false 1 4) :
    0 < r.Y - (r.M + -1 + r.M) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact369 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.T < 1 + r.X ∨ 2 * (r.S + r.T) + (r.M + -1 + r.M) ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact370 {r : Register} (b0 : No r (-1) false 1 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1 + r.M + 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact371 {r : Register} (b0 : No r (-1) false 1 6 2) :
    r.X + r.S ≤ 4 := by
  normalize_fact b0 0

private theorem fact372 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact373 {r : Register} (b0 : No r (-1) false 1 6 3) :
    r.S + r.T - (r.X + r.S + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M + -1 + r.M + 1) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact374 {r : Register} (b0 : Yes r (-1) false 1 5) :
    1 < 2 * (r.S + r.T) - (r.Y - r.M + (r.d - r.n)) ∨ r.X + r.S + r.d + 1 ≤ r.S + r.T := by
  normalize_fact b0 1 6

private theorem fact375 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact376 {r : Register} (b0 : Frame r (-1) false 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact377 {r : Register} (b0 : Frame r (-1) false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact378 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact379 {r : Register} (b0 : Frame r (-1) false 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact380 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.M + -1 + (r.T + r.T) ≤ r.X + r.M := by
  normalize_fact b0 2 0

private theorem fact381 {r : Register} (b0 : Yes r (-1) false 2 5) :
    r.X + r.S ≤ r.S + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact382 {r : Register} (b0 : No r (-1) false 2 4 2) :
    r.X ≤ 4 + r.T := by
  normalize_fact b0 0

private theorem fact383 {r : Register} (b0 : Frame r (-1) false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact384 {r : Register} (b0 : Yes r (-1) false 2 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact385 {r : Register} (b0 : Yes r (-1) false 2 5) :
    r.Y - r.M + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact386 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact387 {r : Register} (b0 : Frame r (-1) false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact388 {r : Register} (b0 : Frame r (-1) false 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact389 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact390 {r : Register} (b0 : Frame r (-1) false 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact391 {r : Register} (b0 : Frame r (-1) false 2) :
    0 < r.Y - (r.M + -1 + r.M) + 2 * r.n ∨ r.Y - (r.M + -1 + r.M) + 2 * r.n < 0 ∨ r.X - r.T + (-r.d + -r.n) ≤ -r.M ∨ 0 ≤ r.X - r.T + (-r.d + -r.n) := by
  normalize_fact gap b0 4 0 0 (-1) 0

private theorem fact392 {r : Register} (b0 : No r (-1) false 2 4 0) :
    r.Y - (r.M + -1 + r.M) + 2 * r.n < 1 ∨ r.S + r.T < r.n + r.d + (r.T - r.X) := by
  normalize_fact b0 6

private theorem fact393 {r : Register} (b0 : Yes r (-1) false 2 3) :
    -4 ≤ r.Y - (-2 + r.M + 1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact394 {r : Register} (b0 : Yes r (-1) false 2 3) :
    -1 < r.Y - (-2 + r.M + 1 + r.M) + 2 * r.n ∨ r.X - r.T + (-r.d + -r.n) ≤ r.T - r.M := by
  normalize_fact b0 0 4

private theorem fact395 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.Y - (-2 + r.M + 1 + r.M) + (r.d - r.n) ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem fact396 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact397 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact398 {r : Register} (b0 : Yes r (-1) false 2 5) :
    r.X + r.S < r.S + r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact399 {r : Register} (b0 : No r (-1) false 2 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1 + r.M) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact400 {r : Register} (b0 : Frame r (-1) false 2) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact401 {r : Register} (b0 : Frame r (-1) false 2) :
    r.T < r.X ∨ r.X < r.T ∨ r.Y + 1 ≤ r.M ∨ r.M + -1 + r.M ≤ r.Y := by
  normalize_fact gap b0 4 2 0 (-1) 0

private theorem fact402 {r : Register} (b0 : No r (-1) false 2 4 2) :
    r.X < r.T ∨ r.Y < r.M + -1 + r.M := by
  normalize_fact b0 5

private theorem fact403 {r : Register} (b0 : No r (-1) false 2 4 2) :
    r.X - r.T < 1 ∨ 2 * (r.S + r.T) < r.M + -1 + r.M - r.Y := by
  normalize_fact b0 6

private theorem fact404 {r : Register} (b0 : No r (-1) false 2 4 3) :
    r.S + r.T ≤ 4 + (r.X - r.T + -r.n) := by
  normalize_fact b0 0

private theorem fact405 {r : Register} (b0 : No r (-1) false 2 6 0) :
    r.Y - (r.M + -1 + r.M + 1) + 2 * r.n < 0 ∨ 0 < r.n + r.d + (-r.S + -r.X) := by
  normalize_fact b0 5

private theorem fact406 {r : Register} (b0 : Yes r (-1) false 2 4) :
    0 < r.Y - (r.M + -1 + r.M) + 2 * r.n ∨ r.n + r.d + (r.T - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact407 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.T ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact408 {r : Register} (b0 : No r (-1) false 2 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1 + r.M + 1) + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact409 {r : Register} (b0 : No r (-1) false 2 6 2) :
    r.X + r.S ≤ 4 := by
  normalize_fact b0 0

private theorem fact410 {r : Register} (b0 : Yes r (-1) false 2 4) :
    -4 ≤ r.Y - (r.M + -1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact411 {r : Register} (b0 : No r (-1) false 2 6 3) :
    r.S + r.T - (r.X + r.S + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M + -1 + r.M + 1) + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact412 {r : Register} (b0 : Yes r (-1) false 2 5) :
    1 < 2 * (r.S + r.T) - (r.Y - r.M + (r.d - r.n)) ∨ r.X + r.S + r.d + 1 ≤ r.S + r.T := by
  normalize_fact b0 1 6

private theorem fact413 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact414 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact415 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact416 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact417 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact418 {r : Register} (b0 : Yes r (-1) true 0 0) :
    0 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact419 {r : Register} (b0 : Yes r (-1) true 0 5) :
    r.X + r.S + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact420 {r : Register} (b0 : No r (-1) true 0 4 2) :
    r.X - r.T + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact421 {r : Register} (b0 : Frame r (-1) true 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact422 {r : Register} (b0 : Frame r (-1) true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact423 {r : Register} (b0 : No r (-1) true 0 4 0) :
    r.Y - (r.M + -1 + r.M) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact424 {r : Register} (b0 : Yes r (-1) true 0 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact425 {r : Register} (b0 : Frame r (-1) true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact426 {r : Register} (b0 : Yes r (-1) true 0 5) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact427 {r : Register} (b0 : Yes r (-1) true 0 2) :
    0 ≤ r.X - (r.T + r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact428 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact429 {r : Register} (b0 : No r (-1) true 0 4 0) :
    r.Y - (r.M + -1 + r.M) + (r.d - r.n) < 0 ∨ r.d < r.T - r.X := by
  normalize_fact b0 5

private theorem fact430 {r : Register} (b0 : Yes r (-1) true 0 3) :
    0 < r.Y - (-2 + r.M + 1 + r.M) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact431 {r : Register} (b0 : Yes r (-1) true 0 3) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact432 {r : Register} (b0 : No r (-1) true 0 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1 + r.M)) := by
  normalize_fact b0 0

private theorem fact433 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact434 {r : Register} (b0 : No r (-1) true 0 4 2) :
    r.X - r.T + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M + -1 + r.M - r.Y := by
  normalize_fact b0 5

private theorem fact435 {r : Register} (b0 : Yes r (-1) true 0 3) :
    -4 ≤ r.Y - (-2 + r.M + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact436 {r : Register} (b0 : Frame r (-1) true 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact437 {r : Register} (b0 : No r (-1) true 0 4 3) :
    r.S + r.T ≤ 4 + (r.X - r.T + r.n) := by
  normalize_fact b0 0

private theorem fact438 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.Y ≤ 2 * r.S + 4 + (-2 + r.M + 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact439 {r : Register} (b0 : No r (-1) true 0 6 0) :
    r.Y - (r.M + -1 + r.M + 1) + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S) + r.X < -r.S := by
  normalize_fact b0 4

private theorem fact440 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -4 ≤ r.Y - (r.M + -1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact441 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -4 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 4 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact442 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -3 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 3 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact443 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -2 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 2 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact444 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -1 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ -r.d + (r.T - r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact445 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -1 < r.X - r.T + (r.d + -r.n) ∨ r.M + -1 + r.M - r.Y + 2 * (r.S + r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact446 {r : Register} (b0 : No r (-1) true 0 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1 + r.M + 1)) := by
  normalize_fact b0 0

private theorem fact447 {r : Register} (b0 : No r (-1) true 0 6 2) :
    r.X + r.S + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact448 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -4 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact449 {r : Register} (b0 : No r (-1) true 0 6 3) :
    r.S + r.T - (r.X + r.S + r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M + -1 + r.M + 1) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact450 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + (r.M + -1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact451 {r : Register} (b0 : Yes r (-1) true 0 5) :
    r.X + r.S + r.n < r.S + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact452 {r : Register} (b0 : Frame r (-1) true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact453 {r : Register} (b0 : Frame r (-1) true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact454 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact455 {r : Register} (b0 : Frame r (-1) true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact456 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact457 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact458 {r : Register} (b0 : Yes r (-1) true 1 0) :
    0 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact459 {r : Register} (b0 : Yes r (-1) true 1 5) :
    r.X + r.S + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact460 {r : Register} (b0 : No r (-1) true 1 4 2) :
    r.X - r.T + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact461 {r : Register} (b0 : Frame r (-1) true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact462 {r : Register} (b0 : Frame r (-1) true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact463 {r : Register} (b0 : Yes r (-1) true 1 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact464 {r : Register} (b0 : Yes r (-1) true 1 5) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact465 {r : Register} (b0 : Yes r (-1) true 1 2) :
    0 ≤ r.X - (r.T + r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact466 {r : Register} (b0 : Frame r (-1) true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact467 {r : Register} (b0 : No r (-1) true 1 4 0) :
    r.Y - (r.M + -1 + r.M) + (r.d - r.n) < 0 ∨ r.d < r.T - r.X := by
  normalize_fact b0 5

private theorem fact468 {r : Register} (b0 : Yes r (-1) true 1 3) :
    0 < r.Y - (-2 + r.M + 1 + r.M) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact469 {r : Register} (b0 : Yes r (-1) true 1 3) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact470 {r : Register} (b0 : Yes r (-1) true 1 3) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact471 {r : Register} (b0 : Yes r (-1) true 1 5) :
    r.X + r.S + r.n < r.S + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact472 {r : Register} (b0 : No r (-1) true 1 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1 + r.M)) := by
  normalize_fact b0 0

private theorem fact473 {r : Register} (b0 : Yes r (-1) true 1 3) :
    r.Y ≤ 2 * r.S + 4 + (-2 + r.M + 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact474 {r : Register} (b0 : No r (-1) true 1 4 2) :
    r.X - r.T + (r.d + -r.n) < 0 ∨ 2 * r.d < r.M + -1 + r.M - r.Y := by
  normalize_fact b0 5

private theorem fact475 {r : Register} (b0 : Yes r (-1) true 1 3) :
    -4 ≤ r.Y - (-2 + r.M + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact476 {r : Register} (b0 : No r (-1) true 1 4 3) :
    r.S + r.T ≤ 4 + (r.X - r.T + r.n) := by
  normalize_fact b0 0

private theorem fact477 {r : Register} (b0 : Frame r (-1) true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact478 {r : Register} (b0 : No r (-1) true 1 6 0) :
    r.Y - (r.M + -1 + r.M + 1) + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S) + r.X < -r.S := by
  normalize_fact b0 4

private theorem fact479 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -4 ≤ r.Y - (r.M + -1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact480 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -4 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 4 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact481 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -3 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 3 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact482 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -2 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 2 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact483 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -1 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ -r.d + (r.T - r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact484 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -1 < r.X - r.T + (r.d + -r.n) ∨ r.M + -1 + r.M - r.Y + 2 * (r.S + r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact485 {r : Register} (b0 : Yes r (-1) true 1 5) :
    r.X + r.S + r.n < 1 + (r.S + r.T) ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact486 {r : Register} (b0 : No r (-1) true 1 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1 + r.M + 1)) := by
  normalize_fact b0 0

private theorem fact487 {r : Register} (b0 : No r (-1) true 1 6 2) :
    r.X + r.S + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact488 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -4 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact489 {r : Register} (b0 : No r (-1) true 1 6 3) :
    r.S + r.T - (r.X + r.S + r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M + -1 + r.M + 1) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact490 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + (r.M + -1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact491 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact492 {r : Register} (b0 : Frame r (-1) true 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact493 {r : Register} (b0 : Frame r (-1) true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact494 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact495 {r : Register} (b0 : Frame r (-1) true 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact496 {r : Register} (b0 : Yes r (-1) true 2 0) :
    0 ≤ r.X - (r.M + -1 + (r.T + r.T) - r.M) + r.n := by
  normalize_fact b0 2 0

private theorem fact497 {r : Register} (b0 : Yes r (-1) true 2 5) :
    r.X + r.S + (r.d + -r.n) ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact498 {r : Register} (b0 : No r (-1) true 2 4 2) :
    r.X - r.T + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact499 {r : Register} (b0 : Frame r (-1) true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact500 {r : Register} (b0 : Yes r (-1) true 2 1) :
    -4 ≤ r.Y - (r.M + 2 * (r.S + r.T) + -2 + 1 - 2 * r.T + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact501 {r : Register} (b0 : Yes r (-1) true 2 5) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact502 {r : Register} (b0 : Yes r (-1) true 2 2) :
    0 ≤ r.X - (r.T + r.T + -1) + r.n := by
  normalize_fact b0 2 0

private theorem fact503 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact504 {r : Register} (b0 : No r (-1) true 2 4 0) :
    r.Y - (r.M + -1 + r.M) + (r.d - r.n) < 0 ∨ r.d < r.T - r.X := by
  normalize_fact b0 5

private theorem fact505 {r : Register} (b0 : Yes r (-1) true 2 3) :
    0 < r.Y - (-2 + r.M + 1 + r.M) + (r.d - r.n) ∨ r.X - r.T + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact506 {r : Register} (b0 : Yes r (-1) true 2 3) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact507 {r : Register} (b0 : No r (-1) true 2 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1 + r.M)) := by
  normalize_fact b0 0

private theorem fact508 {r : Register} (b0 : Yes r (-1) true 2 3) :
    r.X - r.T + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact509 {r : Register} (b0 : Frame r (-1) true 2) :
    0 < r.X - r.T + r.n ∨ r.X - r.T + r.n < 0 ∨ r.Y - (r.M + -1 + r.M) + (-r.d - r.n) ≤ -r.M ∨ 0 ≤ r.Y - (r.M + -1 + r.M) + (-r.d - r.n) := by
  normalize_fact gap b0 4 2 0 (-1) 0

private theorem fact510 {r : Register} (b0 : No r (-1) true 2 4 2) :
    r.X - r.T + r.n < 0 ∨ 0 < r.n + r.d + (r.M + -1 + r.M - r.Y) := by
  normalize_fact b0 5

private theorem fact511 {r : Register} (b0 : No r (-1) true 2 4 2) :
    r.X - r.T + r.n < 1 ∨ 2 * (r.S + r.T) < r.n + r.d + (r.M + -1 + r.M - r.Y) := by
  normalize_fact b0 6

private theorem fact512 {r : Register} (b0 : Yes r (-1) true 2 3) :
    -4 ≤ r.Y - (-2 + r.M + 1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact513 {r : Register} (b0 : Yes r (-1) true 2 3) :
    r.Y ≤ 2 * r.S + 4 + (-2 + r.M + 1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact514 {r : Register} (b0 : No r (-1) true 2 4 3) :
    r.S + r.T ≤ 4 + (r.X - r.T + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact515 {r : Register} (b0 : Frame r (-1) true 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact516 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact517 {r : Register} (b0 : No r (-1) true 2 6 0) :
    r.Y - (r.M + -1 + r.M + 1) + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact518 {r : Register} (b0 : No r (-1) true 2 6 0) :
    r.Y - (r.M + -1 + r.M + 1) + (r.d - r.n) < -1 ∨ r.d + (-r.T + -r.S) + r.X < -r.S := by
  normalize_fact b0 4

private theorem fact519 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -4 ≤ r.Y - (r.M + -1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact520 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -4 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 4 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact521 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -3 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 3 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact522 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -2 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ r.T - r.X + 2 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact523 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -1 < r.Y - (r.M + -1 + r.M) + (r.d - r.n) ∨ -r.d + (r.T - r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact524 {r : Register} (b0 : Yes r (-1) true 2 4) :
    0 < r.X - r.T + r.n ∨ r.n + r.d + (r.M + -1 + r.M - r.Y) ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact525 {r : Register} (b0 : No r (-1) true 2 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y - (r.M + -1 + r.M + 1)) := by
  normalize_fact b0 0

private theorem fact526 {r : Register} (b0 : No r (-1) true 2 6 2) :
    r.X + r.S + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact527 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -4 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact528 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact529 {r : Register} (b0 : Frame r (-1) true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact530 {r : Register} (b0 : No r (-1) true 2 6 3) :
    r.S + r.T - (r.X + r.S + (r.d + -r.n)) < 1 ∨ 2 * (r.S + r.T) < r.Y - (r.M + -1 + r.M + 1) + 2 * r.d + 1 := by
  normalize_fact b0 6

private theorem fact531 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + (r.M + -1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact532 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -2 < r.X - r.T + r.n ∨ r.n + r.d + (r.M + -1 + r.M - r.Y) ≤ -(2 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 3

private theorem fact533 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -1 < r.X - r.T + r.n ∨ r.n + r.d + (r.M + -1 + r.M - r.Y) ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact534 {r : Register} (b0 : Yes r (-1) true 2 5) :
    r.Y - r.M < 4 + 2 * (r.S + r.T) ∨ r.X + r.S + 1 ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 1 1

private theorem fact535 {r : Register} (b0 : Yes r (-1) true 2 5) :
    r.Y - r.M < 2 * (r.S + r.T) ∨ r.X + r.S + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact536 {r : Register} (b0 : Yes r (-1) true 2 5) :
    r.X + r.S + (r.d + -r.n) < 3 + (r.S + r.T) ∨ r.Y - r.M + 2 * r.d + 1 ≤ -(3 * (2 * (r.S + r.T))) := by
  normalize_fact b0 3 2

private theorem fact537 {r : Register} (b0 : Yes r (-1) true 2 5) :
    r.X + r.S + (r.d + -r.n) < r.S + r.T ∨ r.Y - r.M + 2 * r.d + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem cell_p00_0_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 q; have f6 := fact6 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 q; have f6 := fact6 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 q; have f6 := fact6 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 4 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact7 n; have f6 := fact5 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (n : No r 1 false 0 4 0) : False := by
  have f0 := fact8 h; have f1 := fact9 h; have f2 := fact10 n; have f3 := fact11 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact11 q; have f6 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact11 q; have f6 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact12 h
  have f4 := fact4 h; have f5 := fact11 q; have f6 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact14 q; have f6 := fact6 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact14 q; have f6 := fact6 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact14 q; have f6 := fact6 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (n : No r 1 false 0 4 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact7 n; have f6 := fact14 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 0) : False := by
  have f0 := fact15 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact16 h; have f5 := fact3 h; have f6 := fact12 h; have f7 := fact4 h
  have f8 := fact17 h; have f9 := fact18 h; have f10 := fact19 h; have f11 := fact20 h
  have f12 := fact21 h; have f13 := fact22 n; have f14 := fact23 q; have f15 := fact24 q
  have f16 := fact25 q; have f17 := fact26 q; have f18 := fact27 p; have f19 := fact13 p
  have f20 := fact28 p; have f21 := fact29 p; have f22 := fact30 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact31 n; have f6 := fact25 q; have f7 := fact26 q; have f8 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact32 n; have f6 := fact23 q; have f7 := fact33 q; have f8 := fact6 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 3) : False := by
  have f0 := fact15 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact34 h
  have f4 := fact2 h; have f5 := fact16 h; have f6 := fact35 h; have f7 := fact3 h
  have f8 := fact12 h; have f9 := fact4 h; have f10 := fact17 h; have f11 := fact36 n
  have f12 := fact24 q; have f13 := fact25 q; have f14 := fact26 q; have f15 := fact27 p
  have f16 := fact37 p; have f17 := fact28 p; have f18 := fact29 p; have f19 := fact30 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_4_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 4) (p : Yes r 1 false 0 5) (n : No r 1 false 0 6 0) : False := by
  have f0 := fact15 h; have f1 := fact38 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact34 h; have f5 := fact2 h; have f6 := fact16 h; have f7 := fact35 h
  have f8 := fact3 h; have f9 := fact12 h; have f10 := fact4 h; have f11 := fact17 h
  have f12 := fact39 n; have f13 := fact40 n; have f14 := fact41 q; have f15 := fact42 q
  have f16 := fact43 q; have f17 := fact44 q; have f18 := fact45 q; have f19 := fact46 q
  have f20 := fact27 p; have f21 := fact13 p; have f22 := fact6 p; have f23 := fact30 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_4_1 {r : Register} (h : Frame r 1 false 0) (p : Yes r 1 false 0 5) (n : No r 1 false 0 6 1) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact47 n; have f7 := fact13 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_4_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 4) (p : Yes r 1 false 0 5) (n : No r 1 false 0 6 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact48 n; have f7 := fact41 q
  have f8 := fact43 q; have f9 := fact30 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_4_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 4) (p : Yes r 1 false 0 5) (n : No r 1 false 0 6 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h
  have f4 := fact12 h; have f5 := fact4 h; have f6 := fact49 n; have f7 := fact41 q
  have f8 := fact50 q; have f9 := fact13 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_p00 {r : Register} (h : Frame r 1 false 0) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) false i.val).contains r false 0) (h5 : (shape r false 1 (decide (orientation false 1 ≠ 1)) false 5).contains r false 0) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) false 4).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p00_0_0 h q p
    · exact cell_p00_0_1 h q p
    · exact cell_p00_0_2 h q p
    · exact cell_p00_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p00_1_0 h q n
    · exact cell_p00_1_1 h q p
    · exact cell_p00_1_2 h q p
    · exact cell_p00_1_3 h q p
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
    · exact cell_p00_3_2 h q p n
    · exact cell_p00_3_3 h q p n

private theorem std_p00 {r : Register} (h : Frame r 1 false 0)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) false 4).contains r false 0) (h5 : (shape r false 1 (decide (orientation false 1 ≠ 1)) false 5).contains r false 0) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) false 6).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_p00_4_0 h q p n
  · exact cell_p00_4_1 h p n
  · exact cell_p00_4_2 h q p n
  · exact cell_p00_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact51 h; have f1 := fact52 h; have f2 := fact53 h; have f3 := fact54 h
  have f4 := fact55 h; have f5 := fact56 h; have f6 := fact57 q; have f7 := fact58 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact51 h; have f1 := fact52 h; have f2 := fact53 h; have f3 := fact54 h
  have f4 := fact55 h; have f5 := fact56 h; have f6 := fact57 q; have f7 := fact58 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact51 h; have f1 := fact52 h; have f2 := fact53 h; have f3 := fact54 h
  have f4 := fact55 h; have f5 := fact56 h; have f6 := fact57 q; have f7 := fact58 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 4 3) : False := by
  have f0 := fact51 h; have f1 := fact52 h; have f2 := fact53 h; have f3 := fact54 h
  have f4 := fact55 h; have f5 := fact56 h; have f6 := fact59 n; have f7 := fact57 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact51 h; have f1 := fact52 h; have f2 := fact53 h; have f3 := fact55 h
  have f4 := fact56 h; have f5 := fact60 h; have f6 := fact61 q; have f7 := fact62 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact51 h; have f1 := fact52 h; have f2 := fact53 h; have f3 := fact55 h
  have f4 := fact56 h; have f5 := fact60 h; have f6 := fact61 q; have f7 := fact62 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact51 h; have f1 := fact52 h; have f2 := fact53 h; have f3 := fact55 h
  have f4 := fact56 h; have f5 := fact60 h; have f6 := fact61 q; have f7 := fact62 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact51 h; have f1 := fact52 h; have f2 := fact53 h; have f3 := fact55 h
  have f4 := fact56 h; have f5 := fact60 h; have f6 := fact61 q; have f7 := fact62 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact51 h; have f1 := fact52 h; have f2 := fact53 h; have f3 := fact54 h
  have f4 := fact55 h; have f5 := fact56 h; have f6 := fact63 q; have f7 := fact58 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact51 h; have f1 := fact52 h; have f2 := fact53 h; have f3 := fact54 h
  have f4 := fact55 h; have f5 := fact56 h; have f6 := fact63 q; have f7 := fact58 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact51 h; have f1 := fact52 h; have f2 := fact53 h; have f3 := fact54 h
  have f4 := fact55 h; have f5 := fact56 h; have f6 := fact63 q; have f7 := fact58 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (n : No r 1 false 1 4 3) : False := by
  have f0 := fact51 h; have f1 := fact52 h; have f2 := fact53 h; have f3 := fact54 h
  have f4 := fact55 h; have f5 := fact56 h; have f6 := fact59 n; have f7 := fact63 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 0) : False := by
  have f0 := fact51 h; have f1 := fact64 h; have f2 := fact65 h; have f3 := fact52 h
  have f4 := fact53 h; have f5 := fact54 h; have f6 := fact66 h; have f7 := fact55 h
  have f8 := fact56 h; have f9 := fact67 n; have f10 := fact68 q; have f11 := fact69 q
  have f12 := fact70 q; have f13 := fact71 q; have f14 := fact72 q; have f15 := fact62 p
  have f16 := fact73 p; have f17 := fact74 p; have f18 := fact75 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (n : No r 1 false 1 4 1) : False := by
  have f0 := fact51 h; have f1 := fact52 h; have f2 := fact53 h; have f3 := fact54 h
  have f4 := fact55 h; have f5 := fact56 h; have f6 := fact76 n; have f7 := fact70 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 2) : False := by
  have f0 := fact51 h; have f1 := fact52 h; have f2 := fact53 h; have f3 := fact54 h
  have f4 := fact55 h; have f5 := fact56 h; have f6 := fact60 h; have f7 := fact77 n
  have f8 := fact68 q; have f9 := fact62 p; have f10 := fact58 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 3) : False := by
  have f0 := fact64 h; have f1 := fact65 h; have f2 := fact52 h; have f3 := fact53 h
  have f4 := fact54 h; have f5 := fact55 h; have f6 := fact56 h; have f7 := fact78 n
  have f8 := fact68 q; have f9 := fact69 q; have f10 := fact71 q; have f11 := fact72 q
  have f12 := fact75 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_4_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 4) (p : Yes r 1 false 1 5) (n : No r 1 false 1 6 0) : False := by
  have f0 := fact51 h; have f1 := fact65 h; have f2 := fact52 h; have f3 := fact53 h
  have f4 := fact54 h; have f5 := fact66 h; have f6 := fact55 h; have f7 := fact56 h
  have f8 := fact60 h; have f9 := fact79 n; have f10 := fact80 q; have f11 := fact81 q
  have f12 := fact82 q; have f13 := fact83 q; have f14 := fact84 q; have f15 := fact85 q
  have f16 := fact86 q; have f17 := fact62 p; have f18 := fact58 p; have f19 := fact75 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_4_1 {r : Register} (h : Frame r 1 false 1) (p : Yes r 1 false 1 5) (n : No r 1 false 1 6 1) : False := by
  have f0 := fact52 h; have f1 := fact53 h; have f2 := fact54 h; have f3 := fact66 h
  have f4 := fact55 h; have f5 := fact56 h; have f6 := fact60 h; have f7 := fact87 n
  have f8 := fact62 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_4_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 4) (p : Yes r 1 false 1 5) (n : No r 1 false 1 6 2) : False := by
  have f0 := fact51 h; have f1 := fact65 h; have f2 := fact52 h; have f3 := fact53 h
  have f4 := fact54 h; have f5 := fact66 h; have f6 := fact55 h; have f7 := fact56 h
  have f8 := fact60 h; have f9 := fact88 n; have f10 := fact80 q; have f11 := fact89 q
  have f12 := fact75 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_4_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 4) (p : Yes r 1 false 1 5) (n : No r 1 false 1 6 3) : False := by
  have f0 := fact51 h; have f1 := fact52 h; have f2 := fact53 h; have f3 := fact54 h
  have f4 := fact66 h; have f5 := fact55 h; have f6 := fact56 h; have f7 := fact60 h
  have f8 := fact90 n; have f9 := fact80 q; have f10 := fact91 q; have f11 := fact62 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

private theorem case_p01 {r : Register} (h : Frame r 1 false 1) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) false i.val).contains r false 1) (h5 : (shape r false 1 (decide (orientation false 1 ≠ 1)) false 5).contains r false 1) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) false 4).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p01_0_0 h q p
    · exact cell_p01_0_1 h q p
    · exact cell_p01_0_2 h q p
    · exact cell_p01_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p01_1_0 h q p
    · exact cell_p01_1_1 h q p
    · exact cell_p01_1_2 h q p
    · exact cell_p01_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p01_2_0 h q p
    · exact cell_p01_2_1 h q p
    · exact cell_p01_2_2 h q p
    · exact cell_p01_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p01_3_0 h q p n
    · exact cell_p01_3_1 h q n
    · exact cell_p01_3_2 h q p n
    · exact cell_p01_3_3 h q p n

private theorem std_p01 {r : Register} (h : Frame r 1 false 1)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) false 4).contains r false 1) (h5 : (shape r false 1 (decide (orientation false 1 ≠ 1)) false 5).contains r false 1) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) false 6).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_p01_4_0 h q p n
  · exact cell_p01_4_1 h p n
  · exact cell_p01_4_2 h q p n
  · exact cell_p01_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact92 h; have f1 := fact93 h; have f2 := fact94 h; have f3 := fact95 h
  have f4 := fact96 h; have f5 := fact97 q; have f6 := fact98 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact92 h; have f1 := fact93 h; have f2 := fact94 h; have f3 := fact95 h
  have f4 := fact96 h; have f5 := fact97 q; have f6 := fact98 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact92 h; have f1 := fact93 h; have f2 := fact94 h; have f3 := fact95 h
  have f4 := fact96 h; have f5 := fact97 q; have f6 := fact98 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (n : No r 1 false 2 4 3) : False := by
  have f0 := fact92 h; have f1 := fact93 h; have f2 := fact94 h; have f3 := fact95 h
  have f4 := fact96 h; have f5 := fact99 n; have f6 := fact97 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact92 h; have f1 := fact93 h; have f2 := fact95 h; have f3 := fact96 h
  have f4 := fact100 h; have f5 := fact101 q; have f6 := fact102 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact92 h; have f1 := fact93 h; have f2 := fact95 h; have f3 := fact96 h
  have f4 := fact100 h; have f5 := fact101 q; have f6 := fact102 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact92 h; have f1 := fact93 h; have f2 := fact95 h; have f3 := fact96 h
  have f4 := fact100 h; have f5 := fact101 q; have f6 := fact102 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact92 h; have f1 := fact93 h; have f2 := fact95 h; have f3 := fact96 h
  have f4 := fact100 h; have f5 := fact101 q; have f6 := fact102 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact92 h; have f1 := fact93 h; have f2 := fact94 h; have f3 := fact95 h
  have f4 := fact96 h; have f5 := fact103 q; have f6 := fact98 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact92 h; have f1 := fact93 h; have f2 := fact94 h; have f3 := fact95 h
  have f4 := fact96 h; have f5 := fact103 q; have f6 := fact98 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact92 h; have f1 := fact93 h; have f2 := fact94 h; have f3 := fact95 h
  have f4 := fact96 h; have f5 := fact103 q; have f6 := fact98 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (n : No r 1 false 2 4 3) : False := by
  have f0 := fact92 h; have f1 := fact93 h; have f2 := fact94 h; have f3 := fact95 h
  have f4 := fact96 h; have f5 := fact99 n; have f6 := fact103 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (n : No r 1 false 2 4 0) : False := by
  have f0 := fact104 h; have f1 := fact105 h; have f2 := fact106 h; have f3 := fact95 h
  have f4 := fact107 h; have f5 := fact108 n; have f6 := fact109 q; have f7 := fact110 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 1) : False := by
  have f0 := fact92 h; have f1 := fact93 h; have f2 := fact94 h; have f3 := fact95 h
  have f4 := fact96 h; have f5 := fact111 n; have f6 := fact112 q; have f7 := fact110 q
  have f8 := fact102 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 2) : False := by
  have f0 := fact92 h; have f1 := fact93 h; have f2 := fact94 h; have f3 := fact95 h
  have f4 := fact96 h; have f5 := fact113 n; have f6 := fact114 q; have f7 := fact115 q
  have f8 := fact98 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (n : No r 1 false 2 4 3) : False := by
  have f0 := fact104 h; have f1 := fact106 h; have f2 := fact116 n; have f3 := fact109 q
  have f4 := fact110 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_4_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 4) (p : Yes r 1 false 2 5) (n : No r 1 false 2 6 0) : False := by
  have f0 := fact92 h; have f1 := fact93 h; have f2 := fact94 h; have f3 := fact95 h
  have f4 := fact96 h; have f5 := fact100 h; have f6 := fact117 n; have f7 := fact118 q
  have f8 := fact119 q; have f9 := fact120 q; have f10 := fact121 q; have f11 := fact122 q
  have f12 := fact123 q; have f13 := fact124 q; have f14 := fact125 q; have f15 := fact126 p
  have f16 := fact102 p; have f17 := fact98 p; have f18 := fact127 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_4_1 {r : Register} (h : Frame r 1 false 2) (p : Yes r 1 false 2 5) (n : No r 1 false 2 6 1) : False := by
  have f0 := fact92 h; have f1 := fact93 h; have f2 := fact94 h; have f3 := fact95 h
  have f4 := fact96 h; have f5 := fact100 h; have f6 := fact128 n; have f7 := fact102 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_4_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 4) (p : Yes r 1 false 2 5) (n : No r 1 false 2 6 2) : False := by
  have f0 := fact92 h; have f1 := fact93 h; have f2 := fact94 h; have f3 := fact95 h
  have f4 := fact96 h; have f5 := fact100 h; have f6 := fact129 n; have f7 := fact118 q
  have f8 := fact124 q; have f9 := fact130 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_4_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 4) (p : Yes r 1 false 2 5) (n : No r 1 false 2 6 3) : False := by
  have f0 := fact92 h; have f1 := fact93 h; have f2 := fact94 h; have f3 := fact95 h
  have f4 := fact96 h; have f5 := fact100 h; have f6 := fact131 n; have f7 := fact118 q
  have f8 := fact132 q; have f9 := fact102 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_p02 {r : Register} (h : Frame r 1 false 2) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) false i.val).contains r false 2) (h5 : (shape r false 1 (decide (orientation false 1 ≠ 1)) false 5).contains r false 2) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) false 4).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p02_0_0 h q p
    · exact cell_p02_0_1 h q p
    · exact cell_p02_0_2 h q p
    · exact cell_p02_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p02_1_0 h q p
    · exact cell_p02_1_1 h q p
    · exact cell_p02_1_2 h q p
    · exact cell_p02_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p02_2_0 h q p
    · exact cell_p02_2_1 h q p
    · exact cell_p02_2_2 h q p
    · exact cell_p02_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p02_3_0 h q n
    · exact cell_p02_3_1 h q p n
    · exact cell_p02_3_2 h q p n
    · exact cell_p02_3_3 h q n

private theorem std_p02 {r : Register} (h : Frame r 1 false 2)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) false 4).contains r false 2) (h5 : (shape r false 1 (decide (orientation false 1 ≠ 1)) false 5).contains r false 2) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) false 6).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_p02_4_0 h q p n
  · exact cell_p02_4_1 h p n
  · exact cell_p02_4_2 h q p n
  · exact cell_p02_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact133 h; have f1 := fact134 h; have f2 := fact135 h; have f3 := fact136 h
  have f4 := fact137 h; have f5 := fact138 q; have f6 := fact139 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact133 h; have f1 := fact134 h; have f2 := fact135 h; have f3 := fact136 h
  have f4 := fact137 h; have f5 := fact138 q; have f6 := fact139 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact133 h; have f1 := fact134 h; have f2 := fact135 h; have f3 := fact136 h
  have f4 := fact137 h; have f5 := fact138 q; have f6 := fact139 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 4 3) : False := by
  have f0 := fact133 h; have f1 := fact134 h; have f2 := fact135 h; have f3 := fact136 h
  have f4 := fact137 h; have f5 := fact140 n; have f6 := fact138 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (n : No r 1 true 0 4 0) : False := by
  have f0 := fact141 h; have f1 := fact142 h; have f2 := fact143 n; have f3 := fact144 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact133 h; have f1 := fact135 h; have f2 := fact136 h; have f3 := fact145 h
  have f4 := fact137 h; have f5 := fact144 q; have f6 := fact146 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact133 h; have f1 := fact135 h; have f2 := fact136 h; have f3 := fact145 h
  have f4 := fact137 h; have f5 := fact144 q; have f6 := fact146 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact133 h; have f1 := fact135 h; have f2 := fact136 h; have f3 := fact145 h
  have f4 := fact137 h; have f5 := fact144 q; have f6 := fact146 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact133 h; have f1 := fact134 h; have f2 := fact135 h; have f3 := fact136 h
  have f4 := fact137 h; have f5 := fact147 q; have f6 := fact139 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact133 h; have f1 := fact134 h; have f2 := fact135 h; have f3 := fact136 h
  have f4 := fact137 h; have f5 := fact147 q; have f6 := fact139 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact133 h; have f1 := fact134 h; have f2 := fact135 h; have f3 := fact136 h
  have f4 := fact137 h; have f5 := fact147 q; have f6 := fact139 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (n : No r 1 true 0 4 3) : False := by
  have f0 := fact133 h; have f1 := fact134 h; have f2 := fact135 h; have f3 := fact136 h
  have f4 := fact137 h; have f5 := fact140 n; have f6 := fact147 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 0) : False := by
  have f0 := fact134 h; have f1 := fact135 h; have f2 := fact148 h; have f3 := fact145 h
  have f4 := fact137 h; have f5 := fact142 h; have f6 := fact149 h; have f7 := fact143 n
  have f8 := fact150 n; have f9 := fact151 q; have f10 := fact152 q; have f11 := fact153 q
  have f12 := fact154 q; have f13 := fact155 q; have f14 := fact156 p; have f15 := fact139 p
  have f16 := fact157 p; have f17 := fact158 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 1) : False := by
  have f0 := fact133 h; have f1 := fact134 h; have f2 := fact135 h; have f3 := fact136 h
  have f4 := fact137 h; have f5 := fact159 n; have f6 := fact154 q; have f7 := fact155 q
  have f8 := fact146 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 2) : False := by
  have f0 := fact133 h; have f1 := fact134 h; have f2 := fact135 h; have f3 := fact160 h
  have f4 := fact136 h; have f5 := fact137 h; have f6 := fact161 n; have f7 := fact151 q
  have f8 := fact153 q; have f9 := fact139 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 4 3) : False := by
  have f0 := fact133 h; have f1 := fact134 h; have f2 := fact135 h; have f3 := fact148 h
  have f4 := fact136 h; have f5 := fact145 h; have f6 := fact137 h; have f7 := fact141 h
  have f8 := fact162 h; have f9 := fact163 n; have f10 := fact164 n; have f11 := fact151 q
  have f12 := fact155 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_4_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 4) (p : Yes r 1 true 0 5) (n : No r 1 true 0 6 0) : False := by
  have f0 := fact133 h; have f1 := fact134 h; have f2 := fact165 h; have f3 := fact135 h
  have f4 := fact148 h; have f5 := fact166 h; have f6 := fact136 h; have f7 := fact145 h
  have f8 := fact137 h; have f9 := fact141 h; have f10 := fact167 n; have f11 := fact168 n
  have f12 := fact169 q; have f13 := fact170 q; have f14 := fact171 q; have f15 := fact172 q
  have f16 := fact173 q; have f17 := fact174 q; have f18 := fact175 q; have f19 := fact176 q
  have f20 := fact146 p; have f21 := fact139 p; have f22 := fact177 p; have f23 := fact157 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_4_1 {r : Register} (h : Frame r 1 true 0) (p : Yes r 1 true 0 5) (n : No r 1 true 0 6 1) : False := by
  have f0 := fact133 h; have f1 := fact134 h; have f2 := fact135 h; have f3 := fact136 h
  have f4 := fact145 h; have f5 := fact137 h; have f6 := fact178 n; have f7 := fact146 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_4_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 4) (p : Yes r 1 true 0 5) (n : No r 1 true 0 6 2) : False := by
  have f0 := fact179 h; have f1 := fact133 h; have f2 := fact134 h; have f3 := fact135 h
  have f4 := fact148 h; have f5 := fact136 h; have f6 := fact145 h; have f7 := fact137 h
  have f8 := fact141 h; have f9 := fact142 h; have f10 := fact180 n; have f11 := fact169 q
  have f12 := fact181 q; have f13 := fact146 p; have f14 := fact182 p; have f15 := fact177 p
  have f16 := fact157 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_4_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 4) (p : Yes r 1 true 0 5) (n : No r 1 true 0 6 3) : False := by
  have f0 := fact133 h; have f1 := fact134 h; have f2 := fact135 h; have f3 := fact136 h
  have f4 := fact145 h; have f5 := fact137 h; have f6 := fact183 n; have f7 := fact169 q
  have f8 := fact184 q; have f9 := fact146 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_p10 {r : Register} (h : Frame r 1 true 0) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) false i.val).contains r true 0) (h5 : (shape r false 1 (decide (orientation false 1 ≠ 1)) false 5).contains r true 0) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) false 4).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p10_0_0 h q p
    · exact cell_p10_0_1 h q p
    · exact cell_p10_0_2 h q p
    · exact cell_p10_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p10_1_0 h q n
    · exact cell_p10_1_1 h q p
    · exact cell_p10_1_2 h q p
    · exact cell_p10_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p10_2_0 h q p
    · exact cell_p10_2_1 h q p
    · exact cell_p10_2_2 h q p
    · exact cell_p10_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p10_3_0 h q p n
    · exact cell_p10_3_1 h q p n
    · exact cell_p10_3_2 h q p n
    · exact cell_p10_3_3 h q n

private theorem std_p10 {r : Register} (h : Frame r 1 true 0)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) false 4).contains r true 0) (h5 : (shape r false 1 (decide (orientation false 1 ≠ 1)) false 5).contains r true 0) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) false 6).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_p10_4_0 h q p n
  · exact cell_p10_4_1 h p n
  · exact cell_p10_4_2 h q p n
  · exact cell_p10_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact185 h; have f1 := fact186 h; have f2 := fact187 h; have f3 := fact188 h
  have f4 := fact189 h; have f5 := fact190 h; have f6 := fact191 q; have f7 := fact192 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact185 h; have f1 := fact186 h; have f2 := fact187 h; have f3 := fact188 h
  have f4 := fact189 h; have f5 := fact190 h; have f6 := fact191 q; have f7 := fact192 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact185 h; have f1 := fact186 h; have f2 := fact187 h; have f3 := fact188 h
  have f4 := fact189 h; have f5 := fact190 h; have f6 := fact191 q; have f7 := fact192 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 4 3) : False := by
  have f0 := fact185 h; have f1 := fact186 h; have f2 := fact187 h; have f3 := fact188 h
  have f4 := fact189 h; have f5 := fact190 h; have f6 := fact193 n; have f7 := fact191 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact185 h; have f1 := fact186 h; have f2 := fact187 h; have f3 := fact194 h
  have f4 := fact189 h; have f5 := fact190 h; have f6 := fact195 h; have f7 := fact196 q
  have f8 := fact197 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact185 h; have f1 := fact186 h; have f2 := fact187 h; have f3 := fact194 h
  have f4 := fact189 h; have f5 := fact190 h; have f6 := fact195 h; have f7 := fact196 q
  have f8 := fact197 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact185 h; have f1 := fact186 h; have f2 := fact187 h; have f3 := fact194 h
  have f4 := fact189 h; have f5 := fact190 h; have f6 := fact195 h; have f7 := fact196 q
  have f8 := fact197 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact185 h; have f1 := fact186 h; have f2 := fact187 h; have f3 := fact194 h
  have f4 := fact189 h; have f5 := fact190 h; have f6 := fact195 h; have f7 := fact196 q
  have f8 := fact197 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact185 h; have f1 := fact186 h; have f2 := fact187 h; have f3 := fact188 h
  have f4 := fact189 h; have f5 := fact190 h; have f6 := fact198 q; have f7 := fact192 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact185 h; have f1 := fact186 h; have f2 := fact187 h; have f3 := fact188 h
  have f4 := fact189 h; have f5 := fact190 h; have f6 := fact198 q; have f7 := fact192 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact185 h; have f1 := fact186 h; have f2 := fact187 h; have f3 := fact188 h
  have f4 := fact189 h; have f5 := fact190 h; have f6 := fact198 q; have f7 := fact192 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (n : No r 1 true 1 4 3) : False := by
  have f0 := fact185 h; have f1 := fact186 h; have f2 := fact187 h; have f3 := fact188 h
  have f4 := fact189 h; have f5 := fact190 h; have f6 := fact193 n; have f7 := fact198 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 0) : False := by
  have f0 := fact185 h; have f1 := fact186 h; have f2 := fact187 h; have f3 := fact188 h
  have f4 := fact194 h; have f5 := fact189 h; have f6 := fact190 h; have f7 := fact195 h
  have f8 := fact199 h; have f9 := fact200 n; have f10 := fact201 n; have f11 := fact202 q
  have f12 := fact203 q; have f13 := fact204 q; have f14 := fact205 q; have f15 := fact206 p
  have f16 := fact207 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (n : No r 1 true 1 4 1) : False := by
  have f0 := fact185 h; have f1 := fact186 h; have f2 := fact187 h; have f3 := fact188 h
  have f4 := fact189 h; have f5 := fact190 h; have f6 := fact208 n; have f7 := fact203 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 2) : False := by
  have f0 := fact185 h; have f1 := fact186 h; have f2 := fact187 h; have f3 := fact188 h
  have f4 := fact194 h; have f5 := fact189 h; have f6 := fact190 h; have f7 := fact195 h
  have f8 := fact209 n; have f9 := fact210 q; have f10 := fact197 p; have f11 := fact192 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (n : No r 1 true 1 4 3) : False := by
  have f0 := fact211 h; have f1 := fact186 h; have f2 := fact187 h; have f3 := fact188 h
  have f4 := fact189 h; have f5 := fact190 h; have f6 := fact195 h; have f7 := fact212 h
  have f8 := fact213 h; have f9 := fact214 n; have f10 := fact215 n; have f11 := fact210 q
  have f12 := fact205 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_4_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 4) (p : Yes r 1 true 1 5) (n : No r 1 true 1 6 0) : False := by
  have f0 := fact185 h; have f1 := fact211 h; have f2 := fact186 h; have f3 := fact187 h
  have f4 := fact188 h; have f5 := fact194 h; have f6 := fact189 h; have f7 := fact190 h
  have f8 := fact195 h; have f9 := fact216 n; have f10 := fact217 n; have f11 := fact218 q
  have f12 := fact219 q; have f13 := fact220 q; have f14 := fact221 q; have f15 := fact222 q
  have f16 := fact223 q; have f17 := fact224 q; have f18 := fact225 q; have f19 := fact197 p
  have f20 := fact192 p; have f21 := fact207 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_4_1 {r : Register} (h : Frame r 1 true 1) (p : Yes r 1 true 1 5) (n : No r 1 true 1 6 1) : False := by
  have f0 := fact186 h; have f1 := fact187 h; have f2 := fact188 h; have f3 := fact194 h
  have f4 := fact189 h; have f5 := fact190 h; have f6 := fact195 h; have f7 := fact226 n
  have f8 := fact197 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_4_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 4) (p : Yes r 1 true 1 5) (n : No r 1 true 1 6 2) : False := by
  have f0 := fact185 h; have f1 := fact211 h; have f2 := fact186 h; have f3 := fact187 h
  have f4 := fact188 h; have f5 := fact189 h; have f6 := fact190 h; have f7 := fact195 h
  have f8 := fact227 n; have f9 := fact218 q; have f10 := fact228 q; have f11 := fact229 q
  have f12 := fact230 p; have f13 := fact207 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_4_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 4) (p : Yes r 1 true 1 5) (n : No r 1 true 1 6 3) : False := by
  have f0 := fact185 h; have f1 := fact186 h; have f2 := fact187 h; have f3 := fact188 h
  have f4 := fact194 h; have f5 := fact189 h; have f6 := fact190 h; have f7 := fact195 h
  have f8 := fact231 n; have f9 := fact218 q; have f10 := fact232 q; have f11 := fact197 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

private theorem case_p11 {r : Register} (h : Frame r 1 true 1) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) false i.val).contains r true 1) (h5 : (shape r false 1 (decide (orientation false 1 ≠ 1)) false 5).contains r true 1) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) false 4).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p11_0_0 h q p
    · exact cell_p11_0_1 h q p
    · exact cell_p11_0_2 h q p
    · exact cell_p11_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p11_1_0 h q p
    · exact cell_p11_1_1 h q p
    · exact cell_p11_1_2 h q p
    · exact cell_p11_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p11_2_0 h q p
    · exact cell_p11_2_1 h q p
    · exact cell_p11_2_2 h q p
    · exact cell_p11_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p11_3_0 h q p n
    · exact cell_p11_3_1 h q n
    · exact cell_p11_3_2 h q p n
    · exact cell_p11_3_3 h q n

private theorem std_p11 {r : Register} (h : Frame r 1 true 1)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) false 4).contains r true 1) (h5 : (shape r false 1 (decide (orientation false 1 ≠ 1)) false 5).contains r true 1) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) false 6).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_p11_4_0 h q p n
  · exact cell_p11_4_1 h p n
  · exact cell_p11_4_2 h q p n
  · exact cell_p11_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact233 h; have f1 := fact234 h; have f2 := fact235 h; have f3 := fact236 h
  have f4 := fact237 h; have f5 := fact238 q; have f6 := fact239 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact233 h; have f1 := fact234 h; have f2 := fact235 h; have f3 := fact236 h
  have f4 := fact237 h; have f5 := fact238 q; have f6 := fact239 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact233 h; have f1 := fact234 h; have f2 := fact235 h; have f3 := fact236 h
  have f4 := fact237 h; have f5 := fact238 q; have f6 := fact239 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 4 3) : False := by
  have f0 := fact233 h; have f1 := fact234 h; have f2 := fact235 h; have f3 := fact236 h
  have f4 := fact237 h; have f5 := fact240 n; have f6 := fact238 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact233 h; have f1 := fact234 h; have f2 := fact236 h; have f3 := fact237 h
  have f4 := fact241 h; have f5 := fact242 q; have f6 := fact243 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact233 h; have f1 := fact234 h; have f2 := fact236 h; have f3 := fact237 h
  have f4 := fact241 h; have f5 := fact242 q; have f6 := fact243 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact233 h; have f1 := fact234 h; have f2 := fact236 h; have f3 := fact237 h
  have f4 := fact241 h; have f5 := fact242 q; have f6 := fact243 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact233 h; have f1 := fact234 h; have f2 := fact236 h; have f3 := fact237 h
  have f4 := fact241 h; have f5 := fact242 q; have f6 := fact243 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact233 h; have f1 := fact234 h; have f2 := fact235 h; have f3 := fact236 h
  have f4 := fact237 h; have f5 := fact244 q; have f6 := fact239 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact233 h; have f1 := fact234 h; have f2 := fact235 h; have f3 := fact236 h
  have f4 := fact237 h; have f5 := fact244 q; have f6 := fact239 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact233 h; have f1 := fact234 h; have f2 := fact235 h; have f3 := fact236 h
  have f4 := fact237 h; have f5 := fact244 q; have f6 := fact239 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (n : No r 1 true 2 4 3) : False := by
  have f0 := fact233 h; have f1 := fact234 h; have f2 := fact235 h; have f3 := fact236 h
  have f4 := fact237 h; have f5 := fact240 n; have f6 := fact244 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 0) : False := by
  have f0 := fact233 h; have f1 := fact234 h; have f2 := fact235 h; have f3 := fact245 h
  have f4 := fact236 h; have f5 := fact237 h; have f6 := fact241 h; have f7 := fact246 h
  have f8 := fact247 h; have f9 := fact248 h; have f10 := fact249 h; have f11 := fact250 h
  have f12 := fact251 n; have f13 := fact252 n; have f14 := fact253 q; have f15 := fact254 q
  have f16 := fact255 q; have f17 := fact256 q; have f18 := fact257 p; have f19 := fact243 p
  have f20 := fact239 p; have f21 := fact258 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 1) : False := by
  have f0 := fact233 h; have f1 := fact234 h; have f2 := fact235 h; have f3 := fact236 h
  have f4 := fact237 h; have f5 := fact259 n; have f6 := fact255 q; have f7 := fact256 q
  have f8 := fact243 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 2) : False := by
  have f0 := fact233 h; have f1 := fact234 h; have f2 := fact235 h; have f3 := fact236 h
  have f4 := fact237 h; have f5 := fact260 n; have f6 := fact253 q; have f7 := fact261 q
  have f8 := fact239 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (n : No r 1 true 2 4 3) : False := by
  have f0 := fact233 h; have f1 := fact234 h; have f2 := fact236 h; have f3 := fact237 h
  have f4 := fact262 n; have f5 := fact253 q; have f6 := fact256 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_4_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 4) (p : Yes r 1 true 2 5) (n : No r 1 true 2 6 0) : False := by
  have f0 := fact233 h; have f1 := fact234 h; have f2 := fact235 h; have f3 := fact236 h
  have f4 := fact237 h; have f5 := fact241 h; have f6 := fact263 n; have f7 := fact264 q
  have f8 := fact265 q; have f9 := fact266 q; have f10 := fact267 q; have f11 := fact268 q
  have f12 := fact269 q; have f13 := fact270 q; have f14 := fact271 q; have f15 := fact243 p
  have f16 := fact239 p; have f17 := fact272 p; have f18 := fact273 p; have f19 := fact258 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_4_1 {r : Register} (h : Frame r 1 true 2) (p : Yes r 1 true 2 5) (n : No r 1 true 2 6 1) : False := by
  have f0 := fact233 h; have f1 := fact234 h; have f2 := fact235 h; have f3 := fact236 h
  have f4 := fact237 h; have f5 := fact241 h; have f6 := fact274 n; have f7 := fact243 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_4_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 4) (p : Yes r 1 true 2 5) (n : No r 1 true 2 6 2) : False := by
  have f0 := fact233 h; have f1 := fact234 h; have f2 := fact235 h; have f3 := fact245 h
  have f4 := fact236 h; have f5 := fact237 h; have f6 := fact241 h; have f7 := fact275 n
  have f8 := fact264 q; have f9 := fact276 q; have f10 := fact258 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_4_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 4) (p : Yes r 1 true 2 5) (n : No r 1 true 2 6 3) : False := by
  have f0 := fact233 h; have f1 := fact234 h; have f2 := fact235 h; have f3 := fact236 h
  have f4 := fact237 h; have f5 := fact241 h; have f6 := fact277 n; have f7 := fact264 q
  have f8 := fact278 q; have f9 := fact243 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_p12 {r : Register} (h : Frame r 1 true 2) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) false i.val).contains r true 2) (h5 : (shape r false 1 (decide (orientation false 1 ≠ 1)) false 5).contains r true 2) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) false 4).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p12_0_0 h q p
    · exact cell_p12_0_1 h q p
    · exact cell_p12_0_2 h q p
    · exact cell_p12_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p12_1_0 h q p
    · exact cell_p12_1_1 h q p
    · exact cell_p12_1_2 h q p
    · exact cell_p12_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p12_2_0 h q p
    · exact cell_p12_2_1 h q p
    · exact cell_p12_2_2 h q p
    · exact cell_p12_2_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p12_3_0 h q p n
    · exact cell_p12_3_1 h q p n
    · exact cell_p12_3_2 h q p n
    · exact cell_p12_3_3 h q n

private theorem std_p12 {r : Register} (h : Frame r 1 true 2)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) false 4).contains r true 2) (h5 : (shape r false 1 (decide (orientation false 1 ≠ 1)) false 5).contains r true 2) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) false 6).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_p12_4_0 h q p n
  · exact cell_p12_4_1 h p n
  · exact cell_p12_4_2 h q p n
  · exact cell_p12_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact279 h; have f1 := fact280 h; have f2 := fact281 h; have f3 := fact282 h
  have f4 := fact283 h; have f5 := fact284 q; have f6 := fact285 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact279 h; have f1 := fact280 h; have f2 := fact281 h; have f3 := fact282 h
  have f4 := fact283 h; have f5 := fact284 q; have f6 := fact285 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 4 2) : False := by
  have f0 := fact279 h; have f1 := fact280 h; have f2 := fact281 h; have f3 := fact282 h
  have f4 := fact283 h; have f5 := fact286 n; have f6 := fact284 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact279 h; have f1 := fact280 h; have f2 := fact281 h; have f3 := fact282 h
  have f4 := fact283 h; have f5 := fact284 q; have f6 := fact285 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (n : No r (-1) false 0 4 0) : False := by
  have f0 := fact287 h; have f1 := fact288 h; have f2 := fact289 n; have f3 := fact290 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact279 h; have f1 := fact281 h; have f2 := fact282 h; have f3 := fact291 h
  have f4 := fact283 h; have f5 := fact290 q; have f6 := fact292 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact279 h; have f1 := fact281 h; have f2 := fact282 h; have f3 := fact291 h
  have f4 := fact283 h; have f5 := fact290 q; have f6 := fact292 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact279 h; have f1 := fact281 h; have f2 := fact282 h; have f3 := fact291 h
  have f4 := fact283 h; have f5 := fact290 q; have f6 := fact292 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact279 h; have f1 := fact280 h; have f2 := fact281 h; have f3 := fact282 h
  have f4 := fact283 h; have f5 := fact293 q; have f6 := fact285 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact279 h; have f1 := fact280 h; have f2 := fact281 h; have f3 := fact282 h
  have f4 := fact283 h; have f5 := fact293 q; have f6 := fact285 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (n : No r (-1) false 0 4 2) : False := by
  have f0 := fact279 h; have f1 := fact280 h; have f2 := fact281 h; have f3 := fact282 h
  have f4 := fact283 h; have f5 := fact286 n; have f6 := fact293 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact279 h; have f1 := fact280 h; have f2 := fact281 h; have f3 := fact282 h
  have f4 := fact283 h; have f5 := fact293 q; have f6 := fact285 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 0) : False := by
  have f0 := fact294 h; have f1 := fact295 h; have f2 := fact279 h; have f3 := fact280 h
  have f4 := fact281 h; have f5 := fact296 h; have f6 := fact297 h; have f7 := fact282 h
  have f8 := fact283 h; have f9 := fact298 n; have f10 := fact299 q; have f11 := fact300 q
  have f12 := fact301 q; have f13 := fact302 q; have f14 := fact303 q; have f15 := fact304 p
  have f16 := fact292 p; have f17 := fact305 p; have f18 := fact306 p; have f19 := fact307 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 1) : False := by
  have f0 := fact279 h; have f1 := fact280 h; have f2 := fact281 h; have f3 := fact282 h
  have f4 := fact283 h; have f5 := fact308 n; have f6 := fact302 q; have f7 := fact303 q
  have f8 := fact292 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (n : No r (-1) false 0 4 2) : False := by
  have f0 := fact279 h; have f1 := fact280 h; have f2 := fact281 h; have f3 := fact282 h
  have f4 := fact291 h; have f5 := fact283 h; have f6 := fact309 h; have f7 := fact310 n
  have f8 := fact311 n; have f9 := fact299 q; have f10 := fact301 q; have f11 := fact302 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 3) : False := by
  have f0 := fact279 h; have f1 := fact280 h; have f2 := fact281 h; have f3 := fact282 h
  have f4 := fact283 h; have f5 := fact312 n; have f6 := fact299 q; have f7 := fact301 q
  have f8 := fact285 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_4_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 4) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 6 0) : False := by
  have f0 := fact279 h; have f1 := fact280 h; have f2 := fact281 h; have f3 := fact296 h
  have f4 := fact282 h; have f5 := fact291 h; have f6 := fact283 h; have f7 := fact288 h
  have f8 := fact313 n; have f9 := fact314 q; have f10 := fact315 q; have f11 := fact316 q
  have f12 := fact317 q; have f13 := fact318 q; have f14 := fact319 q; have f15 := fact292 p
  have f16 := fact285 p; have f17 := fact307 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_4_1 {r : Register} (h : Frame r (-1) false 0) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 6 1) : False := by
  have f0 := fact279 h; have f1 := fact280 h; have f2 := fact281 h; have f3 := fact282 h
  have f4 := fact291 h; have f5 := fact283 h; have f6 := fact320 n; have f7 := fact292 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_4_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 4) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 6 2) : False := by
  have f0 := fact279 h; have f1 := fact280 h; have f2 := fact281 h; have f3 := fact282 h
  have f4 := fact291 h; have f5 := fact283 h; have f6 := fact321 n; have f7 := fact314 q
  have f8 := fact322 q; have f9 := fact292 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_4_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 4) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 6 3) : False := by
  have f0 := fact295 h; have f1 := fact323 h; have f2 := fact279 h; have f3 := fact280 h
  have f4 := fact281 h; have f5 := fact296 h; have f6 := fact282 h; have f7 := fact291 h
  have f8 := fact283 h; have f9 := fact288 h; have f10 := fact324 h; have f11 := fact325 n
  have f12 := fact314 q; have f13 := fact315 q; have f14 := fact316 q; have f15 := fact317 q
  have f16 := fact318 q; have f17 := fact319 q; have f18 := fact326 q; have f19 := fact304 p
  have f20 := fact292 p; have f21 := fact327 p; have f22 := fact328 p; have f23 := fact329 p
  have f24 := fact330 p; have f25 := fact331 p; have f26 := fact285 p; have f27 := fact307 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
  close_case

private theorem case_m00 {r : Register} (h : Frame r (-1) false 0) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false i.val).contains r false 0) (h5 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 5).contains r false 0) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 4).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m00_0_0 h q p
    · exact cell_m00_0_1 h q p
    · exact cell_m00_0_2 h q n
    · exact cell_m00_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m00_1_0 h q n
    · exact cell_m00_1_1 h q p
    · exact cell_m00_1_2 h q p
    · exact cell_m00_1_3 h q p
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
    · exact cell_m00_3_2 h q n
    · exact cell_m00_3_3 h q p n

private theorem std_m00 {r : Register} (h : Frame r (-1) false 0)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 4).contains r false 0) (h5 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 5).contains r false 0) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 6).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_m00_4_0 h q p n
  · exact cell_m00_4_1 h p n
  · exact cell_m00_4_2 h q p n
  · exact cell_m00_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact334 h; have f3 := fact335 h
  have f4 := fact336 h; have f5 := fact337 h; have f6 := fact338 q; have f7 := fact339 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact334 h; have f3 := fact335 h
  have f4 := fact336 h; have f5 := fact337 h; have f6 := fact338 q; have f7 := fact339 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 4 2) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact334 h; have f3 := fact335 h
  have f4 := fact336 h; have f5 := fact337 h; have f6 := fact340 n; have f7 := fact338 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact334 h; have f3 := fact335 h
  have f4 := fact336 h; have f5 := fact337 h; have f6 := fact338 q; have f7 := fact339 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact334 h; have f3 := fact336 h
  have f4 := fact337 h; have f5 := fact341 h; have f6 := fact342 q; have f7 := fact343 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact334 h; have f3 := fact336 h
  have f4 := fact337 h; have f5 := fact341 h; have f6 := fact342 q; have f7 := fact343 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact334 h; have f3 := fact336 h
  have f4 := fact337 h; have f5 := fact341 h; have f6 := fact342 q; have f7 := fact343 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact334 h; have f3 := fact336 h
  have f4 := fact337 h; have f5 := fact341 h; have f6 := fact342 q; have f7 := fact343 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact334 h; have f3 := fact335 h
  have f4 := fact336 h; have f5 := fact337 h; have f6 := fact344 q; have f7 := fact339 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact334 h; have f3 := fact335 h
  have f4 := fact336 h; have f5 := fact337 h; have f6 := fact344 q; have f7 := fact339 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (n : No r (-1) false 1 4 2) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact334 h; have f3 := fact335 h
  have f4 := fact336 h; have f5 := fact337 h; have f6 := fact340 n; have f7 := fact344 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact334 h; have f3 := fact335 h
  have f4 := fact336 h; have f5 := fact337 h; have f6 := fact344 q; have f7 := fact339 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 0) : False := by
  have f0 := fact332 h; have f1 := fact345 h; have f2 := fact346 h; have f3 := fact333 h
  have f4 := fact334 h; have f5 := fact335 h; have f6 := fact347 h; have f7 := fact336 h
  have f8 := fact337 h; have f9 := fact341 h; have f10 := fact348 h; have f11 := fact349 h
  have f12 := fact350 n; have f13 := fact351 q; have f14 := fact352 q; have f15 := fact353 q
  have f16 := fact354 q; have f17 := fact355 q; have f18 := fact356 p; have f19 := fact343 p
  have f20 := fact357 p; have f21 := fact358 p; have f22 := fact359 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (n : No r (-1) false 1 4 1) : False := by
  have f0 := fact333 h; have f1 := fact334 h; have f2 := fact335 h; have f3 := fact347 h
  have f4 := fact336 h; have f5 := fact337 h; have f6 := fact360 n; have f7 := fact353 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (n : No r (-1) false 1 4 2) : False := by
  have f0 := fact346 h; have f1 := fact333 h; have f2 := fact334 h; have f3 := fact335 h
  have f4 := fact336 h; have f5 := fact337 h; have f6 := fact341 h; have f7 := fact361 h
  have f8 := fact362 h; have f9 := fact363 n; have f10 := fact364 n; have f11 := fact351 q
  have f12 := fact354 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 3) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact334 h; have f3 := fact335 h
  have f4 := fact347 h; have f5 := fact336 h; have f6 := fact337 h; have f7 := fact341 h
  have f8 := fact365 n; have f9 := fact351 q; have f10 := fact343 p; have f11 := fact339 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_4_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 4) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 6 0) : False := by
  have f0 := fact332 h; have f1 := fact346 h; have f2 := fact333 h; have f3 := fact334 h
  have f4 := fact335 h; have f5 := fact347 h; have f6 := fact336 h; have f7 := fact337 h
  have f8 := fact341 h; have f9 := fact366 n; have f10 := fact367 q; have f11 := fact368 q
  have f12 := fact369 q; have f13 := fact343 p; have f14 := fact339 p; have f15 := fact359 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_4_1 {r : Register} (h : Frame r (-1) false 1) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 6 1) : False := by
  have f0 := fact333 h; have f1 := fact334 h; have f2 := fact335 h; have f3 := fact347 h
  have f4 := fact336 h; have f5 := fact337 h; have f6 := fact341 h; have f7 := fact370 n
  have f8 := fact343 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_4_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 4) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 6 2) : False := by
  have f0 := fact332 h; have f1 := fact333 h; have f2 := fact334 h; have f3 := fact335 h
  have f4 := fact347 h; have f5 := fact336 h; have f6 := fact337 h; have f7 := fact341 h
  have f8 := fact371 n; have f9 := fact367 q; have f10 := fact372 q; have f11 := fact343 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_4_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 4) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 6 3) : False := by
  have f0 := fact346 h; have f1 := fact333 h; have f2 := fact334 h; have f3 := fact335 h
  have f4 := fact336 h; have f5 := fact337 h; have f6 := fact341 h; have f7 := fact373 n
  have f8 := fact367 q; have f9 := fact369 q; have f10 := fact343 p; have f11 := fact374 p
  have f12 := fact359 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

private theorem case_m01 {r : Register} (h : Frame r (-1) false 1) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false i.val).contains r false 1) (h5 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 5).contains r false 1) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 4).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m01_0_0 h q p
    · exact cell_m01_0_1 h q p
    · exact cell_m01_0_2 h q n
    · exact cell_m01_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m01_1_0 h q p
    · exact cell_m01_1_1 h q p
    · exact cell_m01_1_2 h q p
    · exact cell_m01_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m01_2_0 h q p
    · exact cell_m01_2_1 h q p
    · exact cell_m01_2_2 h q n
    · exact cell_m01_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m01_3_0 h q p n
    · exact cell_m01_3_1 h q n
    · exact cell_m01_3_2 h q n
    · exact cell_m01_3_3 h q p n

private theorem std_m01 {r : Register} (h : Frame r (-1) false 1)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 4).contains r false 1) (h5 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 5).contains r false 1) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 6).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_m01_4_0 h q p n
  · exact cell_m01_4_1 h p n
  · exact cell_m01_4_2 h q p n
  · exact cell_m01_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact375 h; have f1 := fact376 h; have f2 := fact377 h; have f3 := fact378 h
  have f4 := fact379 h; have f5 := fact380 q; have f6 := fact381 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact375 h; have f1 := fact376 h; have f2 := fact377 h; have f3 := fact378 h
  have f4 := fact379 h; have f5 := fact380 q; have f6 := fact381 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (n : No r (-1) false 2 4 2) : False := by
  have f0 := fact375 h; have f1 := fact376 h; have f2 := fact377 h; have f3 := fact378 h
  have f4 := fact379 h; have f5 := fact382 n; have f6 := fact380 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact375 h; have f1 := fact376 h; have f2 := fact377 h; have f3 := fact378 h
  have f4 := fact379 h; have f5 := fact380 q; have f6 := fact381 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact375 h; have f1 := fact376 h; have f2 := fact378 h; have f3 := fact379 h
  have f4 := fact383 h; have f5 := fact384 q; have f6 := fact385 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact375 h; have f1 := fact376 h; have f2 := fact378 h; have f3 := fact379 h
  have f4 := fact383 h; have f5 := fact384 q; have f6 := fact385 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact375 h; have f1 := fact376 h; have f2 := fact378 h; have f3 := fact379 h
  have f4 := fact383 h; have f5 := fact384 q; have f6 := fact385 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact375 h; have f1 := fact376 h; have f2 := fact378 h; have f3 := fact379 h
  have f4 := fact383 h; have f5 := fact384 q; have f6 := fact385 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact375 h; have f1 := fact376 h; have f2 := fact377 h; have f3 := fact378 h
  have f4 := fact379 h; have f5 := fact386 q; have f6 := fact381 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact375 h; have f1 := fact376 h; have f2 := fact377 h; have f3 := fact378 h
  have f4 := fact379 h; have f5 := fact386 q; have f6 := fact381 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (n : No r (-1) false 2 4 2) : False := by
  have f0 := fact375 h; have f1 := fact376 h; have f2 := fact377 h; have f3 := fact378 h
  have f4 := fact379 h; have f5 := fact382 n; have f6 := fact386 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact375 h; have f1 := fact376 h; have f2 := fact377 h; have f3 := fact378 h
  have f4 := fact379 h; have f5 := fact386 q; have f6 := fact381 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 0) : False := by
  have f0 := fact387 h; have f1 := fact375 h; have f2 := fact377 h; have f3 := fact388 h
  have f4 := fact378 h; have f5 := fact383 h; have f6 := fact389 h; have f7 := fact390 h
  have f8 := fact391 h; have f9 := fact392 n; have f10 := fact393 q; have f11 := fact394 q
  have f12 := fact395 q; have f13 := fact396 q; have f14 := fact397 q; have f15 := fact398 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 1) : False := by
  have f0 := fact375 h; have f1 := fact376 h; have f2 := fact377 h; have f3 := fact378 h
  have f4 := fact379 h; have f5 := fact399 n; have f6 := fact396 q; have f7 := fact397 q
  have f8 := fact385 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (n : No r (-1) false 2 4 2) : False := by
  have f0 := fact387 h; have f1 := fact375 h; have f2 := fact376 h; have f3 := fact377 h
  have f4 := fact378 h; have f5 := fact379 h; have f6 := fact383 h; have f7 := fact400 h
  have f8 := fact401 h; have f9 := fact402 n; have f10 := fact403 n; have f11 := fact393 q
  have f12 := fact396 q; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 3) : False := by
  have f0 := fact375 h; have f1 := fact376 h; have f2 := fact377 h; have f3 := fact378 h
  have f4 := fact379 h; have f5 := fact404 n; have f6 := fact393 q; have f7 := fact395 q
  have f8 := fact381 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_4_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 4) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 6 0) : False := by
  have f0 := fact387 h; have f1 := fact375 h; have f2 := fact376 h; have f3 := fact377 h
  have f4 := fact378 h; have f5 := fact379 h; have f6 := fact383 h; have f7 := fact400 h
  have f8 := fact405 n; have f9 := fact406 q; have f10 := fact407 q; have f11 := fact381 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_4_1 {r : Register} (h : Frame r (-1) false 2) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 6 1) : False := by
  have f0 := fact375 h; have f1 := fact376 h; have f2 := fact377 h; have f3 := fact378 h
  have f4 := fact379 h; have f5 := fact383 h; have f6 := fact408 n; have f7 := fact385 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_4_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 4) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 6 2) : False := by
  have f0 := fact375 h; have f1 := fact376 h; have f2 := fact377 h; have f3 := fact378 h
  have f4 := fact379 h; have f5 := fact383 h; have f6 := fact409 n; have f7 := fact410 q
  have f8 := fact407 q; have f9 := fact385 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_4_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 4) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 6 3) : False := by
  have f0 := fact375 h; have f1 := fact376 h; have f2 := fact377 h; have f3 := fact388 h
  have f4 := fact378 h; have f5 := fact379 h; have f6 := fact383 h; have f7 := fact389 h
  have f8 := fact411 n; have f9 := fact410 q; have f10 := fact407 q; have f11 := fact412 p
  have f12 := fact398 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

private theorem case_m02 {r : Register} (h : Frame r (-1) false 2) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false i.val).contains r false 2) (h5 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 5).contains r false 2) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 4).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m02_0_0 h q p
    · exact cell_m02_0_1 h q p
    · exact cell_m02_0_2 h q n
    · exact cell_m02_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m02_1_0 h q p
    · exact cell_m02_1_1 h q p
    · exact cell_m02_1_2 h q p
    · exact cell_m02_1_3 h q p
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
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 4).contains r false 2) (h5 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 5).contains r false 2) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 6).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_m02_4_0 h q p n
  · exact cell_m02_4_1 h p n
  · exact cell_m02_4_2 h q p n
  · exact cell_m02_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact413 h; have f1 := fact414 h; have f2 := fact415 h; have f3 := fact416 h
  have f4 := fact417 h; have f5 := fact418 q; have f6 := fact419 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact413 h; have f1 := fact414 h; have f2 := fact415 h; have f3 := fact416 h
  have f4 := fact417 h; have f5 := fact418 q; have f6 := fact419 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 4 2) : False := by
  have f0 := fact413 h; have f1 := fact414 h; have f2 := fact415 h; have f3 := fact416 h
  have f4 := fact417 h; have f5 := fact420 n; have f6 := fact418 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact413 h; have f1 := fact414 h; have f2 := fact415 h; have f3 := fact416 h
  have f4 := fact417 h; have f5 := fact418 q; have f6 := fact419 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 4 0) : False := by
  have f0 := fact421 h; have f1 := fact422 h; have f2 := fact423 n; have f3 := fact424 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact413 h; have f1 := fact415 h; have f2 := fact416 h; have f3 := fact425 h
  have f4 := fact417 h; have f5 := fact424 q; have f6 := fact426 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact413 h; have f1 := fact415 h; have f2 := fact416 h; have f3 := fact425 h
  have f4 := fact417 h; have f5 := fact424 q; have f6 := fact426 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact413 h; have f1 := fact415 h; have f2 := fact416 h; have f3 := fact425 h
  have f4 := fact417 h; have f5 := fact424 q; have f6 := fact426 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact413 h; have f1 := fact414 h; have f2 := fact415 h; have f3 := fact416 h
  have f4 := fact417 h; have f5 := fact427 q; have f6 := fact419 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact413 h; have f1 := fact414 h; have f2 := fact415 h; have f3 := fact416 h
  have f4 := fact417 h; have f5 := fact427 q; have f6 := fact419 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 4 2) : False := by
  have f0 := fact413 h; have f1 := fact414 h; have f2 := fact415 h; have f3 := fact416 h
  have f4 := fact417 h; have f5 := fact420 n; have f6 := fact427 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact413 h; have f1 := fact414 h; have f2 := fact415 h; have f3 := fact416 h
  have f4 := fact417 h; have f5 := fact427 q; have f6 := fact419 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 4 0) : False := by
  have f0 := fact415 h; have f1 := fact428 h; have f2 := fact417 h; have f3 := fact429 n
  have f4 := fact430 q; have f5 := fact431 q; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 4 1) : False := by
  have f0 := fact413 h; have f1 := fact414 h; have f2 := fact415 h; have f3 := fact416 h
  have f4 := fact417 h; have f5 := fact432 n; have f6 := fact431 q; have f7 := fact433 q
  have f8 := fact426 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 4 2) : False := by
  have f0 := fact413 h; have f1 := fact415 h; have f2 := fact416 h; have f3 := fact417 h
  have f4 := fact434 n; have f5 := fact435 q; have f6 := fact431 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 4 3) : False := by
  have f0 := fact413 h; have f1 := fact414 h; have f2 := fact415 h; have f3 := fact436 h
  have f4 := fact416 h; have f5 := fact417 h; have f6 := fact437 n; have f7 := fact435 q
  have f8 := fact438 q; have f9 := fact419 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_4_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 4) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 6 0) : False := by
  have f0 := fact413 h; have f1 := fact414 h; have f2 := fact415 h; have f3 := fact416 h
  have f4 := fact425 h; have f5 := fact417 h; have f6 := fact439 n; have f7 := fact440 q
  have f8 := fact441 q; have f9 := fact442 q; have f10 := fact443 q; have f11 := fact444 q
  have f12 := fact445 q; have f13 := fact426 p; have f14 := fact419 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_4_1 {r : Register} (h : Frame r (-1) true 0) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 6 1) : False := by
  have f0 := fact413 h; have f1 := fact414 h; have f2 := fact415 h; have f3 := fact416 h
  have f4 := fact425 h; have f5 := fact417 h; have f6 := fact446 n; have f7 := fact426 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_4_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 4) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 6 2) : False := by
  have f0 := fact413 h; have f1 := fact414 h; have f2 := fact415 h; have f3 := fact416 h
  have f4 := fact425 h; have f5 := fact417 h; have f6 := fact447 n; have f7 := fact440 q
  have f8 := fact448 q; have f9 := fact426 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_4_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 4) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 6 3) : False := by
  have f0 := fact413 h; have f1 := fact414 h; have f2 := fact415 h; have f3 := fact416 h
  have f4 := fact425 h; have f5 := fact417 h; have f6 := fact449 n; have f7 := fact440 q
  have f8 := fact450 q; have f9 := fact451 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_m10 {r : Register} (h : Frame r (-1) true 0) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false i.val).contains r true 0) (h5 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 5).contains r true 0) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 4).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m10_0_0 h q p
    · exact cell_m10_0_1 h q p
    · exact cell_m10_0_2 h q n
    · exact cell_m10_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m10_1_0 h q n
    · exact cell_m10_1_1 h q p
    · exact cell_m10_1_2 h q p
    · exact cell_m10_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m10_2_0 h q p
    · exact cell_m10_2_1 h q p
    · exact cell_m10_2_2 h q n
    · exact cell_m10_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m10_3_0 h q n
    · exact cell_m10_3_1 h q p n
    · exact cell_m10_3_2 h q n
    · exact cell_m10_3_3 h q p n

private theorem std_m10 {r : Register} (h : Frame r (-1) true 0)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 4).contains r true 0) (h5 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 5).contains r true 0) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 6).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_m10_4_0 h q p n
  · exact cell_m10_4_1 h p n
  · exact cell_m10_4_2 h q p n
  · exact cell_m10_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact452 h; have f1 := fact453 h; have f2 := fact454 h; have f3 := fact455 h
  have f4 := fact456 h; have f5 := fact457 h; have f6 := fact458 q; have f7 := fact459 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact452 h; have f1 := fact453 h; have f2 := fact454 h; have f3 := fact455 h
  have f4 := fact456 h; have f5 := fact457 h; have f6 := fact458 q; have f7 := fact459 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 4 2) : False := by
  have f0 := fact452 h; have f1 := fact453 h; have f2 := fact454 h; have f3 := fact455 h
  have f4 := fact456 h; have f5 := fact457 h; have f6 := fact460 n; have f7 := fact458 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact452 h; have f1 := fact453 h; have f2 := fact454 h; have f3 := fact455 h
  have f4 := fact456 h; have f5 := fact457 h; have f6 := fact458 q; have f7 := fact459 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact452 h; have f1 := fact453 h; have f2 := fact454 h; have f3 := fact461 h
  have f4 := fact456 h; have f5 := fact457 h; have f6 := fact462 h; have f7 := fact463 q
  have f8 := fact464 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact452 h; have f1 := fact453 h; have f2 := fact454 h; have f3 := fact461 h
  have f4 := fact456 h; have f5 := fact457 h; have f6 := fact462 h; have f7 := fact463 q
  have f8 := fact464 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact452 h; have f1 := fact453 h; have f2 := fact454 h; have f3 := fact461 h
  have f4 := fact456 h; have f5 := fact457 h; have f6 := fact462 h; have f7 := fact463 q
  have f8 := fact464 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact452 h; have f1 := fact453 h; have f2 := fact454 h; have f3 := fact461 h
  have f4 := fact456 h; have f5 := fact457 h; have f6 := fact462 h; have f7 := fact463 q
  have f8 := fact464 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact452 h; have f1 := fact453 h; have f2 := fact454 h; have f3 := fact455 h
  have f4 := fact456 h; have f5 := fact457 h; have f6 := fact465 q; have f7 := fact459 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact452 h; have f1 := fact453 h; have f2 := fact454 h; have f3 := fact455 h
  have f4 := fact456 h; have f5 := fact457 h; have f6 := fact465 q; have f7 := fact459 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (n : No r (-1) true 1 4 2) : False := by
  have f0 := fact452 h; have f1 := fact453 h; have f2 := fact454 h; have f3 := fact455 h
  have f4 := fact456 h; have f5 := fact457 h; have f6 := fact460 n; have f7 := fact465 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact452 h; have f1 := fact453 h; have f2 := fact454 h; have f3 := fact455 h
  have f4 := fact456 h; have f5 := fact457 h; have f6 := fact465 q; have f7 := fact459 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 4 0) : False := by
  have f0 := fact466 h; have f1 := fact453 h; have f2 := fact454 h; have f3 := fact455 h
  have f4 := fact456 h; have f5 := fact457 h; have f6 := fact467 n; have f7 := fact468 q
  have f8 := fact469 q; have f9 := fact470 q; have f10 := fact471 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (n : No r (-1) true 1 4 1) : False := by
  have f0 := fact453 h; have f1 := fact454 h; have f2 := fact455 h; have f3 := fact461 h
  have f4 := fact456 h; have f5 := fact457 h; have f6 := fact472 n; have f7 := fact473 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (n : No r (-1) true 1 4 2) : False := by
  have f0 := fact452 h; have f1 := fact453 h; have f2 := fact454 h; have f3 := fact456 h
  have f4 := fact457 h; have f5 := fact474 n; have f6 := fact475 q; have f7 := fact469 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 4 3) : False := by
  have f0 := fact452 h; have f1 := fact453 h; have f2 := fact454 h; have f3 := fact455 h
  have f4 := fact461 h; have f5 := fact456 h; have f6 := fact457 h; have f7 := fact462 h
  have f8 := fact476 n; have f9 := fact475 q; have f10 := fact464 p; have f11 := fact459 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_4_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 4) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 6 0) : False := by
  have f0 := fact452 h; have f1 := fact466 h; have f2 := fact453 h; have f3 := fact454 h
  have f4 := fact455 h; have f5 := fact461 h; have f6 := fact456 h; have f7 := fact457 h
  have f8 := fact462 h; have f9 := fact477 h; have f10 := fact478 n; have f11 := fact479 q
  have f12 := fact480 q; have f13 := fact481 q; have f14 := fact482 q; have f15 := fact483 q
  have f16 := fact484 q; have f17 := fact464 p; have f18 := fact459 p; have f19 := fact485 p
  have f20 := fact471 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_4_1 {r : Register} (h : Frame r (-1) true 1) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 6 1) : False := by
  have f0 := fact453 h; have f1 := fact454 h; have f2 := fact455 h; have f3 := fact461 h
  have f4 := fact456 h; have f5 := fact457 h; have f6 := fact462 h; have f7 := fact486 n
  have f8 := fact464 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_4_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 4) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 6 2) : False := by
  have f0 := fact452 h; have f1 := fact453 h; have f2 := fact454 h; have f3 := fact455 h
  have f4 := fact461 h; have f5 := fact456 h; have f6 := fact457 h; have f7 := fact462 h
  have f8 := fact487 n; have f9 := fact479 q; have f10 := fact488 q; have f11 := fact464 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_4_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 4) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 6 3) : False := by
  have f0 := fact452 h; have f1 := fact466 h; have f2 := fact453 h; have f3 := fact454 h
  have f4 := fact455 h; have f5 := fact456 h; have f6 := fact457 h; have f7 := fact462 h
  have f8 := fact489 n; have f9 := fact479 q; have f10 := fact490 q; have f11 := fact471 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

private theorem case_m11 {r : Register} (h : Frame r (-1) true 1) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false i.val).contains r true 1) (h5 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 5).contains r true 1) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 4).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m11_0_0 h q p
    · exact cell_m11_0_1 h q p
    · exact cell_m11_0_2 h q n
    · exact cell_m11_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m11_1_0 h q p
    · exact cell_m11_1_1 h q p
    · exact cell_m11_1_2 h q p
    · exact cell_m11_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m11_2_0 h q p
    · exact cell_m11_2_1 h q p
    · exact cell_m11_2_2 h q n
    · exact cell_m11_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m11_3_0 h q p n
    · exact cell_m11_3_1 h q n
    · exact cell_m11_3_2 h q n
    · exact cell_m11_3_3 h q p n

private theorem std_m11 {r : Register} (h : Frame r (-1) true 1)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 4).contains r true 1) (h5 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 5).contains r true 1) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 6).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_m11_4_0 h q p n
  · exact cell_m11_4_1 h p n
  · exact cell_m11_4_2 h q p n
  · exact cell_m11_4_3 h q p n

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact491 h; have f1 := fact492 h; have f2 := fact493 h; have f3 := fact494 h
  have f4 := fact495 h; have f5 := fact496 q; have f6 := fact497 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact491 h; have f1 := fact492 h; have f2 := fact493 h; have f3 := fact494 h
  have f4 := fact495 h; have f5 := fact496 q; have f6 := fact497 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 4 2) : False := by
  have f0 := fact491 h; have f1 := fact492 h; have f2 := fact493 h; have f3 := fact494 h
  have f4 := fact495 h; have f5 := fact498 n; have f6 := fact496 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact491 h; have f1 := fact492 h; have f2 := fact493 h; have f3 := fact494 h
  have f4 := fact495 h; have f5 := fact496 q; have f6 := fact497 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact491 h; have f1 := fact492 h; have f2 := fact494 h; have f3 := fact495 h
  have f4 := fact499 h; have f5 := fact500 q; have f6 := fact501 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact491 h; have f1 := fact492 h; have f2 := fact494 h; have f3 := fact495 h
  have f4 := fact499 h; have f5 := fact500 q; have f6 := fact501 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact491 h; have f1 := fact492 h; have f2 := fact494 h; have f3 := fact495 h
  have f4 := fact499 h; have f5 := fact500 q; have f6 := fact501 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact491 h; have f1 := fact492 h; have f2 := fact494 h; have f3 := fact495 h
  have f4 := fact499 h; have f5 := fact500 q; have f6 := fact501 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact491 h; have f1 := fact492 h; have f2 := fact493 h; have f3 := fact494 h
  have f4 := fact495 h; have f5 := fact502 q; have f6 := fact497 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact491 h; have f1 := fact492 h; have f2 := fact493 h; have f3 := fact494 h
  have f4 := fact495 h; have f5 := fact502 q; have f6 := fact497 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (n : No r (-1) true 2 4 2) : False := by
  have f0 := fact491 h; have f1 := fact492 h; have f2 := fact493 h; have f3 := fact494 h
  have f4 := fact495 h; have f5 := fact498 n; have f6 := fact502 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact491 h; have f1 := fact492 h; have f2 := fact493 h; have f3 := fact494 h
  have f4 := fact495 h; have f5 := fact502 q; have f6 := fact497 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (n : No r (-1) true 2 4 0) : False := by
  have f0 := fact503 h; have f1 := fact504 n; have f2 := fact505 q; have f3 := fact506 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 1) : False := by
  have f0 := fact491 h; have f1 := fact492 h; have f2 := fact493 h; have f3 := fact494 h
  have f4 := fact495 h; have f5 := fact507 n; have f6 := fact506 q; have f7 := fact508 q
  have f8 := fact501 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (n : No r (-1) true 2 4 2) : False := by
  have f0 := fact491 h; have f1 := fact492 h; have f2 := fact493 h; have f3 := fact494 h
  have f4 := fact495 h; have f5 := fact499 h; have f6 := fact509 h; have f7 := fact510 n
  have f8 := fact511 n; have f9 := fact512 q; have f10 := fact513 q; have f11 := fact506 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 3) : False := by
  have f0 := fact491 h; have f1 := fact492 h; have f2 := fact493 h; have f3 := fact494 h
  have f4 := fact495 h; have f5 := fact514 n; have f6 := fact512 q; have f7 := fact513 q
  have f8 := fact497 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_4_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 4) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 6 0) : False := by
  have f0 := fact491 h; have f1 := fact492 h; have f2 := fact493 h; have f3 := fact515 h
  have f4 := fact494 h; have f5 := fact495 h; have f6 := fact499 h; have f7 := fact516 h
  have f8 := fact517 n; have f9 := fact518 n; have f10 := fact519 q; have f11 := fact520 q
  have f12 := fact521 q; have f13 := fact522 q; have f14 := fact523 q; have f15 := fact524 q
  have f16 := fact501 p; have f17 := fact497 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_4_1 {r : Register} (h : Frame r (-1) true 2) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 6 1) : False := by
  have f0 := fact491 h; have f1 := fact492 h; have f2 := fact493 h; have f3 := fact494 h
  have f4 := fact495 h; have f5 := fact499 h; have f6 := fact525 n; have f7 := fact501 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_4_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 4) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 6 2) : False := by
  have f0 := fact491 h; have f1 := fact492 h; have f2 := fact493 h; have f3 := fact494 h
  have f4 := fact495 h; have f5 := fact499 h; have f6 := fact526 n; have f7 := fact519 q
  have f8 := fact527 q; have f9 := fact501 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_4_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 4) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 6 3) : False := by
  have f0 := fact491 h; have f1 := fact492 h; have f2 := fact493 h; have f3 := fact515 h
  have f4 := fact528 h; have f5 := fact494 h; have f6 := fact495 h; have f7 := fact499 h
  have f8 := fact516 h; have f9 := fact529 h; have f10 := fact530 n; have f11 := fact519 q
  have f12 := fact520 q; have f13 := fact521 q; have f14 := fact522 q; have f15 := fact523 q
  have f16 := fact531 q; have f17 := fact532 q; have f18 := fact533 q; have f19 := fact501 p
  have f20 := fact534 p; have f21 := fact535 p; have f22 := fact497 p; have f23 := fact536 p
  have f24 := fact537 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24
  close_case

private theorem case_m12 {r : Register} (h : Frame r (-1) true 2) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false i.val).contains r true 2) (h5 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 5).contains r true 2) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 4).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m12_0_0 h q p
    · exact cell_m12_0_1 h q p
    · exact cell_m12_0_2 h q n
    · exact cell_m12_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m12_1_0 h q p
    · exact cell_m12_1_1 h q p
    · exact cell_m12_1_2 h q p
    · exact cell_m12_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m12_2_0 h q p
    · exact cell_m12_2_1 h q p
    · exact cell_m12_2_2 h q n
    · exact cell_m12_2_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m12_3_0 h q n
    · exact cell_m12_3_1 h q p n
    · exact cell_m12_3_2 h q n
    · exact cell_m12_3_3 h q p n

private theorem std_m12 {r : Register} (h : Frame r (-1) true 2)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 4).contains r true 2) (h5 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 5).contains r true 2) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) false 6).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 6) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  have q := Shape.inside_bounds _ _ _ _ (ok 4) hc
  rcases no with n|n|n|n
  · exact cell_m12_4_0 h q p n
  · exact cell_m12_4_1 h p n
  · exact cell_m12_4_2 h q p n
  · exact cell_m12_4_3 h q p n

/-- **The elongated L entry of sign `-` against the translated slot** at a `2` exit, in register
coordinates. -/
theorem arith : Arith false false := by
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

end FLatticePaper.Tiles.LAltTestsTwoMinus
