import FLatticePaper.Tiles.LAltFrame
import Mathlib.Tactic.ClearExcept

/-! The register contradictions for the pieces of the elongated L entry of sign `+` at a `2` exit: a piece and the slot
translated by the alternate shift against the faces of the slot, and the slot and its alternate translate against the
faces of its standard translate (generated from the integer-set cuts). -/

namespace FLatticePaper.Tiles.LAltTestsTwoPlus

open FLatticePaper.Farey CorrectedRegisterDiagram CorrectedLevelTests LAltFrame Lean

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

private theorem valid {r : Register} {prev : ℤ} {par : Bool} {sec : Fin 3} (h : Frame r prev par sec)
    (sign : prev=1 ∨ prev= -1) (i : Fin 7) (j : Fin 4) : ((shape r false prev (decide (orientation false prev ≠ 1)) true i.val).line r par sec j).valid := by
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
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact6 {r : Register} (b0 : Yes r 1 false 0 5) :
    r.X ≤ r.S + r.T + 4 + r.n + (-r.T + -r.S) := by
  normalize_fact b0 3 0

private theorem fact7 {r : Register} (b0 : No r 1 false 0 4 2) :
    r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact8 {r : Register} (b0 : Frame r 1 false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact9 {r : Register} (b0 : Yes r 1 false 0 1) :
    r.Y + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact10 {r : Register} (b0 : Yes r 1 false 0 5) :
    -4 ≤ r.Y - (-1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact11 {r : Register} (b0 : Frame r 1 false 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact12 {r : Register} (b0 : Frame r 1 false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact13 {r : Register} (b0 : No r 1 false 0 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact14 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact15 {r : Register} (b0 : Frame r 1 false 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact16 {r : Register} (b0 : Frame r 1 false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact17 {r : Register} (b0 : No r 1 false 0 4 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact18 {r : Register} (b0 : Yes r 1 false 0 2) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact19 {r : Register} (b0 : Frame r 1 false 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact20 {r : Register} (b0 : Frame r 1 false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact21 {r : Register} (b0 : Frame r 1 false 0) :
    2 * (r.S + r.T) < r.Y + 2 * r.n ∨ r.Y + 2 * r.n < 2 * (r.S + r.T) ∨ r.M + (r.X + (-r.d + -r.n)) ≤ 1 ∨ 1 ≤ r.X + (-r.d + -r.n) := by
  normalize_fact gap b0 4 1 0 (-1) 0

private theorem fact22 {r : Register} (b0 : No r 1 false 0 4 1) :
    2 * (r.S + r.T) - (r.Y + 2 * r.n) < 1 ∨ r.S + r.T < 1 - (r.X + (-r.d + -r.n)) := by
  normalize_fact b0 6

private theorem fact23 {r : Register} (b0 : Yes r 1 false 0 2) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact24 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.Y - 2 * r.T + 2 * r.n < 1 + 2 * r.S ∨ r.X - 1 + (-r.d + -r.n) ≤ r.T - r.M := by
  normalize_fact b0 1 4

private theorem fact25 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact26 {r : Register} (b0 : Yes r 1 false 0 5) :
    r.Y - (-1 + r.M) + 2 * r.n ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact27 {r : Register} (b0 : Yes r 1 false 0 5) :
    r.X - (-r.T + -r.S) < 3 + (r.S + r.T) + r.n ∨ 3 * (2 * (r.S + r.T)) + 1 ≤ r.Y - (-1 + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 2

private theorem fact28 {r : Register} (b0 : Yes r 1 false 0 5) :
    r.X - (-r.T + -r.S) < 2 + (r.S + r.T) + r.n ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y - (-1 + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact29 {r : Register} (b0 : Yes r 1 false 0 5) :
    r.X - (-r.T + -r.S) < 1 + (r.S + r.T) + r.n ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - (-1 + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact30 {r : Register} (b0 : Frame r 1 false 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact31 {r : Register} (b0 : No r 1 false 0 4 2) :
    r.X < 1 ∨ 2 * (r.S + r.T) < r.Y := by
  normalize_fact b0 6

private theorem fact32 {r : Register} (b0 : Yes r 1 false 0 5) :
    1 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ r.X - (-r.T + -r.S) + r.d ≤ r.S + r.T := by
  normalize_fact b0 0 6

private theorem fact33 {r : Register} (b0 : No r 1 false 0 4 3) :
    r.S + r.T ≤ 4 + (r.X + -r.n) := by
  normalize_fact b0 0

private theorem fact34 {r : Register} (b0 : Yes r 1 false 0 2) :
    r.Y - 2 * r.T + 2 * r.n ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem fact35 {r : Register} (b0 : Yes r 1 false 0 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact36 {r : Register} (b0 : No r 1 false 0 6 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact37 {r : Register} (b0 : No r 1 false 0 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 1 + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact38 {r : Register} (b0 : No r 1 false 0 6 1) :
    2 * (r.S + r.T) < r.Y + 1 + 2 * r.n ∨ r.X - (-r.T + -r.S) + (-r.d + -r.n) < 1 := by
  normalize_fact b0 5

private theorem fact39 {r : Register} (b0 : Yes r 1 false 0 4) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact40 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.Y + 2 * r.n ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact41 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.Y + 2 * r.n < 2 * (r.S + r.T) ∨ 1 ≤ r.X + (-r.d + -r.n) := by
  normalize_fact b0 1 5

private theorem fact42 {r : Register} (b0 : Yes r 1 false 0 4) :
    -1 < r.X ∨ r.Y ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact43 {r : Register} (b0 : Yes r 1 false 0 4) :
    0 < r.X ∨ r.Y ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact44 {r : Register} (b0 : Yes r 1 false 0 4) :
    r.X ≤ r.S + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact45 {r : Register} (b0 : No r 1 false 0 6 2) :
    r.X ≤ 4 + (-r.T + -r.S) := by
  normalize_fact b0 0

private theorem fact46 {r : Register} (b0 : Yes r 1 false 0 4) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact47 {r : Register} (b0 : No r 1 false 0 6 3) :
    r.S + r.T + r.n < r.X - (-r.T + -r.S) ∨ r.Y + 1 + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact48 {r : Register} (b0 : Frame r 1 false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact49 {r : Register} (b0 : Frame r 1 false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact50 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact51 {r : Register} (b0 : Frame r 1 false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact52 {r : Register} (b0 : Frame r 1 false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact53 {r : Register} (b0 : Frame r 1 false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact54 {r : Register} (b0 : Yes r 1 false 1 0) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact55 {r : Register} (b0 : Yes r 1 false 1 5) :
    r.X ≤ r.S + r.T + 4 + r.n + (-r.T + -r.S) := by
  normalize_fact b0 3 0

private theorem fact56 {r : Register} (b0 : Frame r 1 false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact57 {r : Register} (b0 : No r 1 false 1 4 2) :
    r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact58 {r : Register} (b0 : Frame r 1 false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact59 {r : Register} (b0 : Yes r 1 false 1 1) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact60 {r : Register} (b0 : Yes r 1 false 1 5) :
    -4 ≤ r.Y - (-1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact61 {r : Register} (b0 : Frame r 1 false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact62 {r : Register} (b0 : No r 1 false 1 4 0) :
    r.Y + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact63 {r : Register} (b0 : Yes r 1 false 1 2) :
    -4 ≤ r.Y - 2 * r.T + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact64 {r : Register} (b0 : Frame r 1 false 1) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact65 {r : Register} (b0 : No r 1 false 1 4 1) :
    2 * (r.S + r.T) < r.Y + (r.d - r.n) ∨ r.X + r.d < 1 := by
  normalize_fact b0 5

private theorem fact66 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem fact67 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.Y - 2 * r.T + (r.d - r.n) < 2 * r.S ∨ r.X - 1 + r.d ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact68 {r : Register} (b0 : Yes r 1 false 1 2) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact69 {r : Register} (b0 : Yes r 1 false 1 2) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact70 {r : Register} (b0 : Yes r 1 false 1 5) :
    r.X - (-r.T + -r.S) < 3 + (r.S + r.T) + r.n ∨ 3 * (2 * (r.S + r.T)) + 1 ≤ r.Y - (-1 + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 2

private theorem fact71 {r : Register} (b0 : Yes r 1 false 1 5) :
    r.X - (-r.T + -r.S) < 2 + (r.S + r.T) + r.n ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y - (-1 + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 3

private theorem fact72 {r : Register} (b0 : Yes r 1 false 1 5) :
    r.X - (-r.T + -r.S) < 1 + (r.S + r.T) + r.n ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - (-1 + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact73 {r : Register} (b0 : No r 1 false 1 4 2) :
    r.X < 1 ∨ 2 * (r.S + r.T) < r.Y := by
  normalize_fact b0 6

private theorem fact74 {r : Register} (b0 : Yes r 1 false 1 5) :
    0 < r.Y - (-1 + r.M) + 2 * r.n ∨ r.X - (-r.T + -r.S) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact75 {r : Register} (b0 : No r 1 false 1 4 3) :
    r.S + r.T ≤ 4 + (r.X + -r.n) := by
  normalize_fact b0 0

private theorem fact76 {r : Register} (b0 : Yes r 1 false 1 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact77 {r : Register} (b0 : No r 1 false 1 6 0) :
    r.Y + 1 + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact78 {r : Register} (b0 : No r 1 false 1 6 1) :
    2 * (r.S + r.T) - (r.Y + 1 + (r.d - r.n)) < -1 ∨ -r.T < 1 - (r.X - (-r.T + -r.S) + r.d) + r.S := by
  normalize_fact b0 4

private theorem fact79 {r : Register} (b0 : Yes r 1 false 1 4) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact80 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.Y + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact81 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.Y + (r.d - r.n) < 4 + 2 * (r.S + r.T) ∨ 4 * (r.S + r.T) + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 1

private theorem fact82 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.Y + (r.d - r.n) < 3 + 2 * (r.S + r.T) ∨ 3 * (r.S + r.T) + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 2

private theorem fact83 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.Y + (r.d - r.n) < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 3

private theorem fact84 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.Y + (r.d - r.n) < 1 + 2 * (r.S + r.T) ∨ 1 - (r.X + r.d) + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact85 {r : Register} (b0 : Yes r 1 false 1 4) :
    0 < r.X ∨ r.Y ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact86 {r : Register} (b0 : Yes r 1 false 1 4) :
    r.X ≤ r.S + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact87 {r : Register} (b0 : No r 1 false 1 6 2) :
    r.X ≤ 4 + (-r.T + -r.S) := by
  normalize_fact b0 0

private theorem fact88 {r : Register} (b0 : Yes r 1 false 1 4) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact89 {r : Register} (b0 : Frame r 1 false 1) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact90 {r : Register} (b0 : Frame r 1 false 1) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact91 {r : Register} (b0 : No r 1 false 1 6 3) :
    r.S + r.T + r.n < r.X - (-r.T + -r.S) ∨ r.Y + 1 + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact92 {r : Register} (b0 : Yes r 1 false 1 5) :
    -4 < r.Y - (-1 + r.M) + 2 * r.n ∨ r.X - (-r.T + -r.S) + (-r.d + -r.n) ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 0 1

private theorem fact93 {r : Register} (b0 : Yes r 1 false 1 5) :
    -3 < r.Y - (-1 + r.M) + 2 * r.n ∨ r.X - (-r.T + -r.S) + (-r.d + -r.n) ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 0 2

private theorem fact94 {r : Register} (b0 : Yes r 1 false 1 5) :
    -2 < r.Y - (-1 + r.M) + 2 * r.n ∨ r.X - (-r.T + -r.S) + (-r.d + -r.n) ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 0 3

private theorem fact95 {r : Register} (b0 : Yes r 1 false 1 5) :
    -1 < r.Y - (-1 + r.M) + 2 * r.n ∨ r.X - (-r.T + -r.S) + (-r.d + -r.n) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact96 {r : Register} (b0 : Yes r 1 false 1 5) :
    r.Y - (-1 + r.M) + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact97 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact98 {r : Register} (b0 : Frame r 1 false 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact99 {r : Register} (b0 : Frame r 1 false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact100 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact101 {r : Register} (b0 : Frame r 1 false 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact102 {r : Register} (b0 : Yes r 1 false 2 0) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact103 {r : Register} (b0 : Yes r 1 false 2 5) :
    r.X ≤ r.S + r.T + 4 + r.n + (-r.T + -r.S) := by
  normalize_fact b0 3 0

private theorem fact104 {r : Register} (b0 : No r 1 false 2 4 2) :
    r.X ≤ 4 := by
  normalize_fact b0 0

private theorem fact105 {r : Register} (b0 : Frame r 1 false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact106 {r : Register} (b0 : Yes r 1 false 2 1) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact107 {r : Register} (b0 : Yes r 1 false 2 5) :
    -4 ≤ r.Y - (-1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact108 {r : Register} (b0 : No r 1 false 2 4 0) :
    r.Y + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact109 {r : Register} (b0 : Yes r 1 false 2 2) :
    1 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact110 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact111 {r : Register} (b0 : Frame r 1 false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact112 {r : Register} (b0 : Frame r 1 false 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact113 {r : Register} (b0 : Frame r 1 false 2) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact114 {r : Register} (b0 : Frame r 1 false 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact115 {r : Register} (b0 : No r 1 false 2 4 1) :
    2 * (r.S + r.T) < r.Y + (r.d - r.n) ∨ r.X + r.d < 1 := by
  normalize_fact b0 5

private theorem fact116 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.Y - 2 * r.T + (r.d - r.n) < 2 * r.S ∨ r.X - 1 + r.d ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact117 {r : Register} (b0 : No r 1 false 2 4 2) :
    r.X < 1 ∨ 2 * (r.S + r.T) < r.Y := by
  normalize_fact b0 6

private theorem fact118 {r : Register} (b0 : No r 1 false 2 4 3) :
    r.S + r.T ≤ 4 + (r.X + -r.n) := by
  normalize_fact b0 0

private theorem fact119 {r : Register} (b0 : Yes r 1 false 2 2) :
    -4 ≤ r.Y - 2 * r.T + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact120 {r : Register} (b0 : Yes r 1 false 2 2) :
    r.Y - 2 * r.T + (r.d - r.n) ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem fact121 {r : Register} (b0 : Yes r 1 false 2 3) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact122 {r : Register} (b0 : No r 1 false 2 6 0) :
    r.Y + 1 + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact123 {r : Register} (b0 : No r 1 false 2 6 1) :
    2 * (r.S + r.T) - (r.Y + 1 + (r.d - r.n)) < -1 ∨ -r.T < 1 - (r.X - (-r.T + -r.S) + r.d) + r.S := by
  normalize_fact b0 4

private theorem fact124 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.Y + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact125 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.Y + (r.d - r.n) < 4 + 2 * (r.S + r.T) ∨ 4 * (r.S + r.T) + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 1

private theorem fact126 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.Y + (r.d - r.n) < 3 + 2 * (r.S + r.T) ∨ 3 * (r.S + r.T) + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 2

private theorem fact127 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.Y + (r.d - r.n) < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X + r.d := by
  normalize_fact b0 1 3

private theorem fact128 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.Y + (r.d - r.n) < 1 + 2 * (r.S + r.T) ∨ 1 - (r.X + r.d) + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact129 {r : Register} (b0 : Yes r 1 false 2 4) :
    0 < r.X ∨ r.Y ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact130 {r : Register} (b0 : Yes r 1 false 2 4) :
    r.X ≤ r.S + r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact131 {r : Register} (b0 : Yes r 1 false 2 5) :
    r.Y - (-1 + r.M) + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact132 {r : Register} (b0 : Yes r 1 false 2 5) :
    r.X - (-r.T + -r.S) < 4 + (r.S + r.T) + r.n ∨ 4 * (2 * (r.S + r.T)) + 1 ≤ r.Y - (-1 + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 1

private theorem fact133 {r : Register} (b0 : No r 1 false 2 6 2) :
    r.X ≤ 4 + (-r.T + -r.S) := by
  normalize_fact b0 0

private theorem fact134 {r : Register} (b0 : Yes r 1 false 2 4) :
    -4 ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact135 {r : Register} (b0 : Frame r 1 false 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact136 {r : Register} (b0 : No r 1 false 2 6 3) :
    r.S + r.T + r.n < r.X - (-r.T + -r.S) ∨ r.Y + 1 + (r.d + r.n) < 1 := by
  normalize_fact b0 5

private theorem fact137 {r : Register} (b0 : Yes r 1 false 2 5) :
    -4 < r.Y - (-1 + r.M) + 2 * r.n ∨ r.X - (-r.T + -r.S) + (-r.d + -r.n) ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 0 1

private theorem fact138 {r : Register} (b0 : Yes r 1 false 2 5) :
    0 < r.Y - (-1 + r.M) + 2 * r.n ∨ r.X - (-r.T + -r.S) + (-r.d + -r.n) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact139 {r : Register} (b0 : Yes r 1 false 2 5) :
    r.X - (-r.T + -r.S) < 1 + (r.S + r.T) + r.n ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - (-1 + r.M) + (r.d + r.n) := by
  normalize_fact b0 3 4

private theorem fact140 {r : Register} (b0 : Frame r 1 true 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact141 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact142 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact143 {r : Register} (b0 : Frame r 1 true 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact144 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact145 {r : Register} (b0 : Yes r 1 true 0 0) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact146 {r : Register} (b0 : Yes r 1 true 0 5) :
    r.X - (-r.T + -r.S) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact147 {r : Register} (b0 : No r 1 true 0 4 2) :
    r.X + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact148 {r : Register} (b0 : Frame r 1 true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact149 {r : Register} (b0 : Yes r 1 true 0 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact150 {r : Register} (b0 : Yes r 1 true 0 5) :
    -4 ≤ r.Y - (-1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact151 {r : Register} (b0 : Frame r 1 true 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact152 {r : Register} (b0 : Frame r 1 true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact153 {r : Register} (b0 : No r 1 true 0 4 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact154 {r : Register} (b0 : No r 1 true 0 4 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact155 {r : Register} (b0 : Yes r 1 true 0 2) :
    0 ≤ r.X - 1 + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact156 {r : Register} (b0 : Yes r 1 true 0 2) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact157 {r : Register} (b0 : Frame r 1 true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact158 {r : Register} (b0 : Frame r 1 true 0) :
    2 * (r.S + r.T) < r.Y ∨ r.Y < 2 * (r.S + r.T) ∨ r.M + r.X ≤ 1 ∨ 1 ≤ r.X := by
  normalize_fact gap b0 4 1 0 (-1) 0

private theorem fact159 {r : Register} (b0 : No r 1 true 0 4 1) :
    2 * (r.S + r.T) - r.Y < 1 ∨ r.S + r.T < 1 - r.X := by
  normalize_fact b0 6

private theorem fact160 {r : Register} (b0 : Yes r 1 true 0 2) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact161 {r : Register} (b0 : Yes r 1 true 0 2) :
    r.Y ≤ 2 * r.S + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem fact162 {r : Register} (b0 : Yes r 1 true 0 2) :
    r.Y - 2 * r.T < 1 + 2 * r.S ∨ r.X ≤ r.T - r.M + 1 := by
  normalize_fact b0 1 4

private theorem fact163 {r : Register} (b0 : Yes r 1 true 0 5) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + (-1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact164 {r : Register} (b0 : Yes r 1 true 0 5) :
    r.X - (-r.T + -r.S) + r.n < 2 + (r.S + r.T) ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y - (-1 + r.M) + (-r.d - r.n) := by
  normalize_fact b0 3 3

private theorem fact165 {r : Register} (b0 : Yes r 1 true 0 5) :
    r.X - (-r.T + -r.S) + r.n < 1 + (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - (-1 + r.M) + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact166 {r : Register} (b0 : Frame r 1 true 0) :
    0 < r.X - 1 + (r.d + -r.n) ∨ r.X - 1 + (r.d + -r.n) < 0 ∨ r.Y - 2 * r.T + 2 * r.d ≤ 2 * r.S ∨ 2 * r.S + r.M ≤ r.Y - 2 * r.T + 2 * r.d := by
  normalize_fact gap b0 2 2 0 0 2

private theorem fact167 {r : Register} (b0 : No r 1 true 0 4 2) :
    r.X + (r.d + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + 2 * r.d := by
  normalize_fact b0 6

private theorem fact168 {r : Register} (b0 : No r 1 true 0 4 2) :
    r.X + (r.d + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y + 2 * r.d := by
  normalize_fact b0 7

private theorem fact169 {r : Register} (b0 : Yes r 1 true 0 5) :
    1 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ r.X - (-r.T + -r.S) + r.d ≤ r.S + r.T := by
  normalize_fact b0 0 6

private theorem fact170 {r : Register} (b0 : Frame r 1 true 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact171 {r : Register} (b0 : No r 1 true 0 4 3) :
    r.S + r.T ≤ 4 + (r.X + r.n) := by
  normalize_fact b0 0

private theorem fact172 {r : Register} (b0 : Yes r 1 true 0 3) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact173 {r : Register} (b0 : No r 1 true 0 6 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact174 {r : Register} (b0 : Frame r 1 true 0) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact175 {r : Register} (b0 : Frame r 1 true 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact176 {r : Register} (b0 : No r 1 true 0 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 1) := by
  normalize_fact b0 0

private theorem fact177 {r : Register} (b0 : No r 1 true 0 6 1) :
    2 * (r.S + r.T) < r.Y + 1 ∨ r.X - (-r.T + -r.S) < 1 := by
  normalize_fact b0 5

private theorem fact178 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact179 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.Y < 4 + 2 * (r.S + r.T) ∨ 4 * (r.S + r.T) + 1 ≤ r.X := by
  normalize_fact b0 1 1

private theorem fact180 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.Y < 3 + 2 * (r.S + r.T) ∨ 3 * (r.S + r.T) + 1 ≤ r.X := by
  normalize_fact b0 1 2

private theorem fact181 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.Y < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X := by
  normalize_fact b0 1 3

private theorem fact182 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.Y < 1 + 2 * (r.S + r.T) ∨ 1 - r.X + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact183 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.Y < 2 * (r.S + r.T) ∨ 1 ≤ r.X := by
  normalize_fact b0 1 5

private theorem fact184 {r : Register} (b0 : Yes r 1 true 0 4) :
    1 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ 2 * (r.S + r.T) := by
  normalize_fact b0 2 6

private theorem fact185 {r : Register} (b0 : Yes r 1 true 0 4) :
    r.X + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact186 {r : Register} (b0 : Yes r 1 true 0 5) :
    r.X - (-r.T + -r.S) + r.n < 4 + (r.S + r.T) ∨ 4 * (2 * (r.S + r.T)) + 1 ≤ r.Y - (-1 + r.M) + (-r.d - r.n) := by
  normalize_fact b0 3 1

private theorem fact187 {r : Register} (b0 : No r 1 true 0 6 2) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact188 {r : Register} (b0 : Yes r 1 true 0 4) :
    -4 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact189 {r : Register} (b0 : No r 1 true 0 6 3) :
    r.S + r.T < r.X - (-r.T + -r.S) + r.n ∨ r.Y + 1 + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact190 {r : Register} (b0 : Yes r 1 true 0 4) :
    -1 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact191 {r : Register} (b0 : Yes r 1 true 0 4) :
    0 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact192 {r : Register} (b0 : Yes r 1 true 0 5) :
    -4 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ r.X - (-r.T + -r.S) + r.d ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 0 1

private theorem fact193 {r : Register} (b0 : Frame r 1 true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact194 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact195 {r : Register} (b0 : Frame r 1 true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact196 {r : Register} (b0 : Frame r 1 true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact197 {r : Register} (b0 : Frame r 1 true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact198 {r : Register} (b0 : Frame r 1 true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact199 {r : Register} (b0 : Yes r 1 true 1 0) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact200 {r : Register} (b0 : Yes r 1 true 1 5) :
    r.X - (-r.T + -r.S) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact201 {r : Register} (b0 : No r 1 true 1 4 2) :
    r.X + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact202 {r : Register} (b0 : Frame r 1 true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact203 {r : Register} (b0 : Frame r 1 true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact204 {r : Register} (b0 : Yes r 1 true 1 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact205 {r : Register} (b0 : Yes r 1 true 1 5) :
    -4 ≤ r.Y - (-1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact206 {r : Register} (b0 : Frame r 1 true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact207 {r : Register} (b0 : No r 1 true 1 4 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact208 {r : Register} (b0 : Yes r 1 true 1 2) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact209 {r : Register} (b0 : Frame r 1 true 1) :
    2 * (r.S + r.T) < r.Y ∨ r.Y < 2 * (r.S + r.T) ∨ r.M + r.X ≤ 1 ∨ 1 ≤ r.X := by
  normalize_fact gap b0 4 1 0 (-1) 0

private theorem fact210 {r : Register} (b0 : No r 1 true 1 4 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact211 {r : Register} (b0 : No r 1 true 1 4 1) :
    2 * (r.S + r.T) - r.Y < 1 ∨ r.S + r.T < 1 - r.X := by
  normalize_fact b0 6

private theorem fact212 {r : Register} (b0 : Yes r 1 true 1 2) :
    r.Y - 2 * r.T < 1 + 2 * r.S ∨ r.X ≤ r.T - r.M + 1 := by
  normalize_fact b0 1 4

private theorem fact213 {r : Register} (b0 : Yes r 1 true 1 2) :
    0 ≤ r.X - 1 + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact214 {r : Register} (b0 : Yes r 1 true 1 2) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact215 {r : Register} (b0 : Yes r 1 true 1 5) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + (-1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact216 {r : Register} (b0 : Yes r 1 true 1 5) :
    r.X - (-r.T + -r.S) + r.n < 1 + (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - (-1 + r.M) + (-r.d - r.n) := by
  normalize_fact b0 3 4

private theorem fact217 {r : Register} (b0 : Frame r 1 true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact218 {r : Register} (b0 : Frame r 1 true 1) :
    0 < r.X - 1 + (r.d + -r.n) ∨ r.X - 1 + (r.d + -r.n) < 0 ∨ r.Y - 2 * r.T + 2 * r.d ≤ 2 * r.S ∨ 2 * r.S + r.M ≤ r.Y - 2 * r.T + 2 * r.d := by
  normalize_fact gap b0 2 2 0 0 2

private theorem fact219 {r : Register} (b0 : No r 1 true 1 4 2) :
    r.X + (r.d + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + 2 * r.d := by
  normalize_fact b0 6

private theorem fact220 {r : Register} (b0 : No r 1 true 1 4 2) :
    r.X + (r.d + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y + 2 * r.d := by
  normalize_fact b0 7

private theorem fact221 {r : Register} (b0 : Yes r 1 true 1 2) :
    r.Y ≤ 2 * r.S + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem fact222 {r : Register} (b0 : Yes r 1 true 1 5) :
    1 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ r.X - (-r.T + -r.S) + r.d ≤ r.S + r.T := by
  normalize_fact b0 0 6

private theorem fact223 {r : Register} (b0 : No r 1 true 1 4 3) :
    r.S + r.T ≤ 4 + (r.X + r.n) := by
  normalize_fact b0 0

private theorem fact224 {r : Register} (b0 : Yes r 1 true 1 3) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact225 {r : Register} (b0 : No r 1 true 1 6 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact226 {r : Register} (b0 : No r 1 true 1 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 1) := by
  normalize_fact b0 0

private theorem fact227 {r : Register} (b0 : No r 1 true 1 6 1) :
    2 * (r.S + r.T) < r.Y + 1 ∨ r.X - (-r.T + -r.S) < 1 := by
  normalize_fact b0 5

private theorem fact228 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact229 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.Y < 4 + 2 * (r.S + r.T) ∨ 4 * (r.S + r.T) + 1 ≤ r.X := by
  normalize_fact b0 1 1

private theorem fact230 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.Y < 3 + 2 * (r.S + r.T) ∨ 3 * (r.S + r.T) + 1 ≤ r.X := by
  normalize_fact b0 1 2

private theorem fact231 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.Y < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X := by
  normalize_fact b0 1 3

private theorem fact232 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.Y < 1 + 2 * (r.S + r.T) ∨ 1 - r.X + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact233 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.Y < 2 * (r.S + r.T) ∨ 1 ≤ r.X := by
  normalize_fact b0 1 5

private theorem fact234 {r : Register} (b0 : Yes r 1 true 1 4) :
    1 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ 2 * (r.S + r.T) := by
  normalize_fact b0 2 6

private theorem fact235 {r : Register} (b0 : Yes r 1 true 1 4) :
    r.X + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact236 {r : Register} (b0 : Yes r 1 true 1 5) :
    -4 ≤ r.X - (-r.T + -r.S) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact237 {r : Register} (b0 : Yes r 1 true 1 5) :
    r.X - (-r.T + -r.S) + r.n < 3 + (r.S + r.T) ∨ 3 * (2 * (r.S + r.T)) + 1 ≤ r.Y - (-1 + r.M) + (-r.d - r.n) := by
  normalize_fact b0 3 2

private theorem fact238 {r : Register} (b0 : Yes r 1 true 1 5) :
    r.X - (-r.T + -r.S) + r.n < 2 + (r.S + r.T) ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y - (-1 + r.M) + (-r.d - r.n) := by
  normalize_fact b0 3 3

private theorem fact239 {r : Register} (b0 : No r 1 true 1 6 2) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact240 {r : Register} (b0 : Yes r 1 true 1 4) :
    -4 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact241 {r : Register} (b0 : No r 1 true 1 6 3) :
    r.S + r.T < r.X - (-r.T + -r.S) + r.n ∨ r.Y + 1 + (-r.d - r.n) < 1 := by
  normalize_fact b0 5

private theorem fact242 {r : Register} (b0 : Yes r 1 true 1 4) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact243 {r : Register} (b0 : Yes r 1 true 1 4) :
    0 < r.X + (r.d + -r.n) ∨ r.Y + 2 * r.d ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact244 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact245 {r : Register} (b0 : Frame r 1 true 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact246 {r : Register} (b0 : Frame r 1 true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact247 {r : Register} (b0 : Frame r 1 true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact248 {r : Register} (b0 : Frame r 1 true 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact249 {r : Register} (b0 : Yes r 1 true 2 0) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact250 {r : Register} (b0 : Yes r 1 true 2 5) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact251 {r : Register} (b0 : No r 1 true 2 4 2) :
    r.X + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact252 {r : Register} (b0 : Frame r 1 true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact253 {r : Register} (b0 : Yes r 1 true 2 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact254 {r : Register} (b0 : Yes r 1 true 2 5) :
    -4 ≤ r.Y - (-1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact255 {r : Register} (b0 : No r 1 true 2 4 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact256 {r : Register} (b0 : Yes r 1 true 2 2) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact257 {r : Register} (b0 : Yes r 1 true 2 2) :
    0 ≤ r.X - 1 + r.n := by
  normalize_fact b0 2 0

private theorem fact258 {r : Register} (b0 : Frame r 1 true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact259 {r : Register} (b0 : Frame r 1 true 2) :
    2 * (r.S + r.T) < r.Y ∨ r.Y < 2 * (r.S + r.T) ∨ r.M + r.X ≤ 1 ∨ 1 ≤ r.X := by
  normalize_fact gap b0 4 1 0 (-1) 0

private theorem fact260 {r : Register} (b0 : No r 1 true 2 4 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact261 {r : Register} (b0 : No r 1 true 2 4 1) :
    2 * (r.S + r.T) - r.Y < 1 ∨ r.S + r.T < 1 - r.X := by
  normalize_fact b0 6

private theorem fact262 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.Y ≤ 2 * r.S + 4 + 2 * r.T := by
  normalize_fact b0 1 0

private theorem fact263 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.Y - 2 * r.T < 1 + 2 * r.S ∨ r.X ≤ r.T - r.M + 1 := by
  normalize_fact b0 1 4

private theorem fact264 {r : Register} (b0 : Yes r 1 true 2 2) :
    r.X - 1 + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact265 {r : Register} (b0 : Yes r 1 true 2 5) :
    r.Y ≤ 2 * (r.S + r.T) + 4 + (-1 + r.M) := by
  normalize_fact b0 1 0

private theorem fact266 {r : Register} (b0 : Yes r 1 true 2 5) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 1 + (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.Y - (-1 + r.M) + 2 * r.d := by
  normalize_fact b0 3 4

private theorem fact267 {r : Register} (b0 : No r 1 true 2 4 2) :
    r.X + r.n < 1 ∨ 2 * (r.S + r.T) < r.Y + (-r.d - r.n) := by
  normalize_fact b0 6

private theorem fact268 {r : Register} (b0 : No r 1 true 2 4 3) :
    r.S + r.T ≤ 4 + (r.X + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact269 {r : Register} (b0 : Yes r 1 true 2 3) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact270 {r : Register} (b0 : No r 1 true 2 6 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact271 {r : Register} (b0 : No r 1 true 2 6 1) :
    2 * (r.S + r.T) < r.Y + 1 ∨ r.X - (-r.T + -r.S) < 1 := by
  normalize_fact b0 5

private theorem fact272 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact273 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.Y < 4 + 2 * (r.S + r.T) ∨ 4 * (r.S + r.T) + 1 ≤ r.X := by
  normalize_fact b0 1 1

private theorem fact274 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.Y < 3 + 2 * (r.S + r.T) ∨ 3 * (r.S + r.T) + 1 ≤ r.X := by
  normalize_fact b0 1 2

private theorem fact275 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.Y < 2 + 2 * (r.S + r.T) ∨ 2 * (r.S + r.T) + 1 ≤ r.X := by
  normalize_fact b0 1 3

private theorem fact276 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.Y < 1 + 2 * (r.S + r.T) ∨ 1 - r.X + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact277 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.Y < 2 * (r.S + r.T) ∨ 1 ≤ r.X := by
  normalize_fact b0 1 5

private theorem fact278 {r : Register} (b0 : Yes r 1 true 2 4) :
    -1 < r.X + r.n ∨ r.Y + (-r.d - r.n) ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact279 {r : Register} (b0 : Yes r 1 true 2 4) :
    0 < r.X + r.n ∨ r.Y + (-r.d - r.n) ≤ 0 := by
  normalize_fact b0 2 5

private theorem fact280 {r : Register} (b0 : Yes r 1 true 2 4) :
    r.X + (r.d + -r.n) ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact281 {r : Register} (b0 : Yes r 1 true 2 5) :
    -4 ≤ r.X - (-r.T + -r.S) + r.n := by
  normalize_fact b0 2 0

private theorem fact282 {r : Register} (b0 : Yes r 1 true 2 5) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 4 + (r.S + r.T) ∨ 4 * (2 * (r.S + r.T)) + 1 ≤ r.Y - (-1 + r.M) + 2 * r.d := by
  normalize_fact b0 3 1

private theorem fact283 {r : Register} (b0 : Yes r 1 true 2 5) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 3 + (r.S + r.T) ∨ 3 * (2 * (r.S + r.T)) + 1 ≤ r.Y - (-1 + r.M) + 2 * r.d := by
  normalize_fact b0 3 2

private theorem fact284 {r : Register} (b0 : Yes r 1 true 2 5) :
    r.X - (-r.T + -r.S) + (r.d + -r.n) < 2 + (r.S + r.T) ∨ 2 * (2 * (r.S + r.T)) + 1 ≤ r.Y - (-1 + r.M) + 2 * r.d := by
  normalize_fact b0 3 3

private theorem fact285 {r : Register} (b0 : No r 1 true 2 6 2) :
    r.X - (-r.T + -r.S) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact286 {r : Register} (b0 : Yes r 1 true 2 4) :
    -4 ≤ r.X + r.n := by
  normalize_fact b0 2 0

private theorem fact287 {r : Register} (b0 : Frame r 1 true 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact288 {r : Register} (b0 : No r 1 true 2 6 3) :
    r.S + r.T < r.X - (-r.T + -r.S) + (r.d + -r.n) ∨ r.Y + 1 + 2 * r.d < 1 := by
  normalize_fact b0 5

private theorem fact289 {r : Register} (b0 : Yes r 1 true 2 4) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact290 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact291 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact292 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact293 {r : Register} (b0 : Frame r (-1) false 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact294 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact295 {r : Register} (b0 : Yes r (-1) false 0 0) :
    r.X ≤ r.S + r.n + (-r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact296 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.M - r.S + (r.S + r.T) ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact297 {r : Register} (b0 : No r (-1) false 0 4 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S) + -r.n) := by
  normalize_fact b0 0

private theorem fact298 {r : Register} (b0 : Frame r (-1) false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact299 {r : Register} (b0 : Yes r (-1) false 0 1) :
    r.Y + 2 * r.n ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact300 {r : Register} (b0 : Yes r (-1) false 0 5) :
    -4 ≤ r.Y - (-1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact301 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact302 {r : Register} (b0 : Frame r (-1) false 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact303 {r : Register} (b0 : No r (-1) false 0 4 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact304 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact305 {r : Register} (b0 : Frame r (-1) false 0) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact306 {r : Register} (b0 : Frame r (-1) false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact307 {r : Register} (b0 : No r (-1) false 0 4 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact308 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact309 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact310 {r : Register} (b0 : Frame r (-1) false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact311 {r : Register} (b0 : Frame r (-1) false 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact312 {r : Register} (b0 : No r (-1) false 0 4 1) :
    2 * (r.S + r.T) - (r.Y + 2 * r.n) < 1 ∨ r.S + r.T < r.X - (r.M - r.S) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact313 {r : Register} (b0 : Yes r (-1) false 0 2) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact314 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.Y - (-2 + 2 * r.T) + 2 * r.n < 1 + 2 * r.S ∨ r.n + r.d + (r.T + r.T + -1 - r.X) ≤ r.T - r.M := by
  normalize_fact b0 1 4

private theorem fact315 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact316 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.Y - (-1 + r.M) + 2 * r.n ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact317 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.M - r.S + (r.S + r.T) < 3 + r.X ∨ 3 * (2 * (r.S + r.T)) + (-1 + r.M) ≤ r.Y := by
  normalize_fact b0 2 2

private theorem fact318 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.M - r.S + (r.S + r.T) < 2 + r.X ∨ 2 * (2 * (r.S + r.T)) + (-1 + r.M) ≤ r.Y := by
  normalize_fact b0 2 3

private theorem fact319 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.M - r.S + (r.S + r.T) < 1 + r.X ∨ 2 * (r.S + r.T) + (-1 + r.M) ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact320 {r : Register} (b0 : No r (-1) false 0 4 2) :
    r.X ≤ 4 + (r.M - r.S) := by
  normalize_fact b0 0

private theorem fact321 {r : Register} (b0 : Yes r (-1) false 0 2) :
    r.Y - (-2 + 2 * r.T) + 2 * r.n ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem fact322 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M - r.T + r.n < r.X - (r.T + r.T + -1) ∨ r.X - (r.T + r.T + -1) < r.M - r.T + r.n ∨ r.Y - (-2 + 2 * r.T) + (r.d + r.n) ≤ 2 * r.S + 1 ∨ 2 * r.S + r.M ≤ r.Y - (-2 + 2 * r.T) + (r.d + r.n) - 1 := by
  normalize_fact gap b0 2 3 0 0 2

private theorem fact323 {r : Register} (b0 : No r (-1) false 0 4 3) :
    r.S + r.T - (r.X - (r.M - r.S) + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact324 {r : Register} (b0 : No r (-1) false 0 4 3) :
    r.S + r.T - (r.X - (r.M - r.S) + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact325 {r : Register} (b0 : Yes r (-1) false 0 5) :
    -4 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ r.M - r.S + (r.S + r.T) - r.X + 4 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact326 {r : Register} (b0 : Yes r (-1) false 0 5) :
    -3 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ r.M - r.S + (r.S + r.T) - r.X + 3 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact327 {r : Register} (b0 : Yes r (-1) false 0 5) :
    -2 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ r.M - r.S + (r.S + r.T) - r.X + 2 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact328 {r : Register} (b0 : Yes r (-1) false 0 5) :
    -1 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ -r.d + (r.M - r.S + (r.S + r.T) - r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact329 {r : Register} (b0 : Yes r (-1) false 0 5) :
    r.X ≤ r.S + r.T + 4 + r.n + (r.M - r.S + (r.S + r.T)) := by
  normalize_fact b0 3 0

private theorem fact330 {r : Register} (b0 : Yes r (-1) false 0 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact331 {r : Register} (b0 : No r (-1) false 0 6 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact332 {r : Register} (b0 : No r (-1) false 0 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 1 + 2 * r.n) := by
  normalize_fact b0 0

private theorem fact333 {r : Register} (b0 : No r (-1) false 0 6 1) :
    2 * (r.S + r.T) < r.Y + 1 + 2 * r.n ∨ 0 < r.X - (r.M - r.S + (r.S + r.T)) + (-r.d + -r.n) + 1 := by
  normalize_fact b0 5

private theorem fact334 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.Y + 2 * r.n ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact335 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.Y + 2 * r.n < 4 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + (-r.d + -r.n) + 1 ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 1 1

private theorem fact336 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.Y + 2 * r.n < 3 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + (-r.d + -r.n) + 1 ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 1 2

private theorem fact337 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.Y + 2 * r.n < 2 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + (-r.d + -r.n) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 1 3

private theorem fact338 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.Y + 2 * r.n < 1 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + (-r.d + -r.n) + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact339 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.Y + 2 * r.n < 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact340 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.M ≤ r.X + 4 + r.S := by
  normalize_fact b0 2 0

private theorem fact341 {r : Register} (b0 : Yes r (-1) false 0 4) :
    1 < r.S + r.T - (r.X - (r.M - r.S) + -r.n) ∨ r.Y + (r.d + r.n) + 1 ≤ 2 * (r.S + r.T) := by
  normalize_fact b0 3 6

private theorem fact342 {r : Register} (b0 : Frame r (-1) false 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact343 {r : Register} (b0 : No r (-1) false 0 6 2) :
    r.X < r.M - r.S + (r.S + r.T) ∨ r.Y < -1 := by
  normalize_fact b0 5

private theorem fact344 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.X - (r.M - r.S) < r.S + r.T + r.n ∨ r.Y + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact345 {r : Register} (b0 : No r (-1) false 0 6 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S + (r.S + r.T)) + -r.n) := by
  normalize_fact b0 0

private theorem fact346 {r : Register} (b0 : Yes r (-1) false 0 4) :
    r.X ≤ r.S + r.T + 4 + r.n + (r.M - r.S) := by
  normalize_fact b0 3 0

private theorem fact347 {r : Register} (b0 : Frame r (-1) false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact348 {r : Register} (b0 : Frame r (-1) false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact349 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact350 {r : Register} (b0 : Frame r (-1) false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact351 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact352 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact353 {r : Register} (b0 : Yes r (-1) false 1 0) :
    r.X ≤ r.S + r.n + (-r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact354 {r : Register} (b0 : Yes r (-1) false 1 5) :
    r.M - r.S + (r.S + r.T) ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact355 {r : Register} (b0 : Frame r (-1) false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact356 {r : Register} (b0 : No r (-1) false 1 4 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S) + -r.n) := by
  normalize_fact b0 0

private theorem fact357 {r : Register} (b0 : Frame r (-1) false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact358 {r : Register} (b0 : Yes r (-1) false 1 1) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact359 {r : Register} (b0 : Yes r (-1) false 1 5) :
    -4 ≤ r.Y - (-1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact360 {r : Register} (b0 : No r (-1) false 1 4 0) :
    r.Y + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact361 {r : Register} (b0 : Yes r (-1) false 1 2) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact362 {r : Register} (b0 : Frame r (-1) false 1) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact363 {r : Register} (b0 : Frame r (-1) false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact364 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact365 {r : Register} (b0 : Frame r (-1) false 1) :
    r.M - r.T + r.n < r.X - (r.T + r.T + -1) ∨ r.X - (r.T + r.T + -1) < r.M - r.T + r.n ∨ r.Y - (-2 + 2 * r.T) + (r.d + r.n) ≤ 2 * r.S + 1 ∨ 2 * r.S + r.M ≤ r.Y - (-2 + 2 * r.T) + (r.d + r.n) - 1 := by
  normalize_fact gap b0 2 3 0 0 2

private theorem fact366 {r : Register} (b0 : Frame r (-1) false 1) :
    2 * (r.S + r.T) < 1 + (r.Y + (r.d - r.n)) ∨ r.Y + (r.d - r.n) - 2 * (r.S + r.T) < -1 ∨ r.X - (r.M - r.S) + r.d + 1 ≤ r.S + r.T ∨ r.S + r.M ≤ r.X - (r.M - r.S) + r.d + 1 - r.T := by
  normalize_fact gap b0 4 1 (-1) 0 1

private theorem fact367 {r : Register} (b0 : No r (-1) false 1 4 1) :
    2 * (r.S + r.T) - (r.Y + (r.d - r.n)) < 2 ∨ 2 * (r.S + r.T) < r.X - (r.M - r.S) + r.d + 1 := by
  normalize_fact b0 7

private theorem fact368 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem fact369 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 2 + 2 * r.S ∨ r.T + r.T + -1 - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 1 3

private theorem fact370 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact371 {r : Register} (b0 : Yes r (-1) false 1 2) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact372 {r : Register} (b0 : Yes r (-1) false 1 5) :
    r.M - r.S + (r.S + r.T) < 3 + r.X ∨ 3 * (2 * (r.S + r.T)) + (-1 + r.M) ≤ r.Y := by
  normalize_fact b0 2 2

private theorem fact373 {r : Register} (b0 : Yes r (-1) false 1 5) :
    r.M - r.S + (r.S + r.T) < 2 + r.X ∨ 2 * (2 * (r.S + r.T)) + (-1 + r.M) ≤ r.Y := by
  normalize_fact b0 2 3

private theorem fact374 {r : Register} (b0 : Yes r (-1) false 1 5) :
    r.M - r.S + (r.S + r.T) < 1 + r.X ∨ 2 * (r.S + r.T) + (-1 + r.M) ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact375 {r : Register} (b0 : No r (-1) false 1 4 2) :
    r.X ≤ 4 + (r.M - r.S) := by
  normalize_fact b0 0

private theorem fact376 {r : Register} (b0 : No r (-1) false 1 4 3) :
    r.S + r.T - (r.X - (r.M - r.S) + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact377 {r : Register} (b0 : No r (-1) false 1 4 3) :
    r.S + r.T - (r.X - (r.M - r.S) + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact378 {r : Register} (b0 : Yes r (-1) false 1 5) :
    0 < r.Y - (-1 + r.M) + 2 * r.n ∨ r.n + r.d + (r.M - r.S + (r.S + r.T) - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact379 {r : Register} (b0 : Yes r (-1) false 1 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact380 {r : Register} (b0 : No r (-1) false 1 6 0) :
    r.Y + 1 + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact381 {r : Register} (b0 : No r (-1) false 1 6 1) :
    2 * (r.S + r.T) - (r.Y + 1 + (r.d - r.n)) < 1 ∨ r.S + r.T < r.X - (r.M - r.S + (r.S + r.T)) + r.d + 1 := by
  normalize_fact b0 6

private theorem fact382 {r : Register} (b0 : Yes r (-1) false 1 4) :
    -4 ≤ r.Y + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact383 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.Y + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact384 {r : Register} (b0 : Yes r (-1) false 1 4) :
    1 < 2 * (r.S + r.T) - (r.Y + (r.d - r.n)) ∨ r.X - (r.M - r.S) + r.d + 1 ≤ r.S + r.T := by
  normalize_fact b0 1 6

private theorem fact385 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.X - (r.M - r.S) < r.S + r.T + r.n ∨ r.Y + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact386 {r : Register} (b0 : No r (-1) false 1 6 2) :
    r.X < r.M - r.S + (r.S + r.T) ∨ r.Y < -1 := by
  normalize_fact b0 5

private theorem fact387 {r : Register} (b0 : No r (-1) false 1 6 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S + (r.S + r.T)) + -r.n) := by
  normalize_fact b0 0

private theorem fact388 {r : Register} (b0 : Yes r (-1) false 1 4) :
    r.X ≤ r.S + r.T + 4 + r.n + (r.M - r.S) := by
  normalize_fact b0 3 0

private theorem fact389 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact390 {r : Register} (b0 : Frame r (-1) false 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact391 {r : Register} (b0 : Frame r (-1) false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact392 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact393 {r : Register} (b0 : Frame r (-1) false 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact394 {r : Register} (b0 : Yes r (-1) false 2 0) :
    r.X ≤ r.S + r.n + (-r.S + r.M) := by
  normalize_fact b0 3 0

private theorem fact395 {r : Register} (b0 : Yes r (-1) false 2 5) :
    r.M - r.S + (r.S + r.T) ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact396 {r : Register} (b0 : No r (-1) false 2 4 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S) + -r.n) := by
  normalize_fact b0 0

private theorem fact397 {r : Register} (b0 : Frame r (-1) false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact398 {r : Register} (b0 : Yes r (-1) false 2 1) :
    r.Y + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact399 {r : Register} (b0 : Yes r (-1) false 2 5) :
    -4 ≤ r.Y - (-1 + r.M) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact400 {r : Register} (b0 : No r (-1) false 2 4 0) :
    r.Y + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact401 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact402 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.X ≤ r.M - r.T + r.n + (r.T + r.T + -1) := by
  normalize_fact b0 3 0

private theorem fact403 {r : Register} (b0 : Frame r (-1) false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact404 {r : Register} (b0 : Frame r (-1) false 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact405 {r : Register} (b0 : Frame r (-1) false 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact406 {r : Register} (b0 : Frame r (-1) false 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact407 {r : Register} (b0 : Frame r (-1) false 2) :
    2 * (r.S + r.T) < 1 + (r.Y + (r.d - r.n)) ∨ r.Y + (r.d - r.n) - 2 * (r.S + r.T) < -1 ∨ r.X - (r.M - r.S) + r.d + 1 ≤ r.S + r.T ∨ r.S + r.M ≤ r.X - (r.M - r.S) + r.d + 1 - r.T := by
  normalize_fact gap b0 4 1 (-1) 0 1

private theorem fact408 {r : Register} (b0 : No r (-1) false 2 4 1) :
    2 * (r.S + r.T) - (r.Y + (r.d - r.n)) < 2 ∨ 2 * (r.S + r.T) < r.X - (r.M - r.S) + r.d + 1 := by
  normalize_fact b0 7

private theorem fact409 {r : Register} (b0 : Yes r (-1) false 2 2) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact410 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) ≤ 2 * r.S + 4 := by
  normalize_fact b0 1 0

private theorem fact411 {r : Register} (b0 : Yes r (-1) false 2 2) :
    r.Y - (-2 + 2 * r.T) + (r.d - r.n) < 2 + 2 * r.S ∨ r.T + r.T + -1 - r.X + 2 * (r.M - r.T) ≤ r.d := by
  normalize_fact b0 1 3

private theorem fact412 {r : Register} (b0 : Yes r (-1) false 2 5) :
    r.M - r.S + (r.S + r.T) < 1 + r.X ∨ 2 * (r.S + r.T) + (-1 + r.M) ≤ r.Y := by
  normalize_fact b0 2 4

private theorem fact413 {r : Register} (b0 : No r (-1) false 2 4 2) :
    r.X ≤ 4 + (r.M - r.S) := by
  normalize_fact b0 0

private theorem fact414 {r : Register} (b0 : Frame r (-1) false 2) :
    r.M - r.T + r.n < r.X - (r.T + r.T + -1) ∨ r.X - (r.T + r.T + -1) < r.M - r.T + r.n ∨ r.Y - (-2 + 2 * r.T) + (r.d + r.n) ≤ 2 * r.S + 1 ∨ 2 * r.S + r.M ≤ r.Y - (-2 + 2 * r.T) + (r.d + r.n) - 1 := by
  normalize_fact gap b0 2 3 0 0 2

private theorem fact415 {r : Register} (b0 : No r (-1) false 2 4 3) :
    r.S + r.T - (r.X - (r.M - r.S) + -r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 6

private theorem fact416 {r : Register} (b0 : No r (-1) false 2 4 3) :
    r.S + r.T - (r.X - (r.M - r.S) + -r.n) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y + (r.d + r.n) + 1 := by
  normalize_fact b0 7

private theorem fact417 {r : Register} (b0 : Yes r (-1) false 2 5) :
    r.Y - (-1 + r.M) + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact418 {r : Register} (b0 : Yes r (-1) false 2 3) :
    r.X ≤ r.M - r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact419 {r : Register} (b0 : No r (-1) false 2 6 0) :
    r.Y + 1 + 2 * r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact420 {r : Register} (b0 : No r (-1) false 2 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 1 + (r.d - r.n)) := by
  normalize_fact b0 0

private theorem fact421 {r : Register} (b0 : No r (-1) false 2 6 1) :
    2 * (r.S + r.T) - (r.Y + 1 + (r.d - r.n)) < 1 ∨ r.S + r.T < r.X - (r.M - r.S + (r.S + r.T)) + r.d + 1 := by
  normalize_fact b0 6

private theorem fact422 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.Y + (r.d - r.n) ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact423 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.Y + (r.d - r.n) < 4 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + r.d + 1 ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 1 1

private theorem fact424 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.Y + (r.d - r.n) < 3 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + r.d + 1 ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 1 2

private theorem fact425 {r : Register} (b0 : Yes r (-1) false 2 4) :
    1 < 2 * (r.S + r.T) - (r.Y + (r.d - r.n)) ∨ r.X - (r.M - r.S) + r.d + 1 ≤ r.S + r.T := by
  normalize_fact b0 1 6

private theorem fact426 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.M ≤ r.X + 4 + r.S := by
  normalize_fact b0 2 0

private theorem fact427 {r : Register} (b0 : Yes r (-1) false 2 4) :
    1 < r.S + r.T - (r.X - (r.M - r.S) + -r.n) ∨ r.Y + (r.d + r.n) + 1 ≤ 2 * (r.S + r.T) := by
  normalize_fact b0 3 6

private theorem fact428 {r : Register} (b0 : Yes r (-1) false 2 5) :
    r.M - r.S + (r.S + r.T) < 4 + r.X ∨ 4 * (2 * (r.S + r.T)) + (-1 + r.M) ≤ r.Y := by
  normalize_fact b0 2 1

private theorem fact429 {r : Register} (b0 : No r (-1) false 2 6 2) :
    r.X < r.M - r.S + (r.S + r.T) ∨ r.Y < -1 := by
  normalize_fact b0 5

private theorem fact430 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.X - (r.M - r.S) < r.S + r.T + r.n ∨ r.Y + (r.d + r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact431 {r : Register} (b0 : Yes r (-1) false 2 5) :
    0 < r.Y - (-1 + r.M) + 2 * r.n ∨ r.n + r.d + (r.M - r.S + (r.S + r.T) - r.X) ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact432 {r : Register} (b0 : No r (-1) false 2 6 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S + (r.S + r.T)) + -r.n) := by
  normalize_fact b0 0

private theorem fact433 {r : Register} (b0 : Yes r (-1) false 2 4) :
    r.X ≤ r.S + r.T + 4 + r.n + (r.M - r.S) := by
  normalize_fact b0 3 0

private theorem fact434 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact435 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact436 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact437 {r : Register} (b0 : Frame r (-1) true 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact438 {r : Register} (b0 : Frame r (-1) true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact439 {r : Register} (b0 : Yes r (-1) true 0 0) :
    r.X - (-r.S + r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact440 {r : Register} (b0 : Yes r (-1) true 0 5) :
    -4 ≤ r.X - (r.M - r.S + (r.S + r.T)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact441 {r : Register} (b0 : No r (-1) true 0 4 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S) + r.n) := by
  normalize_fact b0 0

private theorem fact442 {r : Register} (b0 : Frame r (-1) true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact443 {r : Register} (b0 : Yes r (-1) true 0 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact444 {r : Register} (b0 : Yes r (-1) true 0 5) :
    -4 ≤ r.Y - (-1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact445 {r : Register} (b0 : Frame r (-1) true 0) :
    r.M ≤ r.S := by
  normalize_fact b0.regular.run

private theorem fact446 {r : Register} (b0 : Frame r (-1) true 0) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact447 {r : Register} (b0 : No r (-1) true 0 4 1) :
    2 * (r.S + r.T) ≤ 4 + r.Y := by
  normalize_fact b0 0

private theorem fact448 {r : Register} (b0 : No r (-1) true 0 4 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact449 {r : Register} (b0 : Yes r (-1) true 0 2) :
    0 ≤ r.X - (r.T + r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact450 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.X - (r.T + r.T + -1) + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact451 {r : Register} (b0 : Frame r (-1) true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact452 {r : Register} (b0 : No r (-1) true 0 4 1) :
    2 * (r.S + r.T) - r.Y < 1 ∨ r.S + r.T < r.X - (r.M - r.S) + 1 := by
  normalize_fact b0 6

private theorem fact453 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.Y - (-2 + 2 * r.T) < 1 + 2 * r.S ∨ r.T + r.T ≤ r.T - r.M + r.X + 1 := by
  normalize_fact b0 1 4

private theorem fact454 {r : Register} (b0 : Frame r (-1) true 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact455 {r : Register} (b0 : No r (-1) true 0 4 2) :
    r.X - (r.M - r.S) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact456 {r : Register} (b0 : Yes r (-1) true 0 2) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact457 {r : Register} (b0 : Yes r (-1) true 0 2) :
    r.Y ≤ 2 * r.S + 4 + (-2 + 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact458 {r : Register} (b0 : No r (-1) true 0 4 3) :
    r.S + r.T - (r.X - (r.M - r.S) + r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact459 {r : Register} (b0 : Yes r (-1) true 0 3) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact460 {r : Register} (b0 : No r (-1) true 0 6 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact461 {r : Register} (b0 : No r (-1) true 0 6 1) :
    2 * (r.S + r.T) < r.Y + 1 ∨ 0 < r.X - (r.M - r.S + (r.S + r.T)) + 1 := by
  normalize_fact b0 5

private theorem fact462 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact463 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.Y < 4 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 1 1

private theorem fact464 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.Y < 3 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 1 2

private theorem fact465 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.Y < 2 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 1 3

private theorem fact466 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.Y < 1 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact467 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.Y < 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact468 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -4 ≤ r.X - (r.M - r.S) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact469 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.X - (r.M - r.S) + r.n < 1 + (r.S + r.T) ∨ r.Y + (-r.d + -r.n) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 3 4

private theorem fact470 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.X - (r.M - r.S) + r.n < r.S + r.T ∨ r.Y + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact471 {r : Register} (b0 : Yes r (-1) true 0 5) :
    r.X - (r.M - r.S + (r.S + r.T)) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact472 {r : Register} (b0 : No r (-1) true 0 6 2) :
    r.X - (r.M - r.S + (r.S + r.T)) + (r.d + -r.n) < 0 ∨ 2 * r.d + r.Y < -1 := by
  normalize_fact b0 5

private theorem fact473 {r : Register} (b0 : Yes r (-1) true 0 4) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact474 {r : Register} (b0 : Yes r (-1) true 0 5) :
    -1 < r.X - (r.M - r.S + (r.S + r.T)) + (r.d + -r.n) ∨ -1 + r.M - r.Y + 2 * (r.S + r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact475 {r : Register} (b0 : No r (-1) true 0 6 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S + (r.S + r.T)) + r.n) := by
  normalize_fact b0 0

private theorem fact476 {r : Register} (b0 : Yes r (-1) true 0 4) :
    r.X - (r.M - r.S) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact477 {r : Register} (b0 : Frame r (-1) true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact478 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact479 {r : Register} (b0 : Frame r (-1) true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact480 {r : Register} (b0 : Frame r (-1) true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact481 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact482 {r : Register} (b0 : Frame r (-1) true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact483 {r : Register} (b0 : Yes r (-1) true 1 0) :
    r.X - (-r.S + r.M) + r.n ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact484 {r : Register} (b0 : Yes r (-1) true 1 5) :
    -4 ≤ r.X - (r.M - r.S + (r.S + r.T)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact485 {r : Register} (b0 : No r (-1) true 1 4 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S) + r.n) := by
  normalize_fact b0 0

private theorem fact486 {r : Register} (b0 : Frame r (-1) true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact487 {r : Register} (b0 : Frame r (-1) true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact488 {r : Register} (b0 : Yes r (-1) true 1 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact489 {r : Register} (b0 : Yes r (-1) true 1 5) :
    -4 ≤ r.Y - (-1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact490 {r : Register} (b0 : No r (-1) true 1 4 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact491 {r : Register} (b0 : Yes r (-1) true 1 2) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact492 {r : Register} (b0 : Frame r (-1) true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact493 {r : Register} (b0 : No r (-1) true 1 4 1) :
    2 * (r.S + r.T) - r.Y < 1 ∨ r.S + r.T < r.X - (r.M - r.S) + 1 := by
  normalize_fact b0 6

private theorem fact494 {r : Register} (b0 : Yes r (-1) true 1 2) :
    r.Y - (-2 + 2 * r.T) < 1 + 2 * r.S ∨ r.T + r.T ≤ r.T - r.M + r.X + 1 := by
  normalize_fact b0 1 4

private theorem fact495 {r : Register} (b0 : Yes r (-1) true 1 2) :
    0 ≤ r.X - (r.T + r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact496 {r : Register} (b0 : Yes r (-1) true 1 2) :
    r.X - (r.T + r.T + -1) + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact497 {r : Register} (b0 : Yes r (-1) true 1 5) :
    -1 < r.X - (r.M - r.S + (r.S + r.T)) + (r.d + -r.n) ∨ -1 + r.M - r.Y + 2 * (r.S + r.T) ≤ 2 * r.d := by
  normalize_fact b0 2 4

private theorem fact498 {r : Register} (b0 : No r (-1) true 1 4 2) :
    r.X - (r.M - r.S) + (r.d + -r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact499 {r : Register} (b0 : Yes r (-1) true 1 2) :
    r.Y ≤ 2 * r.S + 4 + (-2 + 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact500 {r : Register} (b0 : No r (-1) true 1 4 3) :
    r.S + r.T - (r.X - (r.M - r.S) + r.n) < 1 ∨ 2 * (r.S + r.T) < r.Y + (-r.d + -r.n) + 1 := by
  normalize_fact b0 6

private theorem fact501 {r : Register} (b0 : Yes r (-1) true 1 3) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact502 {r : Register} (b0 : No r (-1) true 1 6 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact503 {r : Register} (b0 : Frame r (-1) true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact504 {r : Register} (b0 : No r (-1) true 1 6 1) :
    2 * (r.S + r.T) < r.Y + 1 ∨ 0 < r.X - (r.M - r.S + (r.S + r.T)) + 1 := by
  normalize_fact b0 5

private theorem fact505 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact506 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.Y < 4 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 1 1

private theorem fact507 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.Y < 3 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 1 2

private theorem fact508 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.Y < 2 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 1 3

private theorem fact509 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.Y < 1 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact510 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.Y < 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact511 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -4 ≤ r.X - (r.M - r.S) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact512 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.X - (r.M - r.S) + r.n < r.S + r.T ∨ r.Y + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact513 {r : Register} (b0 : Yes r (-1) true 1 5) :
    -2 < r.X - (r.M - r.S + (r.S + r.T)) + (r.d + -r.n) ∨ -1 + r.M - r.Y + 2 * (2 * (r.S + r.T)) ≤ 2 * r.d := by
  normalize_fact b0 2 3

private theorem fact514 {r : Register} (b0 : No r (-1) true 1 6 2) :
    r.X - (r.M - r.S + (r.S + r.T)) + (r.d + -r.n) < 0 ∨ 2 * r.d + r.Y < -1 := by
  normalize_fact b0 5

private theorem fact515 {r : Register} (b0 : Yes r (-1) true 1 4) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact516 {r : Register} (b0 : No r (-1) true 1 6 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S + (r.S + r.T)) + r.n) := by
  normalize_fact b0 0

private theorem fact517 {r : Register} (b0 : Yes r (-1) true 1 4) :
    r.X - (r.M - r.S) + r.n ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact518 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact519 {r : Register} (b0 : Frame r (-1) true 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact520 {r : Register} (b0 : Frame r (-1) true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact521 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact522 {r : Register} (b0 : Frame r (-1) true 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact523 {r : Register} (b0 : Yes r (-1) true 2 0) :
    r.X - (-r.S + r.M) + (r.d + -r.n) ≤ r.S := by
  normalize_fact b0 3 0

private theorem fact524 {r : Register} (b0 : Yes r (-1) true 2 5) :
    -4 ≤ r.X - (r.M - r.S + (r.S + r.T)) + r.n := by
  normalize_fact b0 2 0

private theorem fact525 {r : Register} (b0 : No r (-1) true 2 4 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S) + (r.d + -r.n)) := by
  normalize_fact b0 0

private theorem fact526 {r : Register} (b0 : Frame r (-1) true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact527 {r : Register} (b0 : Yes r (-1) true 2 1) :
    r.Y ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact528 {r : Register} (b0 : Yes r (-1) true 2 5) :
    -4 ≤ r.Y - (-1 + r.M) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact529 {r : Register} (b0 : No r (-1) true 2 4 0) :
    r.Y + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact530 {r : Register} (b0 : Yes r (-1) true 2 2) :
    -4 ≤ r.Y - (-2 + 2 * r.T) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact531 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.X - (r.T + r.T + -1) + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact532 {r : Register} (b0 : Frame r (-1) true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact533 {r : Register} (b0 : No r (-1) true 2 4 1) :
    2 * (r.S + r.T) - r.Y < 1 ∨ r.S + r.T < r.X - (r.M - r.S) + 1 := by
  normalize_fact b0 6

private theorem fact534 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.Y - (-2 + 2 * r.T) < 1 + 2 * r.S ∨ r.T + r.T ≤ r.T - r.M + r.X + 1 := by
  normalize_fact b0 1 4

private theorem fact535 {r : Register} (b0 : No r (-1) true 2 4 2) :
    r.X - (r.M - r.S) + r.n ≤ 4 := by
  normalize_fact b0 0

private theorem fact536 {r : Register} (b0 : Yes r (-1) true 2 2) :
    r.Y ≤ 2 * r.S + 4 + (-2 + 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact537 {r : Register} (b0 : Frame r (-1) true 2) :
    r.M - r.T < r.X - (r.T + r.T + -1) + (r.d + -r.n) ∨ r.X - (r.T + r.T + -1) + (r.d + -r.n) < r.M - r.T ∨ r.Y - (-2 + 2 * r.T) + 2 * r.d ≤ 2 * r.S + 1 ∨ 2 * r.S + r.M ≤ r.Y - (-2 + 2 * r.T) + 2 * r.d - 1 := by
  normalize_fact gap b0 2 3 0 0 2

private theorem fact538 {r : Register} (b0 : No r (-1) true 2 4 3) :
    r.S + r.T - (r.X - (r.M - r.S) + (r.d + -r.n)) < 1 ∨ 2 * (r.S + r.T) < r.Y + 2 * r.d + 1 := by
  normalize_fact b0 6

private theorem fact539 {r : Register} (b0 : No r (-1) true 2 4 3) :
    r.S + r.T - (r.X - (r.M - r.S) + (r.d + -r.n)) < 2 ∨ 2 * (2 * (r.S + r.T)) < r.Y + 2 * r.d + 1 := by
  normalize_fact b0 7

private theorem fact540 {r : Register} (b0 : Yes r (-1) true 2 2) :
    0 ≤ r.X - (r.T + r.T + -1) + r.n := by
  normalize_fact b0 2 0

private theorem fact541 {r : Register} (b0 : Yes r (-1) true 2 5) :
    -4 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ r.M - r.S + (r.S + r.T) - r.X + 4 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 1

private theorem fact542 {r : Register} (b0 : Yes r (-1) true 2 5) :
    -3 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ r.M - r.S + (r.S + r.T) - r.X + 3 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 2

private theorem fact543 {r : Register} (b0 : Yes r (-1) true 2 5) :
    -2 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ r.M - r.S + (r.S + r.T) - r.X + 2 * (r.S + r.T) ≤ r.d := by
  normalize_fact b0 0 3

private theorem fact544 {r : Register} (b0 : Yes r (-1) true 2 3) :
    r.X - r.T + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact545 {r : Register} (b0 : No r (-1) true 2 6 0) :
    r.Y + 1 + (r.d - r.n) ≤ 4 := by
  normalize_fact b0 0

private theorem fact546 {r : Register} (b0 : Frame r (-1) true 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact547 {r : Register} (b0 : Frame r (-1) true 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact548 {r : Register} (b0 : No r (-1) true 2 6 1) :
    2 * (r.S + r.T) ≤ 4 + (r.Y + 1) := by
  normalize_fact b0 0

private theorem fact549 {r : Register} (b0 : No r (-1) true 2 6 1) :
    2 * (r.S + r.T) < r.Y + 1 ∨ 0 < r.X - (r.M - r.S + (r.S + r.T)) + 1 := by
  normalize_fact b0 5

private theorem fact550 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.Y ≤ 2 * (r.S + r.T) + 4 := by
  normalize_fact b0 1 0

private theorem fact551 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.Y < 4 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 ≤ -(4 * (r.S + r.T)) := by
  normalize_fact b0 1 1

private theorem fact552 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.Y < 3 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 ≤ -(3 * (r.S + r.T)) := by
  normalize_fact b0 1 2

private theorem fact553 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.Y < 2 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 1 3

private theorem fact554 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.Y < 1 + 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 + r.S ≤ -r.T := by
  normalize_fact b0 1 4

private theorem fact555 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.Y < 2 * (r.S + r.T) ∨ r.X - (r.M - r.S) + 1 ≤ 0 := by
  normalize_fact b0 1 5

private theorem fact556 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -4 ≤ r.X - (r.M - r.S) + r.n := by
  normalize_fact b0 2 0

private theorem fact557 {r : Register} (b0 : Yes r (-1) true 2 4) :
    1 < r.S + r.T - (r.X - (r.M - r.S) + (r.d + -r.n)) ∨ r.Y + 2 * r.d + 1 ≤ 2 * (r.S + r.T) := by
  normalize_fact b0 3 6

private theorem fact558 {r : Register} (b0 : No r (-1) true 2 6 2) :
    r.X - (r.M - r.S + (r.S + r.T)) + r.n < 0 ∨ 0 < r.n + r.d + (-1 + -r.Y) := by
  normalize_fact b0 5

private theorem fact559 {r : Register} (b0 : Yes r (-1) true 2 4) :
    -4 ≤ r.Y + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact560 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.X - (r.M - r.S) + (r.d + -r.n) ≤ r.S + r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact561 {r : Register} (b0 : Yes r (-1) true 2 4) :
    r.X - (r.M - r.S) + (r.d + -r.n) < r.S + r.T ∨ r.Y + 2 * r.d + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact562 {r : Register} (b0 : Yes r (-1) true 2 5) :
    -1 < r.Y - (-1 + r.M) + (r.d - r.n) ∨ -r.d + (r.M - r.S + (r.S + r.T) - r.X) + r.S ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact563 {r : Register} (b0 : Yes r (-1) true 2 5) :
    -4 < r.X - (r.M - r.S + (r.S + r.T)) + r.n ∨ r.n + r.d + (-1 + r.M - r.Y) ≤ -(4 * (2 * (r.S + r.T))) := by
  normalize_fact b0 2 1

private theorem fact564 {r : Register} (b0 : Yes r (-1) true 2 5) :
    -1 < r.X - (r.M - r.S + (r.S + r.T)) + r.n ∨ r.n + r.d + (-1 + r.M - r.Y) ≤ -(2 * (r.S + r.T)) := by
  normalize_fact b0 2 4

private theorem fact565 {r : Register} (b0 : No r (-1) true 2 6 3) :
    r.S + r.T ≤ 4 + (r.X - (r.M - r.S + (r.S + r.T)) + (r.d + -r.n)) := by
  normalize_fact b0 0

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
private theorem cell_p00_0_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (n : No r 1 false 0 4 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact7 n; have f6 := fact5 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_0_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 0) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact5 q; have f6 := fact6 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact8 h; have f4 := fact4 h
  have f5 := fact9 q; have f6 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (n : No r 1 false 0 4 1) : False := by
  have f0 := fact11 h; have f1 := fact12 h; have f2 := fact13 n; have f3 := fact9 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact8 h; have f4 := fact4 h
  have f5 := fact9 q; have f6 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_1_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 1) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact2 h; have f2 := fact3 h; have f3 := fact8 h; have f4 := fact4 h
  have f5 := fact9 q; have f6 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 0) : False := by
  have f0 := fact14 h; have f1 := fact15 h; have f2 := fact1 h; have f3 := fact16 h
  have f4 := fact3 h; have f5 := fact8 h; have f6 := fact4 h; have f7 := fact17 n
  have f8 := fact18 q; have f9 := fact10 p; have f10 := fact6 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 1) : False := by
  have f0 := fact14 h; have f1 := fact0 h; have f2 := fact1 h; have f3 := fact2 h
  have f4 := fact19 h; have f5 := fact16 h; have f6 := fact3 h; have f7 := fact8 h
  have f8 := fact4 h; have f9 := fact20 h; have f10 := fact21 h; have f11 := fact22 n
  have f12 := fact23 q; have f13 := fact24 q; have f14 := fact18 q; have f15 := fact25 q
  have f16 := fact10 p; have f17 := fact26 p; have f18 := fact27 p; have f19 := fact28 p
  have f20 := fact29 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 2) : False := by
  have f0 := fact14 h; have f1 := fact15 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact30 h; have f5 := fact19 h; have f6 := fact3 h; have f7 := fact8 h
  have f8 := fact4 h; have f9 := fact20 h; have f10 := fact31 n; have f11 := fact24 q
  have f12 := fact18 q; have f13 := fact25 q; have f14 := fact32 p; have f15 := fact6 p
  have f16 := fact28 p; have f17 := fact29 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_2_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 2) (p : Yes r 1 false 0 5) (n : No r 1 false 0 4 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact33 n; have f6 := fact23 q; have f7 := fact34 q; have f8 := fact6 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_0 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact35 q; have f6 := fact6 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact35 q; have f6 := fact6 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (n : No r 1 false 0 4 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact7 n; have f6 := fact35 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_3_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 3) (p : Yes r 1 false 0 5) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact4 h
  have f5 := fact35 q; have f6 := fact6 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_4_0 {r : Register} (h : Frame r 1 false 0) (p : Yes r 1 false 0 5) (n : No r 1 false 0 6 0) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact8 h
  have f5 := fact4 h; have f6 := fact36 n; have f7 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_4_1 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 4) (p : Yes r 1 false 0 5) (n : No r 1 false 0 6 1) : False := by
  have f0 := fact14 h; have f1 := fact15 h; have f2 := fact0 h; have f3 := fact1 h
  have f4 := fact2 h; have f5 := fact16 h; have f6 := fact3 h; have f7 := fact8 h
  have f8 := fact4 h; have f9 := fact37 n; have f10 := fact38 n; have f11 := fact39 q
  have f12 := fact40 q; have f13 := fact41 q; have f14 := fact42 q; have f15 := fact43 q
  have f16 := fact44 q; have f17 := fact10 p; have f18 := fact26 p; have f19 := fact6 p
  have f20 := fact29 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_4_2 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 4) (p : Yes r 1 false 0 5) (n : No r 1 false 0 6 2) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact8 h
  have f5 := fact4 h; have f6 := fact45 n; have f7 := fact40 q; have f8 := fact46 q
  have f9 := fact10 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p00_4_3 {r : Register} (h : Frame r 1 false 0) (q : Yes r 1 false 0 4) (p : Yes r 1 false 0 5) (n : No r 1 false 0 6 3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 h; have f3 := fact3 h; have f4 := fact8 h
  have f5 := fact4 h; have f6 := fact47 n; have f7 := fact39 q; have f8 := fact40 q
  have f9 := fact29 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_p00 {r : Register} (h : Frame r 1 false 0) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true i.val).contains r false 0) (h5 : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 5).contains r false 0) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p00_0_0 h q p
    · exact cell_p00_0_1 h q p
    · exact cell_p00_0_2 h q n
    · exact cell_p00_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p00_1_0 h q p
    · exact cell_p00_1_1 h q n
    · exact cell_p00_1_2 h q p
    · exact cell_p00_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p00_2_0 h q p n
    · exact cell_p00_2_1 h q p n
    · exact cell_p00_2_2 h q p n
    · exact cell_p00_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p00_3_0 h q p
    · exact cell_p00_3_1 h q p
    · exact cell_p00_3_2 h q n
    · exact cell_p00_3_3 h q p

private theorem std_p00 {r : Register} (h : Frame r 1 false 0)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r false 0) (h5 : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 5).contains r false 0) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 6).contains r false 0 := by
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
  have f0 := fact48 h; have f1 := fact49 h; have f2 := fact50 h; have f3 := fact51 h
  have f4 := fact52 h; have f5 := fact53 h; have f6 := fact54 q; have f7 := fact55 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact48 h; have f1 := fact49 h; have f2 := fact50 h; have f3 := fact51 h
  have f4 := fact52 h; have f5 := fact53 h; have f6 := fact54 q; have f7 := fact55 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (n : No r 1 false 1 4 2) : False := by
  have f0 := fact49 h; have f1 := fact50 h; have f2 := fact51 h; have f3 := fact56 h
  have f4 := fact52 h; have f5 := fact53 h; have f6 := fact57 n; have f7 := fact54 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_0_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 0) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact48 h; have f1 := fact49 h; have f2 := fact50 h; have f3 := fact51 h
  have f4 := fact52 h; have f5 := fact53 h; have f6 := fact54 q; have f7 := fact55 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact48 h; have f1 := fact49 h; have f2 := fact50 h; have f3 := fact52 h
  have f4 := fact53 h; have f5 := fact58 h; have f6 := fact59 q; have f7 := fact60 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact48 h; have f1 := fact49 h; have f2 := fact50 h; have f3 := fact52 h
  have f4 := fact53 h; have f5 := fact58 h; have f6 := fact59 q; have f7 := fact60 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact48 h; have f1 := fact49 h; have f2 := fact50 h; have f3 := fact52 h
  have f4 := fact53 h; have f5 := fact58 h; have f6 := fact59 q; have f7 := fact60 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_1_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 1) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact48 h; have f1 := fact49 h; have f2 := fact50 h; have f3 := fact52 h
  have f4 := fact53 h; have f5 := fact58 h; have f6 := fact59 q; have f7 := fact60 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (n : No r 1 false 1 4 0) : False := by
  have f0 := fact61 h; have f1 := fact49 h; have f2 := fact50 h; have f3 := fact51 h
  have f4 := fact52 h; have f5 := fact53 h; have f6 := fact62 n; have f7 := fact63 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 1) : False := by
  have f0 := fact48 h; have f1 := fact64 h; have f2 := fact61 h; have f3 := fact49 h
  have f4 := fact50 h; have f5 := fact51 h; have f6 := fact56 h; have f7 := fact52 h
  have f8 := fact53 h; have f9 := fact65 n; have f10 := fact63 q; have f11 := fact66 q
  have f12 := fact67 q; have f13 := fact68 q; have f14 := fact69 q; have f15 := fact60 p
  have f16 := fact70 p; have f17 := fact71 p; have f18 := fact72 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 2) : False := by
  have f0 := fact64 h; have f1 := fact61 h; have f2 := fact49 h; have f3 := fact50 h
  have f4 := fact51 h; have f5 := fact52 h; have f6 := fact53 h; have f7 := fact73 n
  have f8 := fact63 q; have f9 := fact67 q; have f10 := fact68 q; have f11 := fact69 q
  have f12 := fact74 p; have f13 := fact71 p; have f14 := fact72 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_2_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 2) (p : Yes r 1 false 1 5) (n : No r 1 false 1 4 3) : False := by
  have f0 := fact48 h; have f1 := fact49 h; have f2 := fact50 h; have f3 := fact51 h
  have f4 := fact56 h; have f5 := fact52 h; have f6 := fact53 h; have f7 := fact58 h
  have f8 := fact75 n; have f9 := fact66 q; have f10 := fact60 p; have f11 := fact55 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_0 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact48 h; have f1 := fact49 h; have f2 := fact50 h; have f3 := fact51 h
  have f4 := fact52 h; have f5 := fact53 h; have f6 := fact76 q; have f7 := fact55 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact48 h; have f1 := fact49 h; have f2 := fact50 h; have f3 := fact51 h
  have f4 := fact52 h; have f5 := fact53 h; have f6 := fact76 q; have f7 := fact55 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (n : No r 1 false 1 4 2) : False := by
  have f0 := fact49 h; have f1 := fact50 h; have f2 := fact51 h; have f3 := fact56 h
  have f4 := fact52 h; have f5 := fact53 h; have f6 := fact57 n; have f7 := fact76 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_3_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 3) (p : Yes r 1 false 1 5) : False := by
  have f0 := fact48 h; have f1 := fact49 h; have f2 := fact50 h; have f3 := fact51 h
  have f4 := fact52 h; have f5 := fact53 h; have f6 := fact76 q; have f7 := fact55 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_4_0 {r : Register} (h : Frame r 1 false 1) (p : Yes r 1 false 1 5) (n : No r 1 false 1 6 0) : False := by
  have f0 := fact49 h; have f1 := fact50 h; have f2 := fact51 h; have f3 := fact56 h
  have f4 := fact52 h; have f5 := fact53 h; have f6 := fact58 h; have f7 := fact77 n
  have f8 := fact60 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_4_1 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 4) (p : Yes r 1 false 1 5) (n : No r 1 false 1 6 1) : False := by
  have f0 := fact48 h; have f1 := fact61 h; have f2 := fact49 h; have f3 := fact50 h
  have f4 := fact51 h; have f5 := fact56 h; have f6 := fact52 h; have f7 := fact53 h
  have f8 := fact58 h; have f9 := fact78 n; have f10 := fact79 q; have f11 := fact80 q
  have f12 := fact81 q; have f13 := fact82 q; have f14 := fact83 q; have f15 := fact84 q
  have f16 := fact85 q; have f17 := fact86 q; have f18 := fact60 p; have f19 := fact55 p
  have f20 := fact71 p; have f21 := fact72 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_4_2 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 4) (p : Yes r 1 false 1 5) (n : No r 1 false 1 6 2) : False := by
  have f0 := fact48 h; have f1 := fact49 h; have f2 := fact50 h; have f3 := fact51 h
  have f4 := fact56 h; have f5 := fact52 h; have f6 := fact53 h; have f7 := fact58 h
  have f8 := fact87 n; have f9 := fact80 q; have f10 := fact88 q; have f11 := fact60 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p01_4_3 {r : Register} (h : Frame r 1 false 1) (q : Yes r 1 false 1 4) (p : Yes r 1 false 1 5) (n : No r 1 false 1 6 3) : False := by
  have f0 := fact89 h; have f1 := fact48 h; have f2 := fact64 h; have f3 := fact61 h
  have f4 := fact49 h; have f5 := fact50 h; have f6 := fact51 h; have f7 := fact56 h
  have f8 := fact52 h; have f9 := fact53 h; have f10 := fact58 h; have f11 := fact90 h
  have f12 := fact91 n; have f13 := fact79 q; have f14 := fact80 q; have f15 := fact81 q
  have f16 := fact82 q; have f17 := fact83 q; have f18 := fact84 q; have f19 := fact85 q
  have f20 := fact86 q; have f21 := fact60 p; have f22 := fact92 p; have f23 := fact93 p
  have f24 := fact94 p; have f25 := fact95 p; have f26 := fact74 p; have f27 := fact96 p
  have f28 := fact55 p; have f29 := fact72 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28 f29
  close_case

private theorem case_p01 {r : Register} (h : Frame r 1 false 1) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true i.val).contains r false 1) (h5 : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 5).contains r false 1) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p01_0_0 h q p
    · exact cell_p01_0_1 h q p
    · exact cell_p01_0_2 h q n
    · exact cell_p01_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p01_1_0 h q p
    · exact cell_p01_1_1 h q p
    · exact cell_p01_1_2 h q p
    · exact cell_p01_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p01_2_0 h q n
    · exact cell_p01_2_1 h q p n
    · exact cell_p01_2_2 h q p n
    · exact cell_p01_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p01_3_0 h q p
    · exact cell_p01_3_1 h q p
    · exact cell_p01_3_2 h q n
    · exact cell_p01_3_3 h q p

private theorem std_p01 {r : Register} (h : Frame r 1 false 1)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r false 1) (h5 : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 5).contains r false 1) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 6).contains r false 1 := by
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
  have f0 := fact97 h; have f1 := fact98 h; have f2 := fact99 h; have f3 := fact100 h
  have f4 := fact101 h; have f5 := fact102 q; have f6 := fact103 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact97 h; have f1 := fact98 h; have f2 := fact99 h; have f3 := fact100 h
  have f4 := fact101 h; have f5 := fact102 q; have f6 := fact103 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (n : No r 1 false 2 4 2) : False := by
  have f0 := fact97 h; have f1 := fact98 h; have f2 := fact99 h; have f3 := fact100 h
  have f4 := fact101 h; have f5 := fact104 n; have f6 := fact102 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_0_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 0) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact97 h; have f1 := fact98 h; have f2 := fact99 h; have f3 := fact100 h
  have f4 := fact101 h; have f5 := fact102 q; have f6 := fact103 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact97 h; have f1 := fact98 h; have f2 := fact100 h; have f3 := fact101 h
  have f4 := fact105 h; have f5 := fact106 q; have f6 := fact107 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact97 h; have f1 := fact98 h; have f2 := fact100 h; have f3 := fact101 h
  have f4 := fact105 h; have f5 := fact106 q; have f6 := fact107 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact97 h; have f1 := fact98 h; have f2 := fact100 h; have f3 := fact101 h
  have f4 := fact105 h; have f5 := fact106 q; have f6 := fact107 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_1_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 1) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact97 h; have f1 := fact98 h; have f2 := fact100 h; have f3 := fact101 h
  have f4 := fact105 h; have f5 := fact106 q; have f6 := fact107 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 0) : False := by
  have f0 := fact97 h; have f1 := fact98 h; have f2 := fact99 h; have f3 := fact100 h
  have f4 := fact101 h; have f5 := fact108 n; have f6 := fact109 q; have f7 := fact110 q
  have f8 := fact107 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (n : No r 1 false 2 4 1) : False := by
  have f0 := fact111 h; have f1 := fact112 h; have f2 := fact113 h; have f3 := fact100 h
  have f4 := fact114 h; have f5 := fact115 n; have f6 := fact116 q; have f7 := fact109 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (n : No r 1 false 2 4 2) : False := by
  have f0 := fact111 h; have f1 := fact113 h; have f2 := fact117 n; have f3 := fact116 q
  have f4 := fact109 q; clear * - f0 f1 f2 f3 f4
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_2_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 2) (p : Yes r 1 false 2 5) (n : No r 1 false 2 4 3) : False := by
  have f0 := fact97 h; have f1 := fact98 h; have f2 := fact99 h; have f3 := fact100 h
  have f4 := fact101 h; have f5 := fact118 n; have f6 := fact119 q; have f7 := fact120 q
  have f8 := fact103 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_0 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact97 h; have f1 := fact98 h; have f2 := fact99 h; have f3 := fact100 h
  have f4 := fact101 h; have f5 := fact121 q; have f6 := fact103 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact97 h; have f1 := fact98 h; have f2 := fact99 h; have f3 := fact100 h
  have f4 := fact101 h; have f5 := fact121 q; have f6 := fact103 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (n : No r 1 false 2 4 2) : False := by
  have f0 := fact97 h; have f1 := fact98 h; have f2 := fact99 h; have f3 := fact100 h
  have f4 := fact101 h; have f5 := fact104 n; have f6 := fact121 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_3_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 3) (p : Yes r 1 false 2 5) : False := by
  have f0 := fact97 h; have f1 := fact98 h; have f2 := fact99 h; have f3 := fact100 h
  have f4 := fact101 h; have f5 := fact121 q; have f6 := fact103 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_4_0 {r : Register} (h : Frame r 1 false 2) (p : Yes r 1 false 2 5) (n : No r 1 false 2 6 0) : False := by
  have f0 := fact97 h; have f1 := fact98 h; have f2 := fact99 h; have f3 := fact100 h
  have f4 := fact101 h; have f5 := fact105 h; have f6 := fact122 n; have f7 := fact107 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_4_1 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 4) (p : Yes r 1 false 2 5) (n : No r 1 false 2 6 1) : False := by
  have f0 := fact97 h; have f1 := fact98 h; have f2 := fact99 h; have f3 := fact100 h
  have f4 := fact101 h; have f5 := fact105 h; have f6 := fact123 n; have f7 := fact124 q
  have f8 := fact125 q; have f9 := fact126 q; have f10 := fact127 q; have f11 := fact128 q
  have f12 := fact129 q; have f13 := fact130 q; have f14 := fact107 p; have f15 := fact131 p
  have f16 := fact103 p; have f17 := fact132 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_4_2 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 4) (p : Yes r 1 false 2 5) (n : No r 1 false 2 6 2) : False := by
  have f0 := fact97 h; have f1 := fact98 h; have f2 := fact99 h; have f3 := fact100 h
  have f4 := fact101 h; have f5 := fact105 h; have f6 := fact133 n; have f7 := fact124 q
  have f8 := fact134 q; have f9 := fact107 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p02_4_3 {r : Register} (h : Frame r 1 false 2) (q : Yes r 1 false 2 4) (p : Yes r 1 false 2 5) (n : No r 1 false 2 6 3) : False := by
  have f0 := fact111 h; have f1 := fact97 h; have f2 := fact98 h; have f3 := fact99 h
  have f4 := fact100 h; have f5 := fact101 h; have f6 := fact105 h; have f7 := fact135 h
  have f8 := fact136 n; have f9 := fact124 q; have f10 := fact125 q; have f11 := fact126 q
  have f12 := fact127 q; have f13 := fact128 q; have f14 := fact129 q; have f15 := fact130 q
  have f16 := fact107 p; have f17 := fact137 p; have f18 := fact138 p; have f19 := fact131 p
  have f20 := fact103 p; have f21 := fact139 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  close_case

private theorem case_p02 {r : Register} (h : Frame r 1 false 2) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true i.val).contains r false 2) (h5 : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 5).contains r false 2) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p02_0_0 h q p
    · exact cell_p02_0_1 h q p
    · exact cell_p02_0_2 h q n
    · exact cell_p02_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p02_1_0 h q p
    · exact cell_p02_1_1 h q p
    · exact cell_p02_1_2 h q p
    · exact cell_p02_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p02_2_0 h q p n
    · exact cell_p02_2_1 h q n
    · exact cell_p02_2_2 h q n
    · exact cell_p02_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p02_3_0 h q p
    · exact cell_p02_3_1 h q p
    · exact cell_p02_3_2 h q n
    · exact cell_p02_3_3 h q p

private theorem std_p02 {r : Register} (h : Frame r 1 false 2)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r false 2) (h5 : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 5).contains r false 2) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 6).contains r false 2 := by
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
  have f0 := fact140 h; have f1 := fact141 h; have f2 := fact142 h; have f3 := fact143 h
  have f4 := fact144 h; have f5 := fact145 q; have f6 := fact146 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact140 h; have f1 := fact141 h; have f2 := fact142 h; have f3 := fact143 h
  have f4 := fact144 h; have f5 := fact145 q; have f6 := fact146 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (n : No r 1 true 0 4 2) : False := by
  have f0 := fact140 h; have f1 := fact141 h; have f2 := fact142 h; have f3 := fact143 h
  have f4 := fact144 h; have f5 := fact147 n; have f6 := fact145 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_0_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 0) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact140 h; have f1 := fact141 h; have f2 := fact142 h; have f3 := fact143 h
  have f4 := fact144 h; have f5 := fact145 q; have f6 := fact146 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact140 h; have f1 := fact142 h; have f2 := fact143 h; have f3 := fact148 h
  have f4 := fact144 h; have f5 := fact149 q; have f6 := fact150 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (n : No r 1 true 0 4 1) : False := by
  have f0 := fact151 h; have f1 := fact152 h; have f2 := fact153 n; have f3 := fact149 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact140 h; have f1 := fact142 h; have f2 := fact143 h; have f3 := fact148 h
  have f4 := fact144 h; have f5 := fact149 q; have f6 := fact150 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_1_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 1) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact140 h; have f1 := fact142 h; have f2 := fact143 h; have f3 := fact148 h
  have f4 := fact144 h; have f5 := fact149 q; have f6 := fact150 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 0) : False := by
  have f0 := fact140 h; have f1 := fact141 h; have f2 := fact142 h; have f3 := fact143 h
  have f4 := fact144 h; have f5 := fact154 n; have f6 := fact155 q; have f7 := fact156 q
  have f8 := fact150 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 1) : False := by
  have f0 := fact141 h; have f1 := fact142 h; have f2 := fact157 h; have f3 := fact148 h
  have f4 := fact144 h; have f5 := fact152 h; have f6 := fact158 h; have f7 := fact153 n
  have f8 := fact159 n; have f9 := fact160 q; have f10 := fact161 q; have f11 := fact162 q
  have f12 := fact155 q; have f13 := fact156 q; have f14 := fact150 p; have f15 := fact163 p
  have f16 := fact146 p; have f17 := fact164 p; have f18 := fact165 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 2) : False := by
  have f0 := fact140 h; have f1 := fact141 h; have f2 := fact142 h; have f3 := fact143 h
  have f4 := fact148 h; have f5 := fact144 h; have f6 := fact166 h; have f7 := fact167 n
  have f8 := fact168 n; have f9 := fact161 q; have f10 := fact162 q; have f11 := fact155 q
  have f12 := fact156 q; have f13 := fact169 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_2_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 2) (p : Yes r 1 true 0 5) (n : No r 1 true 0 4 3) : False := by
  have f0 := fact140 h; have f1 := fact141 h; have f2 := fact142 h; have f3 := fact170 h
  have f4 := fact143 h; have f5 := fact144 h; have f6 := fact171 n; have f7 := fact160 q
  have f8 := fact161 q; have f9 := fact146 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_0 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact140 h; have f1 := fact141 h; have f2 := fact142 h; have f3 := fact143 h
  have f4 := fact144 h; have f5 := fact172 q; have f6 := fact146 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact140 h; have f1 := fact141 h; have f2 := fact142 h; have f3 := fact143 h
  have f4 := fact144 h; have f5 := fact172 q; have f6 := fact146 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (n : No r 1 true 0 4 2) : False := by
  have f0 := fact140 h; have f1 := fact141 h; have f2 := fact142 h; have f3 := fact143 h
  have f4 := fact144 h; have f5 := fact147 n; have f6 := fact172 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_3_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 3) (p : Yes r 1 true 0 5) : False := by
  have f0 := fact140 h; have f1 := fact141 h; have f2 := fact142 h; have f3 := fact143 h
  have f4 := fact144 h; have f5 := fact172 q; have f6 := fact146 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_4_0 {r : Register} (h : Frame r 1 true 0) (p : Yes r 1 true 0 5) (n : No r 1 true 0 6 0) : False := by
  have f0 := fact140 h; have f1 := fact141 h; have f2 := fact142 h; have f3 := fact143 h
  have f4 := fact148 h; have f5 := fact144 h; have f6 := fact173 n; have f7 := fact150 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_4_1 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 4) (p : Yes r 1 true 0 5) (n : No r 1 true 0 6 1) : False := by
  have f0 := fact140 h; have f1 := fact141 h; have f2 := fact174 h; have f3 := fact142 h
  have f4 := fact175 h; have f5 := fact143 h; have f6 := fact148 h; have f7 := fact144 h
  have f8 := fact176 n; have f9 := fact177 n; have f10 := fact178 q; have f11 := fact179 q
  have f12 := fact180 q; have f13 := fact181 q; have f14 := fact182 q; have f15 := fact183 q
  have f16 := fact184 q; have f17 := fact185 q; have f18 := fact150 p; have f19 := fact146 p
  have f20 := fact186 p; have f21 := fact165 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_4_2 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 4) (p : Yes r 1 true 0 5) (n : No r 1 true 0 6 2) : False := by
  have f0 := fact140 h; have f1 := fact141 h; have f2 := fact142 h; have f3 := fact143 h
  have f4 := fact148 h; have f5 := fact144 h; have f6 := fact187 n; have f7 := fact178 q
  have f8 := fact188 q; have f9 := fact150 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p10_4_3 {r : Register} (h : Frame r 1 true 0) (q : Yes r 1 true 0 4) (p : Yes r 1 true 0 5) (n : No r 1 true 0 6 3) : False := by
  have f0 := fact140 h; have f1 := fact141 h; have f2 := fact142 h; have f3 := fact157 h
  have f4 := fact143 h; have f5 := fact148 h; have f6 := fact144 h; have f7 := fact152 h
  have f8 := fact189 n; have f9 := fact178 q; have f10 := fact179 q; have f11 := fact180 q
  have f12 := fact181 q; have f13 := fact182 q; have f14 := fact190 q; have f15 := fact191 q
  have f16 := fact185 q; have f17 := fact150 p; have f18 := fact192 p; have f19 := fact169 p
  have f20 := fact146 p; have f21 := fact186 p; have f22 := fact165 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  close_case

private theorem case_p10 {r : Register} (h : Frame r 1 true 0) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true i.val).contains r true 0) (h5 : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 5).contains r true 0) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p10_0_0 h q p
    · exact cell_p10_0_1 h q p
    · exact cell_p10_0_2 h q n
    · exact cell_p10_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p10_1_0 h q p
    · exact cell_p10_1_1 h q n
    · exact cell_p10_1_2 h q p
    · exact cell_p10_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p10_2_0 h q p n
    · exact cell_p10_2_1 h q p n
    · exact cell_p10_2_2 h q p n
    · exact cell_p10_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p10_3_0 h q p
    · exact cell_p10_3_1 h q p
    · exact cell_p10_3_2 h q n
    · exact cell_p10_3_3 h q p

private theorem std_p10 {r : Register} (h : Frame r 1 true 0)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r true 0) (h5 : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 5).contains r true 0) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 6).contains r true 0 := by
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
  have f0 := fact193 h; have f1 := fact194 h; have f2 := fact195 h; have f3 := fact196 h
  have f4 := fact197 h; have f5 := fact198 h; have f6 := fact199 q; have f7 := fact200 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact193 h; have f1 := fact194 h; have f2 := fact195 h; have f3 := fact196 h
  have f4 := fact197 h; have f5 := fact198 h; have f6 := fact199 q; have f7 := fact200 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (n : No r 1 true 1 4 2) : False := by
  have f0 := fact193 h; have f1 := fact194 h; have f2 := fact195 h; have f3 := fact196 h
  have f4 := fact197 h; have f5 := fact198 h; have f6 := fact201 n; have f7 := fact199 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_0_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 0) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact193 h; have f1 := fact194 h; have f2 := fact195 h; have f3 := fact196 h
  have f4 := fact197 h; have f5 := fact198 h; have f6 := fact199 q; have f7 := fact200 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact202 h; have f1 := fact193 h; have f2 := fact194 h; have f3 := fact196 h
  have f4 := fact197 h; have f5 := fact198 h; have f6 := fact203 h; have f7 := fact204 q
  have f8 := fact205 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact202 h; have f1 := fact193 h; have f2 := fact194 h; have f3 := fact196 h
  have f4 := fact197 h; have f5 := fact198 h; have f6 := fact203 h; have f7 := fact204 q
  have f8 := fact205 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact202 h; have f1 := fact193 h; have f2 := fact194 h; have f3 := fact196 h
  have f4 := fact197 h; have f5 := fact198 h; have f6 := fact203 h; have f7 := fact204 q
  have f8 := fact205 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_1_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 1) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact202 h; have f1 := fact193 h; have f2 := fact194 h; have f3 := fact196 h
  have f4 := fact197 h; have f5 := fact198 h; have f6 := fact203 h; have f7 := fact204 q
  have f8 := fact205 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (n : No r 1 true 1 4 0) : False := by
  have f0 := fact206 h; have f1 := fact193 h; have f2 := fact194 h; have f3 := fact195 h
  have f4 := fact197 h; have f5 := fact198 h; have f6 := fact207 n; have f7 := fact208 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 1) : False := by
  have f0 := fact202 h; have f1 := fact193 h; have f2 := fact194 h; have f3 := fact195 h
  have f4 := fact196 h; have f5 := fact197 h; have f6 := fact198 h; have f7 := fact203 h
  have f8 := fact209 h; have f9 := fact210 n; have f10 := fact211 n; have f11 := fact208 q
  have f12 := fact212 q; have f13 := fact213 q; have f14 := fact214 q; have f15 := fact215 p
  have f16 := fact216 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 2) : False := by
  have f0 := fact206 h; have f1 := fact193 h; have f2 := fact194 h; have f3 := fact195 h
  have f4 := fact197 h; have f5 := fact198 h; have f6 := fact203 h; have f7 := fact217 h
  have f8 := fact218 h; have f9 := fact219 n; have f10 := fact220 n; have f11 := fact221 q
  have f12 := fact212 q; have f13 := fact213 q; have f14 := fact214 q; have f15 := fact222 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_2_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 2) (p : Yes r 1 true 1 5) (n : No r 1 true 1 4 3) : False := by
  have f0 := fact202 h; have f1 := fact193 h; have f2 := fact194 h; have f3 := fact195 h
  have f4 := fact196 h; have f5 := fact197 h; have f6 := fact198 h; have f7 := fact203 h
  have f8 := fact223 n; have f9 := fact221 q; have f10 := fact205 p; have f11 := fact200 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_0 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact193 h; have f1 := fact194 h; have f2 := fact195 h; have f3 := fact196 h
  have f4 := fact197 h; have f5 := fact198 h; have f6 := fact224 q; have f7 := fact200 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact193 h; have f1 := fact194 h; have f2 := fact195 h; have f3 := fact196 h
  have f4 := fact197 h; have f5 := fact198 h; have f6 := fact224 q; have f7 := fact200 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (n : No r 1 true 1 4 2) : False := by
  have f0 := fact193 h; have f1 := fact194 h; have f2 := fact195 h; have f3 := fact196 h
  have f4 := fact197 h; have f5 := fact198 h; have f6 := fact201 n; have f7 := fact224 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_3_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 3) (p : Yes r 1 true 1 5) : False := by
  have f0 := fact193 h; have f1 := fact194 h; have f2 := fact195 h; have f3 := fact196 h
  have f4 := fact197 h; have f5 := fact198 h; have f6 := fact224 q; have f7 := fact200 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_4_0 {r : Register} (h : Frame r 1 true 1) (p : Yes r 1 true 1 5) (n : No r 1 true 1 6 0) : False := by
  have f0 := fact193 h; have f1 := fact194 h; have f2 := fact195 h; have f3 := fact196 h
  have f4 := fact197 h; have f5 := fact198 h; have f6 := fact203 h; have f7 := fact225 n
  have f8 := fact205 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_4_1 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 4) (p : Yes r 1 true 1 5) (n : No r 1 true 1 6 1) : False := by
  have f0 := fact202 h; have f1 := fact206 h; have f2 := fact193 h; have f3 := fact194 h
  have f4 := fact195 h; have f5 := fact196 h; have f6 := fact197 h; have f7 := fact198 h
  have f8 := fact203 h; have f9 := fact226 n; have f10 := fact227 n; have f11 := fact228 q
  have f12 := fact229 q; have f13 := fact230 q; have f14 := fact231 q; have f15 := fact232 q
  have f16 := fact233 q; have f17 := fact234 q; have f18 := fact235 q; have f19 := fact205 p
  have f20 := fact215 p; have f21 := fact236 p; have f22 := fact200 p; have f23 := fact237 p
  have f24 := fact238 p; have f25 := fact216 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_4_2 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 4) (p : Yes r 1 true 1 5) (n : No r 1 true 1 6 2) : False := by
  have f0 := fact202 h; have f1 := fact193 h; have f2 := fact194 h; have f3 := fact195 h
  have f4 := fact196 h; have f5 := fact197 h; have f6 := fact198 h; have f7 := fact203 h
  have f8 := fact239 n; have f9 := fact228 q; have f10 := fact240 q; have f11 := fact205 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p11_4_3 {r : Register} (h : Frame r 1 true 1) (q : Yes r 1 true 1 4) (p : Yes r 1 true 1 5) (n : No r 1 true 1 6 3) : False := by
  have f0 := fact202 h; have f1 := fact206 h; have f2 := fact193 h; have f3 := fact194 h
  have f4 := fact195 h; have f5 := fact196 h; have f6 := fact197 h; have f7 := fact198 h
  have f8 := fact203 h; have f9 := fact241 n; have f10 := fact242 q; have f11 := fact228 q
  have f12 := fact243 q; have f13 := fact222 p; have f14 := fact216 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  close_case

private theorem case_p11 {r : Register} (h : Frame r 1 true 1) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true i.val).contains r true 1) (h5 : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 5).contains r true 1) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p11_0_0 h q p
    · exact cell_p11_0_1 h q p
    · exact cell_p11_0_2 h q n
    · exact cell_p11_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p11_1_0 h q p
    · exact cell_p11_1_1 h q p
    · exact cell_p11_1_2 h q p
    · exact cell_p11_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p11_2_0 h q n
    · exact cell_p11_2_1 h q p n
    · exact cell_p11_2_2 h q p n
    · exact cell_p11_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p11_3_0 h q p
    · exact cell_p11_3_1 h q p
    · exact cell_p11_3_2 h q n
    · exact cell_p11_3_3 h q p

private theorem std_p11 {r : Register} (h : Frame r 1 true 1)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r true 1) (h5 : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 5).contains r true 1) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 6).contains r true 1 := by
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
  have f0 := fact244 h; have f1 := fact245 h; have f2 := fact246 h; have f3 := fact247 h
  have f4 := fact248 h; have f5 := fact249 q; have f6 := fact250 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact244 h; have f1 := fact245 h; have f2 := fact246 h; have f3 := fact247 h
  have f4 := fact248 h; have f5 := fact249 q; have f6 := fact250 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (n : No r 1 true 2 4 2) : False := by
  have f0 := fact244 h; have f1 := fact245 h; have f2 := fact246 h; have f3 := fact247 h
  have f4 := fact248 h; have f5 := fact251 n; have f6 := fact249 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_0_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 0) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact244 h; have f1 := fact245 h; have f2 := fact246 h; have f3 := fact247 h
  have f4 := fact248 h; have f5 := fact249 q; have f6 := fact250 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact244 h; have f1 := fact245 h; have f2 := fact247 h; have f3 := fact248 h
  have f4 := fact252 h; have f5 := fact253 q; have f6 := fact254 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact244 h; have f1 := fact245 h; have f2 := fact247 h; have f3 := fact248 h
  have f4 := fact252 h; have f5 := fact253 q; have f6 := fact254 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact244 h; have f1 := fact245 h; have f2 := fact247 h; have f3 := fact248 h
  have f4 := fact252 h; have f5 := fact253 q; have f6 := fact254 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_1_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 1) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact244 h; have f1 := fact245 h; have f2 := fact247 h; have f3 := fact248 h
  have f4 := fact252 h; have f5 := fact253 q; have f6 := fact254 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 0) : False := by
  have f0 := fact244 h; have f1 := fact246 h; have f2 := fact247 h; have f3 := fact255 n
  have f4 := fact256 q; have f5 := fact257 q; have f6 := fact250 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 1) : False := by
  have f0 := fact258 h; have f1 := fact244 h; have f2 := fact246 h; have f3 := fact247 h
  have f4 := fact252 h; have f5 := fact259 h; have f6 := fact260 n; have f7 := fact261 n
  have f8 := fact256 q; have f9 := fact262 q; have f10 := fact263 q; have f11 := fact257 q
  have f12 := fact264 q; have f13 := fact265 p; have f14 := fact250 p; have f15 := fact266 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (n : No r 1 true 2 4 2) : False := by
  have f0 := fact244 h; have f1 := fact245 h; have f2 := fact247 h; have f3 := fact248 h
  have f4 := fact267 n; have f5 := fact262 q; have f6 := fact257 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_2_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 2) (p : Yes r 1 true 2 5) (n : No r 1 true 2 4 3) : False := by
  have f0 := fact244 h; have f1 := fact245 h; have f2 := fact246 h; have f3 := fact247 h
  have f4 := fact248 h; have f5 := fact268 n; have f6 := fact256 q; have f7 := fact262 q
  have f8 := fact250 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_0 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact244 h; have f1 := fact245 h; have f2 := fact246 h; have f3 := fact247 h
  have f4 := fact248 h; have f5 := fact269 q; have f6 := fact250 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact244 h; have f1 := fact245 h; have f2 := fact246 h; have f3 := fact247 h
  have f4 := fact248 h; have f5 := fact269 q; have f6 := fact250 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (n : No r 1 true 2 4 2) : False := by
  have f0 := fact244 h; have f1 := fact245 h; have f2 := fact246 h; have f3 := fact247 h
  have f4 := fact248 h; have f5 := fact251 n; have f6 := fact269 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_3_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 3) (p : Yes r 1 true 2 5) : False := by
  have f0 := fact244 h; have f1 := fact245 h; have f2 := fact246 h; have f3 := fact247 h
  have f4 := fact248 h; have f5 := fact269 q; have f6 := fact250 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_4_0 {r : Register} (h : Frame r 1 true 2) (p : Yes r 1 true 2 5) (n : No r 1 true 2 6 0) : False := by
  have f0 := fact244 h; have f1 := fact245 h; have f2 := fact246 h; have f3 := fact247 h
  have f4 := fact248 h; have f5 := fact252 h; have f6 := fact270 n; have f7 := fact254 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_4_1 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 4) (p : Yes r 1 true 2 5) (n : No r 1 true 2 6 1) : False := by
  have f0 := fact244 h; have f1 := fact245 h; have f2 := fact246 h; have f3 := fact247 h
  have f4 := fact248 h; have f5 := fact252 h; have f6 := fact271 n; have f7 := fact272 q
  have f8 := fact273 q; have f9 := fact274 q; have f10 := fact275 q; have f11 := fact276 q
  have f12 := fact277 q; have f13 := fact278 q; have f14 := fact279 q; have f15 := fact280 q
  have f16 := fact254 p; have f17 := fact265 p; have f18 := fact281 p; have f19 := fact250 p
  have f20 := fact282 p; have f21 := fact283 p; have f22 := fact284 p; have f23 := fact266 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_4_2 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 4) (p : Yes r 1 true 2 5) (n : No r 1 true 2 6 2) : False := by
  have f0 := fact244 h; have f1 := fact245 h; have f2 := fact246 h; have f3 := fact247 h
  have f4 := fact248 h; have f5 := fact252 h; have f6 := fact285 n; have f7 := fact272 q
  have f8 := fact286 q; have f9 := fact254 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_p12_4_3 {r : Register} (h : Frame r 1 true 2) (q : Yes r 1 true 2 4) (p : Yes r 1 true 2 5) (n : No r 1 true 2 6 3) : False := by
  have f0 := fact244 h; have f1 := fact245 h; have f2 := fact246 h; have f3 := fact287 h
  have f4 := fact247 h; have f5 := fact248 h; have f6 := fact252 h; have f7 := fact288 n
  have f8 := fact289 q; have f9 := fact272 q; have f10 := fact266 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

private theorem case_p12 {r : Register} (h : Frame r 1 true 2) (i : Fin 4)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true i.val).contains r true 2) (h5 : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 5).contains r true 2) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_p12_0_0 h q p
    · exact cell_p12_0_1 h q p
    · exact cell_p12_0_2 h q n
    · exact cell_p12_0_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_p12_1_0 h q p
    · exact cell_p12_1_1 h q p
    · exact cell_p12_1_2 h q p
    · exact cell_p12_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_p12_2_0 h q p n
    · exact cell_p12_2_1 h q p n
    · exact cell_p12_2_2 h q n
    · exact cell_p12_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_p12_3_0 h q p
    · exact cell_p12_3_1 h q p
    · exact cell_p12_3_2 h q n
    · exact cell_p12_3_3 h q p

private theorem std_p12 {r : Register} (h : Frame r 1 true 2)
    (hc : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 4).contains r true 2) (h5 : (shape r false 1 (decide (orientation false 1 ≠ 1)) true 5).contains r true 2) :
    (shape r false 1 (decide (orientation false 1 ≠ 1)) true 6).contains r true 2 := by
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
  have f0 := fact290 h; have f1 := fact291 h; have f2 := fact292 h; have f3 := fact293 h
  have f4 := fact294 h; have f5 := fact295 q; have f6 := fact296 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact290 h; have f1 := fact291 h; have f2 := fact292 h; have f3 := fact293 h
  have f4 := fact294 h; have f5 := fact295 q; have f6 := fact296 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact290 h; have f1 := fact291 h; have f2 := fact292 h; have f3 := fact293 h
  have f4 := fact294 h; have f5 := fact295 q; have f6 := fact296 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_0_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 0) (n : No r (-1) false 0 4 3) : False := by
  have f0 := fact290 h; have f1 := fact291 h; have f2 := fact292 h; have f3 := fact293 h
  have f4 := fact294 h; have f5 := fact297 n; have f6 := fact295 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact290 h; have f1 := fact292 h; have f2 := fact293 h; have f3 := fact298 h
  have f4 := fact294 h; have f5 := fact299 q; have f6 := fact300 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (n : No r (-1) false 0 4 1) : False := by
  have f0 := fact301 h; have f1 := fact302 h; have f2 := fact303 n; have f3 := fact299 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact290 h; have f1 := fact292 h; have f2 := fact293 h; have f3 := fact298 h
  have f4 := fact294 h; have f5 := fact299 q; have f6 := fact300 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_1_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 1) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact290 h; have f1 := fact292 h; have f2 := fact293 h; have f3 := fact298 h
  have f4 := fact294 h; have f5 := fact299 q; have f6 := fact300 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 0) : False := by
  have f0 := fact304 h; have f1 := fact305 h; have f2 := fact291 h; have f3 := fact306 h
  have f4 := fact293 h; have f5 := fact298 h; have f6 := fact294 h; have f7 := fact307 n
  have f8 := fact308 q; have f9 := fact300 p; have f10 := fact296 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 1) : False := by
  have f0 := fact309 h; have f1 := fact304 h; have f2 := fact290 h; have f3 := fact291 h
  have f4 := fact292 h; have f5 := fact310 h; have f6 := fact311 h; have f7 := fact293 h
  have f8 := fact294 h; have f9 := fact312 n; have f10 := fact313 q; have f11 := fact314 q
  have f12 := fact315 q; have f13 := fact308 q; have f14 := fact300 p; have f15 := fact316 p
  have f16 := fact317 p; have f17 := fact318 p; have f18 := fact319 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 2) : False := by
  have f0 := fact290 h; have f1 := fact291 h; have f2 := fact292 h; have f3 := fact293 h
  have f4 := fact294 h; have f5 := fact320 n; have f6 := fact313 q; have f7 := fact321 q
  have f8 := fact296 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_2_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 2) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 4 3) : False := by
  have f0 := fact309 h; have f1 := fact304 h; have f2 := fact305 h; have f3 := fact290 h
  have f4 := fact291 h; have f5 := fact292 h; have f6 := fact310 h; have f7 := fact306 h
  have f8 := fact293 h; have f9 := fact298 h; have f10 := fact294 h; have f11 := fact322 h
  have f12 := fact323 n; have f13 := fact324 n; have f14 := fact313 q; have f15 := fact314 q
  have f16 := fact315 q; have f17 := fact308 q; have f18 := fact300 p; have f19 := fact325 p
  have f20 := fact326 p; have f21 := fact327 p; have f22 := fact328 p; have f23 := fact316 p
  have f24 := fact296 p; have f25 := fact318 p; have f26 := fact319 p; have f27 := fact329 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_0 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact290 h; have f1 := fact291 h; have f2 := fact292 h; have f3 := fact293 h
  have f4 := fact294 h; have f5 := fact330 q; have f6 := fact296 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact290 h; have f1 := fact291 h; have f2 := fact292 h; have f3 := fact293 h
  have f4 := fact294 h; have f5 := fact330 q; have f6 := fact296 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (p : Yes r (-1) false 0 5) : False := by
  have f0 := fact290 h; have f1 := fact291 h; have f2 := fact292 h; have f3 := fact293 h
  have f4 := fact294 h; have f5 := fact330 q; have f6 := fact296 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_3_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 3) (n : No r (-1) false 0 4 3) : False := by
  have f0 := fact290 h; have f1 := fact291 h; have f2 := fact292 h; have f3 := fact293 h
  have f4 := fact294 h; have f5 := fact297 n; have f6 := fact330 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_4_0 {r : Register} (h : Frame r (-1) false 0) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 6 0) : False := by
  have f0 := fact290 h; have f1 := fact291 h; have f2 := fact292 h; have f3 := fact293 h
  have f4 := fact298 h; have f5 := fact294 h; have f6 := fact331 n; have f7 := fact300 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_4_1 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 4) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 6 1) : False := by
  have f0 := fact304 h; have f1 := fact290 h; have f2 := fact291 h; have f3 := fact292 h
  have f4 := fact306 h; have f5 := fact293 h; have f6 := fact298 h; have f7 := fact294 h
  have f8 := fact332 n; have f9 := fact333 n; have f10 := fact334 q; have f11 := fact335 q
  have f12 := fact336 q; have f13 := fact337 q; have f14 := fact338 q; have f15 := fact339 q
  have f16 := fact340 q; have f17 := fact341 q; have f18 := fact300 p; have f19 := fact296 p
  have f20 := fact319 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_4_2 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 4) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 6 2) : False := by
  have f0 := fact304 h; have f1 := fact290 h; have f2 := fact291 h; have f3 := fact292 h
  have f4 := fact310 h; have f5 := fact311 h; have f6 := fact306 h; have f7 := fact293 h
  have f8 := fact298 h; have f9 := fact294 h; have f10 := fact302 h; have f11 := fact342 h
  have f12 := fact343 n; have f13 := fact334 q; have f14 := fact335 q; have f15 := fact336 q
  have f16 := fact337 q; have f17 := fact338 q; have f18 := fact339 q; have f19 := fact340 q
  have f20 := fact344 q; have f21 := fact300 p; have f22 := fact325 p; have f23 := fact326 p
  have f24 := fact327 p; have f25 := fact328 p; have f26 := fact316 p; have f27 := fact296 p
  have f28 := fact319 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27 f28
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m00_4_3 {r : Register} (h : Frame r (-1) false 0) (q : Yes r (-1) false 0 4) (p : Yes r (-1) false 0 5) (n : No r (-1) false 0 6 3) : False := by
  have f0 := fact290 h; have f1 := fact291 h; have f2 := fact292 h; have f3 := fact293 h
  have f4 := fact298 h; have f5 := fact294 h; have f6 := fact345 n; have f7 := fact334 q
  have f8 := fact346 q; have f9 := fact300 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_m00 {r : Register} (h : Frame r (-1) false 0) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true i.val).contains r false 0) (h5 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 5).contains r false 0) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r false 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m00_0_0 h q p
    · exact cell_m00_0_1 h q p
    · exact cell_m00_0_2 h q p
    · exact cell_m00_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m00_1_0 h q p
    · exact cell_m00_1_1 h q n
    · exact cell_m00_1_2 h q p
    · exact cell_m00_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m00_2_0 h q p n
    · exact cell_m00_2_1 h q p n
    · exact cell_m00_2_2 h q p n
    · exact cell_m00_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m00_3_0 h q p
    · exact cell_m00_3_1 h q p
    · exact cell_m00_3_2 h q p
    · exact cell_m00_3_3 h q n

private theorem std_m00 {r : Register} (h : Frame r (-1) false 0)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r false 0) (h5 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 5).contains r false 0) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 6).contains r false 0 := by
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
  have f0 := fact347 h; have f1 := fact348 h; have f2 := fact349 h; have f3 := fact350 h
  have f4 := fact351 h; have f5 := fact352 h; have f6 := fact353 q; have f7 := fact354 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact347 h; have f1 := fact348 h; have f2 := fact349 h; have f3 := fact350 h
  have f4 := fact351 h; have f5 := fact352 h; have f6 := fact353 q; have f7 := fact354 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact347 h; have f1 := fact348 h; have f2 := fact349 h; have f3 := fact350 h
  have f4 := fact351 h; have f5 := fact352 h; have f6 := fact353 q; have f7 := fact354 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_0_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 0) (n : No r (-1) false 1 4 3) : False := by
  have f0 := fact348 h; have f1 := fact349 h; have f2 := fact350 h; have f3 := fact355 h
  have f4 := fact351 h; have f5 := fact352 h; have f6 := fact356 n; have f7 := fact353 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact347 h; have f1 := fact348 h; have f2 := fact349 h; have f3 := fact351 h
  have f4 := fact352 h; have f5 := fact357 h; have f6 := fact358 q; have f7 := fact359 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact347 h; have f1 := fact348 h; have f2 := fact349 h; have f3 := fact351 h
  have f4 := fact352 h; have f5 := fact357 h; have f6 := fact358 q; have f7 := fact359 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact347 h; have f1 := fact348 h; have f2 := fact349 h; have f3 := fact351 h
  have f4 := fact352 h; have f5 := fact357 h; have f6 := fact358 q; have f7 := fact359 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_1_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 1) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact347 h; have f1 := fact348 h; have f2 := fact349 h; have f3 := fact351 h
  have f4 := fact352 h; have f5 := fact357 h; have f6 := fact358 q; have f7 := fact359 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (n : No r (-1) false 1 4 0) : False := by
  have f0 := fact347 h; have f1 := fact348 h; have f2 := fact349 h; have f3 := fact350 h
  have f4 := fact351 h; have f5 := fact352 h; have f6 := fact360 n; have f7 := fact361 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 1) : False := by
  have f0 := fact347 h; have f1 := fact362 h; have f2 := fact363 h; have f3 := fact348 h
  have f4 := fact349 h; have f5 := fact350 h; have f6 := fact355 h; have f7 := fact351 h
  have f8 := fact352 h; have f9 := fact357 h; have f10 := fact364 h; have f11 := fact365 h
  have f12 := fact366 h; have f13 := fact367 n; have f14 := fact361 q; have f15 := fact368 q
  have f16 := fact369 q; have f17 := fact370 q; have f18 := fact371 q; have f19 := fact359 p
  have f20 := fact372 p; have f21 := fact373 p; have f22 := fact374 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 2) : False := by
  have f0 := fact347 h; have f1 := fact348 h; have f2 := fact349 h; have f3 := fact350 h
  have f4 := fact351 h; have f5 := fact352 h; have f6 := fact357 h; have f7 := fact375 n
  have f8 := fact368 q; have f9 := fact359 p; have f10 := fact354 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_2_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 2) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 4 3) : False := by
  have f0 := fact348 h; have f1 := fact349 h; have f2 := fact350 h; have f3 := fact351 h
  have f4 := fact352 h; have f5 := fact357 h; have f6 := fact364 h; have f7 := fact365 h
  have f8 := fact376 n; have f9 := fact377 n; have f10 := fact369 q; have f11 := fact370 q
  have f12 := fact371 q; have f13 := fact378 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_0 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact347 h; have f1 := fact348 h; have f2 := fact349 h; have f3 := fact350 h
  have f4 := fact351 h; have f5 := fact352 h; have f6 := fact379 q; have f7 := fact354 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact347 h; have f1 := fact348 h; have f2 := fact349 h; have f3 := fact350 h
  have f4 := fact351 h; have f5 := fact352 h; have f6 := fact379 q; have f7 := fact354 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (p : Yes r (-1) false 1 5) : False := by
  have f0 := fact347 h; have f1 := fact348 h; have f2 := fact349 h; have f3 := fact350 h
  have f4 := fact351 h; have f5 := fact352 h; have f6 := fact379 q; have f7 := fact354 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_3_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 3) (n : No r (-1) false 1 4 3) : False := by
  have f0 := fact348 h; have f1 := fact349 h; have f2 := fact350 h; have f3 := fact355 h
  have f4 := fact351 h; have f5 := fact352 h; have f6 := fact356 n; have f7 := fact379 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_4_0 {r : Register} (h : Frame r (-1) false 1) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 6 0) : False := by
  have f0 := fact348 h; have f1 := fact349 h; have f2 := fact350 h; have f3 := fact355 h
  have f4 := fact351 h; have f5 := fact352 h; have f6 := fact357 h; have f7 := fact380 n
  have f8 := fact359 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_4_1 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 4) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 6 1) : False := by
  have f0 := fact347 h; have f1 := fact363 h; have f2 := fact348 h; have f3 := fact349 h
  have f4 := fact350 h; have f5 := fact355 h; have f6 := fact351 h; have f7 := fact352 h
  have f8 := fact357 h; have f9 := fact381 n; have f10 := fact382 q; have f11 := fact383 q
  have f12 := fact384 q; have f13 := fact385 q; have f14 := fact359 p; have f15 := fact354 p
  have f16 := fact372 p; have f17 := fact373 p; have f18 := fact374 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_4_2 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 4) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 6 2) : False := by
  have f0 := fact363 h; have f1 := fact348 h; have f2 := fact349 h; have f3 := fact350 h
  have f4 := fact351 h; have f5 := fact352 h; have f6 := fact357 h; have f7 := fact386 n
  have f8 := fact383 q; have f9 := fact385 q; have f10 := fact359 p; have f11 := fact378 p
  have f12 := fact374 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m01_4_3 {r : Register} (h : Frame r (-1) false 1) (q : Yes r (-1) false 1 4) (p : Yes r (-1) false 1 5) (n : No r (-1) false 1 6 3) : False := by
  have f0 := fact347 h; have f1 := fact348 h; have f2 := fact349 h; have f3 := fact350 h
  have f4 := fact355 h; have f5 := fact351 h; have f6 := fact352 h; have f7 := fact357 h
  have f8 := fact387 n; have f9 := fact383 q; have f10 := fact388 q; have f11 := fact359 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

private theorem case_m01 {r : Register} (h : Frame r (-1) false 1) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true i.val).contains r false 1) (h5 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 5).contains r false 1) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r false 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m01_0_0 h q p
    · exact cell_m01_0_1 h q p
    · exact cell_m01_0_2 h q p
    · exact cell_m01_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m01_1_0 h q p
    · exact cell_m01_1_1 h q p
    · exact cell_m01_1_2 h q p
    · exact cell_m01_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m01_2_0 h q n
    · exact cell_m01_2_1 h q p n
    · exact cell_m01_2_2 h q p n
    · exact cell_m01_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m01_3_0 h q p
    · exact cell_m01_3_1 h q p
    · exact cell_m01_3_2 h q p
    · exact cell_m01_3_3 h q n

private theorem std_m01 {r : Register} (h : Frame r (-1) false 1)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r false 1) (h5 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 5).contains r false 1) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 6).contains r false 1 := by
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
  have f0 := fact389 h; have f1 := fact390 h; have f2 := fact391 h; have f3 := fact392 h
  have f4 := fact393 h; have f5 := fact394 q; have f6 := fact395 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact389 h; have f1 := fact390 h; have f2 := fact391 h; have f3 := fact392 h
  have f4 := fact393 h; have f5 := fact394 q; have f6 := fact395 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact389 h; have f1 := fact390 h; have f2 := fact391 h; have f3 := fact392 h
  have f4 := fact393 h; have f5 := fact394 q; have f6 := fact395 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_0_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 0) (n : No r (-1) false 2 4 3) : False := by
  have f0 := fact389 h; have f1 := fact390 h; have f2 := fact391 h; have f3 := fact392 h
  have f4 := fact393 h; have f5 := fact396 n; have f6 := fact394 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact389 h; have f1 := fact390 h; have f2 := fact392 h; have f3 := fact393 h
  have f4 := fact397 h; have f5 := fact398 q; have f6 := fact399 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact389 h; have f1 := fact390 h; have f2 := fact392 h; have f3 := fact393 h
  have f4 := fact397 h; have f5 := fact398 q; have f6 := fact399 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact389 h; have f1 := fact390 h; have f2 := fact392 h; have f3 := fact393 h
  have f4 := fact397 h; have f5 := fact398 q; have f6 := fact399 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_1_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 1) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact389 h; have f1 := fact390 h; have f2 := fact392 h; have f3 := fact393 h
  have f4 := fact397 h; have f5 := fact398 q; have f6 := fact399 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 0) : False := by
  have f0 := fact389 h; have f1 := fact390 h; have f2 := fact391 h; have f3 := fact392 h
  have f4 := fact393 h; have f5 := fact400 n; have f6 := fact401 q; have f7 := fact402 q
  have f8 := fact399 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 1) : False := by
  have f0 := fact403 h; have f1 := fact389 h; have f2 := fact391 h; have f3 := fact404 h
  have f4 := fact392 h; have f5 := fact397 h; have f6 := fact405 h; have f7 := fact406 h
  have f8 := fact407 h; have f9 := fact408 n; have f10 := fact409 q; have f11 := fact410 q
  have f12 := fact411 q; have f13 := fact401 q; have f14 := fact402 q; have f15 := fact412 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 2) : False := by
  have f0 := fact389 h; have f1 := fact390 h; have f2 := fact391 h; have f3 := fact392 h
  have f4 := fact393 h; have f5 := fact413 n; have f6 := fact409 q; have f7 := fact410 q
  have f8 := fact395 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_2_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 2) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 4 3) : False := by
  have f0 := fact389 h; have f1 := fact391 h; have f2 := fact392 h; have f3 := fact414 h
  have f4 := fact415 n; have f5 := fact416 n; have f6 := fact409 q; have f7 := fact410 q
  have f8 := fact401 q; have f9 := fact402 q; have f10 := fact399 p; have f11 := fact417 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_0 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact389 h; have f1 := fact390 h; have f2 := fact391 h; have f3 := fact392 h
  have f4 := fact393 h; have f5 := fact418 q; have f6 := fact395 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact389 h; have f1 := fact390 h; have f2 := fact391 h; have f3 := fact392 h
  have f4 := fact393 h; have f5 := fact418 q; have f6 := fact395 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (p : Yes r (-1) false 2 5) : False := by
  have f0 := fact389 h; have f1 := fact390 h; have f2 := fact391 h; have f3 := fact392 h
  have f4 := fact393 h; have f5 := fact418 q; have f6 := fact395 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_3_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 3) (n : No r (-1) false 2 4 3) : False := by
  have f0 := fact389 h; have f1 := fact390 h; have f2 := fact391 h; have f3 := fact392 h
  have f4 := fact393 h; have f5 := fact396 n; have f6 := fact418 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_4_0 {r : Register} (h : Frame r (-1) false 2) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 6 0) : False := by
  have f0 := fact389 h; have f1 := fact390 h; have f2 := fact391 h; have f3 := fact392 h
  have f4 := fact393 h; have f5 := fact397 h; have f6 := fact419 n; have f7 := fact399 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_4_1 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 4) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 6 1) : False := by
  have f0 := fact389 h; have f1 := fact390 h; have f2 := fact391 h; have f3 := fact404 h
  have f4 := fact392 h; have f5 := fact393 h; have f6 := fact397 h; have f7 := fact405 h
  have f8 := fact420 n; have f9 := fact421 n; have f10 := fact422 q; have f11 := fact423 q
  have f12 := fact424 q; have f13 := fact425 q; have f14 := fact426 q; have f15 := fact427 q
  have f16 := fact399 p; have f17 := fact417 p; have f18 := fact395 p; have f19 := fact428 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_4_2 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 4) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 6 2) : False := by
  have f0 := fact403 h; have f1 := fact389 h; have f2 := fact390 h; have f3 := fact391 h
  have f4 := fact404 h; have f5 := fact392 h; have f6 := fact393 h; have f7 := fact397 h
  have f8 := fact405 h; have f9 := fact406 h; have f10 := fact429 n; have f11 := fact422 q
  have f12 := fact423 q; have f13 := fact424 q; have f14 := fact426 q; have f15 := fact430 q
  have f16 := fact399 p; have f17 := fact431 p; have f18 := fact417 p; have f19 := fact395 p
  have f20 := fact428 p; have f21 := fact412 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m02_4_3 {r : Register} (h : Frame r (-1) false 2) (q : Yes r (-1) false 2 4) (p : Yes r (-1) false 2 5) (n : No r (-1) false 2 6 3) : False := by
  have f0 := fact389 h; have f1 := fact390 h; have f2 := fact391 h; have f3 := fact392 h
  have f4 := fact393 h; have f5 := fact397 h; have f6 := fact432 n; have f7 := fact422 q
  have f8 := fact433 q; have f9 := fact399 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_m02 {r : Register} (h : Frame r (-1) false 2) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true i.val).contains r false 2) (h5 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 5).contains r false 2) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r false 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m02_0_0 h q p
    · exact cell_m02_0_1 h q p
    · exact cell_m02_0_2 h q p
    · exact cell_m02_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m02_1_0 h q p
    · exact cell_m02_1_1 h q p
    · exact cell_m02_1_2 h q p
    · exact cell_m02_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m02_2_0 h q p n
    · exact cell_m02_2_1 h q p n
    · exact cell_m02_2_2 h q p n
    · exact cell_m02_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m02_3_0 h q p
    · exact cell_m02_3_1 h q p
    · exact cell_m02_3_2 h q p
    · exact cell_m02_3_3 h q n

private theorem std_m02 {r : Register} (h : Frame r (-1) false 2)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r false 2) (h5 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 5).contains r false 2) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 6).contains r false 2 := by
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
  have f0 := fact434 h; have f1 := fact435 h; have f2 := fact436 h; have f3 := fact437 h
  have f4 := fact438 h; have f5 := fact439 q; have f6 := fact440 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact434 h; have f1 := fact435 h; have f2 := fact436 h; have f3 := fact437 h
  have f4 := fact438 h; have f5 := fact439 q; have f6 := fact440 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact434 h; have f1 := fact435 h; have f2 := fact436 h; have f3 := fact437 h
  have f4 := fact438 h; have f5 := fact439 q; have f6 := fact440 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_0_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 0) (n : No r (-1) true 0 4 3) : False := by
  have f0 := fact434 h; have f1 := fact435 h; have f2 := fact436 h; have f3 := fact437 h
  have f4 := fact438 h; have f5 := fact441 n; have f6 := fact439 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact434 h; have f1 := fact436 h; have f2 := fact437 h; have f3 := fact442 h
  have f4 := fact438 h; have f5 := fact443 q; have f6 := fact444 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (n : No r (-1) true 0 4 1) : False := by
  have f0 := fact445 h; have f1 := fact446 h; have f2 := fact447 n; have f3 := fact443 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact434 h; have f1 := fact436 h; have f2 := fact437 h; have f3 := fact442 h
  have f4 := fact438 h; have f5 := fact443 q; have f6 := fact444 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_1_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 1) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact434 h; have f1 := fact436 h; have f2 := fact437 h; have f3 := fact442 h
  have f4 := fact438 h; have f5 := fact443 q; have f6 := fact444 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 4 0) : False := by
  have f0 := fact434 h; have f1 := fact435 h; have f2 := fact436 h; have f3 := fact437 h
  have f4 := fact438 h; have f5 := fact448 n; have f6 := fact449 q; have f7 := fact450 q
  have f8 := fact444 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (n : No r (-1) true 0 4 1) : False := by
  have f0 := fact451 h; have f1 := fact452 n; have f2 := fact453 q; have f3 := fact450 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 4 2) : False := by
  have f0 := fact434 h; have f1 := fact435 h; have f2 := fact436 h; have f3 := fact454 h
  have f4 := fact437 h; have f5 := fact438 h; have f6 := fact455 n; have f7 := fact456 q
  have f8 := fact457 q; have f9 := fact440 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_2_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 2) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 4 3) : False := by
  have f0 := fact436 h; have f1 := fact438 h; have f2 := fact458 n; have f3 := fact457 q
  have f4 := fact450 q; have f5 := fact440 p; clear * - f0 f1 f2 f3 f4 f5
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_0 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact434 h; have f1 := fact435 h; have f2 := fact436 h; have f3 := fact437 h
  have f4 := fact438 h; have f5 := fact459 q; have f6 := fact440 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact434 h; have f1 := fact435 h; have f2 := fact436 h; have f3 := fact437 h
  have f4 := fact438 h; have f5 := fact459 q; have f6 := fact440 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (p : Yes r (-1) true 0 5) : False := by
  have f0 := fact434 h; have f1 := fact435 h; have f2 := fact436 h; have f3 := fact437 h
  have f4 := fact438 h; have f5 := fact459 q; have f6 := fact440 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_3_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 3) (n : No r (-1) true 0 4 3) : False := by
  have f0 := fact434 h; have f1 := fact435 h; have f2 := fact436 h; have f3 := fact437 h
  have f4 := fact438 h; have f5 := fact441 n; have f6 := fact459 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_4_0 {r : Register} (h : Frame r (-1) true 0) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 6 0) : False := by
  have f0 := fact434 h; have f1 := fact435 h; have f2 := fact436 h; have f3 := fact437 h
  have f4 := fact442 h; have f5 := fact438 h; have f6 := fact460 n; have f7 := fact444 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_4_1 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 4) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 6 1) : False := by
  have f0 := fact434 h; have f1 := fact435 h; have f2 := fact436 h; have f3 := fact437 h
  have f4 := fact442 h; have f5 := fact438 h; have f6 := fact461 n; have f7 := fact462 q
  have f8 := fact463 q; have f9 := fact464 q; have f10 := fact465 q; have f11 := fact466 q
  have f12 := fact467 q; have f13 := fact468 q; have f14 := fact469 q; have f15 := fact470 q
  have f16 := fact444 p; have f17 := fact440 p; have f18 := fact471 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_4_2 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 4) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 6 2) : False := by
  have f0 := fact434 h; have f1 := fact435 h; have f2 := fact436 h; have f3 := fact437 h
  have f4 := fact442 h; have f5 := fact438 h; have f6 := fact472 n; have f7 := fact473 q
  have f8 := fact462 q; have f9 := fact474 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m10_4_3 {r : Register} (h : Frame r (-1) true 0) (q : Yes r (-1) true 0 4) (p : Yes r (-1) true 0 5) (n : No r (-1) true 0 6 3) : False := by
  have f0 := fact434 h; have f1 := fact435 h; have f2 := fact436 h; have f3 := fact437 h
  have f4 := fact442 h; have f5 := fact438 h; have f6 := fact475 n; have f7 := fact462 q
  have f8 := fact476 q; have f9 := fact444 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_m10 {r : Register} (h : Frame r (-1) true 0) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true i.val).contains r true 0) (h5 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 5).contains r true 0) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r true 0 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m10_0_0 h q p
    · exact cell_m10_0_1 h q p
    · exact cell_m10_0_2 h q p
    · exact cell_m10_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m10_1_0 h q p
    · exact cell_m10_1_1 h q n
    · exact cell_m10_1_2 h q p
    · exact cell_m10_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m10_2_0 h q p n
    · exact cell_m10_2_1 h q n
    · exact cell_m10_2_2 h q p n
    · exact cell_m10_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m10_3_0 h q p
    · exact cell_m10_3_1 h q p
    · exact cell_m10_3_2 h q p
    · exact cell_m10_3_3 h q n

private theorem std_m10 {r : Register} (h : Frame r (-1) true 0)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r true 0) (h5 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 5).contains r true 0) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 6).contains r true 0 := by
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
  have f0 := fact477 h; have f1 := fact478 h; have f2 := fact479 h; have f3 := fact480 h
  have f4 := fact481 h; have f5 := fact482 h; have f6 := fact483 q; have f7 := fact484 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact477 h; have f1 := fact478 h; have f2 := fact479 h; have f3 := fact480 h
  have f4 := fact481 h; have f5 := fact482 h; have f6 := fact483 q; have f7 := fact484 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact477 h; have f1 := fact478 h; have f2 := fact479 h; have f3 := fact480 h
  have f4 := fact481 h; have f5 := fact482 h; have f6 := fact483 q; have f7 := fact484 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_0_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 0) (n : No r (-1) true 1 4 3) : False := by
  have f0 := fact477 h; have f1 := fact478 h; have f2 := fact479 h; have f3 := fact480 h
  have f4 := fact481 h; have f5 := fact482 h; have f6 := fact485 n; have f7 := fact483 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact486 h; have f1 := fact477 h; have f2 := fact478 h; have f3 := fact480 h
  have f4 := fact481 h; have f5 := fact482 h; have f6 := fact487 h; have f7 := fact488 q
  have f8 := fact489 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact486 h; have f1 := fact477 h; have f2 := fact478 h; have f3 := fact480 h
  have f4 := fact481 h; have f5 := fact482 h; have f6 := fact487 h; have f7 := fact488 q
  have f8 := fact489 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact486 h; have f1 := fact477 h; have f2 := fact478 h; have f3 := fact480 h
  have f4 := fact481 h; have f5 := fact482 h; have f6 := fact487 h; have f7 := fact488 q
  have f8 := fact489 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_1_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 1) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact486 h; have f1 := fact477 h; have f2 := fact478 h; have f3 := fact480 h
  have f4 := fact481 h; have f5 := fact482 h; have f6 := fact487 h; have f7 := fact488 q
  have f8 := fact489 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (n : No r (-1) true 1 4 0) : False := by
  have f0 := fact486 h; have f1 := fact477 h; have f2 := fact478 h; have f3 := fact479 h
  have f4 := fact481 h; have f5 := fact482 h; have f6 := fact490 n; have f7 := fact491 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 4 1) : False := by
  have f0 := fact492 h; have f1 := fact477 h; have f2 := fact478 h; have f3 := fact479 h
  have f4 := fact481 h; have f5 := fact482 h; have f6 := fact493 n; have f7 := fact494 q
  have f8 := fact495 q; have f9 := fact496 q; have f10 := fact497 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 4 2) : False := by
  have f0 := fact486 h; have f1 := fact477 h; have f2 := fact478 h; have f3 := fact479 h
  have f4 := fact480 h; have f5 := fact481 h; have f6 := fact482 h; have f7 := fact487 h
  have f8 := fact498 n; have f9 := fact499 q; have f10 := fact489 p; have f11 := fact484 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_2_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 2) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 4 3) : False := by
  have f0 := fact492 h; have f1 := fact477 h; have f2 := fact478 h; have f3 := fact479 h
  have f4 := fact481 h; have f5 := fact482 h; have f6 := fact500 n; have f7 := fact494 q
  have f8 := fact495 q; have f9 := fact496 q; have f10 := fact497 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_0 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact477 h; have f1 := fact478 h; have f2 := fact479 h; have f3 := fact480 h
  have f4 := fact481 h; have f5 := fact482 h; have f6 := fact501 q; have f7 := fact484 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact477 h; have f1 := fact478 h; have f2 := fact479 h; have f3 := fact480 h
  have f4 := fact481 h; have f5 := fact482 h; have f6 := fact501 q; have f7 := fact484 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (p : Yes r (-1) true 1 5) : False := by
  have f0 := fact477 h; have f1 := fact478 h; have f2 := fact479 h; have f3 := fact480 h
  have f4 := fact481 h; have f5 := fact482 h; have f6 := fact501 q; have f7 := fact484 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_3_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 3) (n : No r (-1) true 1 4 3) : False := by
  have f0 := fact477 h; have f1 := fact478 h; have f2 := fact479 h; have f3 := fact480 h
  have f4 := fact481 h; have f5 := fact482 h; have f6 := fact485 n; have f7 := fact501 q
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_4_0 {r : Register} (h : Frame r (-1) true 1) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 6 0) : False := by
  have f0 := fact477 h; have f1 := fact478 h; have f2 := fact479 h; have f3 := fact480 h
  have f4 := fact481 h; have f5 := fact482 h; have f6 := fact487 h; have f7 := fact502 n
  have f8 := fact489 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_4_1 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 4) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 6 1) : False := by
  have f0 := fact486 h; have f1 := fact492 h; have f2 := fact477 h; have f3 := fact478 h
  have f4 := fact479 h; have f5 := fact480 h; have f6 := fact481 h; have f7 := fact482 h
  have f8 := fact487 h; have f9 := fact503 h; have f10 := fact504 n; have f11 := fact505 q
  have f12 := fact506 q; have f13 := fact507 q; have f14 := fact508 q; have f15 := fact509 q
  have f16 := fact510 q; have f17 := fact511 q; have f18 := fact512 q; have f19 := fact489 p
  have f20 := fact484 p; have f21 := fact513 p; have f22 := fact497 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_4_2 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 4) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 6 2) : False := by
  have f0 := fact492 h; have f1 := fact477 h; have f2 := fact478 h; have f3 := fact479 h
  have f4 := fact481 h; have f5 := fact482 h; have f6 := fact487 h; have f7 := fact514 n
  have f8 := fact515 q; have f9 := fact505 q; have f10 := fact497 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m11_4_3 {r : Register} (h : Frame r (-1) true 1) (q : Yes r (-1) true 1 4) (p : Yes r (-1) true 1 5) (n : No r (-1) true 1 6 3) : False := by
  have f0 := fact486 h; have f1 := fact477 h; have f2 := fact478 h; have f3 := fact479 h
  have f4 := fact480 h; have f5 := fact481 h; have f6 := fact482 h; have f7 := fact487 h
  have f8 := fact516 n; have f9 := fact505 q; have f10 := fact517 q; have f11 := fact489 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  close_case

private theorem case_m11 {r : Register} (h : Frame r (-1) true 1) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true i.val).contains r true 1) (h5 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 5).contains r true 1) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r true 1 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m11_0_0 h q p
    · exact cell_m11_0_1 h q p
    · exact cell_m11_0_2 h q p
    · exact cell_m11_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m11_1_0 h q p
    · exact cell_m11_1_1 h q p
    · exact cell_m11_1_2 h q p
    · exact cell_m11_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m11_2_0 h q n
    · exact cell_m11_2_1 h q p n
    · exact cell_m11_2_2 h q p n
    · exact cell_m11_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m11_3_0 h q p
    · exact cell_m11_3_1 h q p
    · exact cell_m11_3_2 h q p
    · exact cell_m11_3_3 h q n

private theorem std_m11 {r : Register} (h : Frame r (-1) true 1)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r true 1) (h5 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 5).contains r true 1) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 6).contains r true 1 := by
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
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact520 h; have f3 := fact521 h
  have f4 := fact522 h; have f5 := fact523 q; have f6 := fact524 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact520 h; have f3 := fact521 h
  have f4 := fact522 h; have f5 := fact523 q; have f6 := fact524 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact520 h; have f3 := fact521 h
  have f4 := fact522 h; have f5 := fact523 q; have f6 := fact524 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_0_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 0) (n : No r (-1) true 2 4 3) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact520 h; have f3 := fact521 h
  have f4 := fact522 h; have f5 := fact525 n; have f6 := fact523 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact521 h; have f3 := fact522 h
  have f4 := fact526 h; have f5 := fact527 q; have f6 := fact528 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact521 h; have f3 := fact522 h
  have f4 := fact526 h; have f5 := fact527 q; have f6 := fact528 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact521 h; have f3 := fact522 h
  have f4 := fact526 h; have f5 := fact527 q; have f6 := fact528 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_1_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 1) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact521 h; have f3 := fact522 h
  have f4 := fact526 h; have f5 := fact527 q; have f6 := fact528 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 0) : False := by
  have f0 := fact518 h; have f1 := fact520 h; have f2 := fact521 h; have f3 := fact529 n
  have f4 := fact530 q; have f5 := fact531 q; have f6 := fact524 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (n : No r (-1) true 2 4 1) : False := by
  have f0 := fact532 h; have f1 := fact533 n; have f2 := fact534 q; have f3 := fact531 q
  clear * - f0 f1 f2 f3
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 2) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact520 h; have f3 := fact521 h
  have f4 := fact522 h; have f5 := fact535 n; have f6 := fact530 q; have f7 := fact536 q
  have f8 := fact524 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_2_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 2) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 4 3) : False := by
  have f0 := fact532 h; have f1 := fact518 h; have f2 := fact519 h; have f3 := fact520 h
  have f4 := fact521 h; have f5 := fact522 h; have f6 := fact526 h; have f7 := fact537 h
  have f8 := fact538 n; have f9 := fact539 n; have f10 := fact536 q; have f11 := fact534 q
  have f12 := fact540 q; have f13 := fact531 q; have f14 := fact528 p; have f15 := fact541 p
  have f16 := fact542 p; have f17 := fact543 p; have f18 := fact524 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_0 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact520 h; have f3 := fact521 h
  have f4 := fact522 h; have f5 := fact544 q; have f6 := fact524 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact520 h; have f3 := fact521 h
  have f4 := fact522 h; have f5 := fact544 q; have f6 := fact524 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (p : Yes r (-1) true 2 5) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact520 h; have f3 := fact521 h
  have f4 := fact522 h; have f5 := fact544 q; have f6 := fact524 p; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_3_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 3) (n : No r (-1) true 2 4 3) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact520 h; have f3 := fact521 h
  have f4 := fact522 h; have f5 := fact525 n; have f6 := fact544 q; clear * - f0 f1 f2 f3 f4 f5 f6
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_4_0 {r : Register} (h : Frame r (-1) true 2) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 6 0) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact520 h; have f3 := fact521 h
  have f4 := fact522 h; have f5 := fact526 h; have f6 := fact545 n; have f7 := fact528 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_4_1 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 4) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 6 1) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact520 h; have f3 := fact546 h
  have f4 := fact521 h; have f5 := fact522 h; have f6 := fact526 h; have f7 := fact547 h
  have f8 := fact548 n; have f9 := fact549 n; have f10 := fact550 q; have f11 := fact551 q
  have f12 := fact552 q; have f13 := fact553 q; have f14 := fact554 q; have f15 := fact555 q
  have f16 := fact556 q; have f17 := fact557 q; have f18 := fact528 p; have f19 := fact524 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_4_2 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 4) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 6 2) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact520 h; have f3 := fact546 h
  have f4 := fact521 h; have f5 := fact522 h; have f6 := fact526 h; have f7 := fact547 h
  have f8 := fact558 n; have f9 := fact559 q; have f10 := fact550 q; have f11 := fact551 q
  have f12 := fact552 q; have f13 := fact553 q; have f14 := fact554 q; have f15 := fact555 q
  have f16 := fact556 q; have f17 := fact560 q; have f18 := fact561 q; have f19 := fact528 p
  have f20 := fact541 p; have f21 := fact542 p; have f22 := fact543 p; have f23 := fact562 p
  have f24 := fact524 p; have f25 := fact563 p; have f26 := fact564 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
  close_case

set_option maxHeartbeats 400000 in
private theorem cell_m12_4_3 {r : Register} (h : Frame r (-1) true 2) (q : Yes r (-1) true 2 4) (p : Yes r (-1) true 2 5) (n : No r (-1) true 2 6 3) : False := by
  have f0 := fact518 h; have f1 := fact519 h; have f2 := fact520 h; have f3 := fact521 h
  have f4 := fact522 h; have f5 := fact526 h; have f6 := fact565 n; have f7 := fact550 q
  have f8 := fact560 q; have f9 := fact528 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  close_case

private theorem case_m12 {r : Register} (h : Frame r (-1) true 2) (i : Fin 4)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true i.val).contains r true 2) (h5 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 5).contains r true 2) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r true 2 := by
  by_contra hn
  have ok := valid h (by decide)
  have no := Shape.outside_bounds _ _ _ _ (ok 4) hn
  have p := Shape.inside_bounds _ _ _ _ (ok 5) h5
  fin_cases i
  · have q := Shape.inside_bounds _ _ _ _ (ok 0) hc
    rcases no with n|n|n|n
    · exact cell_m12_0_0 h q p
    · exact cell_m12_0_1 h q p
    · exact cell_m12_0_2 h q p
    · exact cell_m12_0_3 h q n
  · have q := Shape.inside_bounds _ _ _ _ (ok 1) hc
    rcases no with n|n|n|n
    · exact cell_m12_1_0 h q p
    · exact cell_m12_1_1 h q p
    · exact cell_m12_1_2 h q p
    · exact cell_m12_1_3 h q p
  · have q := Shape.inside_bounds _ _ _ _ (ok 2) hc
    rcases no with n|n|n|n
    · exact cell_m12_2_0 h q p n
    · exact cell_m12_2_1 h q n
    · exact cell_m12_2_2 h q p n
    · exact cell_m12_2_3 h q p n
  · have q := Shape.inside_bounds _ _ _ _ (ok 3) hc
    rcases no with n|n|n|n
    · exact cell_m12_3_0 h q p
    · exact cell_m12_3_1 h q p
    · exact cell_m12_3_2 h q p
    · exact cell_m12_3_3 h q n

private theorem std_m12 {r : Register} (h : Frame r (-1) true 2)
    (hc : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 4).contains r true 2) (h5 : (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 5).contains r true 2) :
    (shape r false (-1) (decide (orientation false (-1) ≠ 1)) true 6).contains r true 2 := by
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

/-- **The elongated L entry of sign `+` against the translated slot** at a `2` exit, in register
coordinates. -/
theorem arith : Arith false true := by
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

end FLatticePaper.Tiles.LAltTestsTwoPlus
