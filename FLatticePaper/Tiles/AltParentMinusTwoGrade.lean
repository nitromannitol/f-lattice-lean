import FLatticePaper.Tiles.AltParentMinusBounds

/-! The odd subtile of the negative even interface lies on its selected vertical side. -/

namespace FLatticePaper.Tiles.AltParentMinusTwoGrade

open CorrectedRegisterDiagram CorrectedLevelTests AltParentMinusFrame AltParentMinusBounds
open scoped AltParentMinusBounds

private theorem of_levels {w u W : ℤ} (pos : 0≤W)
    (neg : w≤ -3 → False)
    (a : w≤ -2 → (-2)*W≤u → -2≤w → False)
    (b : w≤ -1 → (-1)*W≤u → -1≤w → False)
    (c : w≤0 → 0*W≤u → 0≤w → False)
    (d : w≤1 → 1*W≤u → 1≤w → False)
    (e : 2*W≤u → 2≤w → False) : u<w*W := by
  by_contra! bad
  have hw : -2≤w := by
    by_contra hw
    exact neg (by omega)
  rcases (show w= -2 ∨ w= -1 ∨ w=0 ∨ w=1 ∨ 2≤w by omega) with h|h|h|h|h
  · exact a h.le (h ▸ bad) h.ge
  · exact b h.le (h ▸ bad) h.ge
  · exact c h.le (h ▸ bad) h.ge
  · exact d h.le (h ▸ bad) h.ge
  · exact e ((mul_le_mul_of_nonneg_right h pos).trans bad) h

section
open FLatticePaper.Farey FLatticePaper.Construction

local macro "normalize_fact" t:term : tactic =>
  `(tactic| (have x := $t; norm_num [
      level, signed, width, testPoint, doubleX, pixel, right, shape, block, corner, directions,
      AltParentSharedFrame.shape, AltParentSharedFrame.block, orientation, Shape.probe, Shape.line,
      Probe.line, Line.fact, bias, displacement, oldOdd, oldEven, inSector, Fin.ext_iff,
      Prod.smul_mk, mulI] at x; exact x))

private theorem fact0 {r : Register} (b0 : Frame false r 1 false 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact1 {r : Register} (b0 : Frame false r 1 false 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact2 {r : Register} (b0 : level false r 1 false≤ -3) :
    3 + (r.d + r.d) ≤ 2 * (r.M - r.T - r.T + -1) + (r.d + r.n + (r.n - r.d)) - 2 *
      (r.X - (1 + (-1 + r.T + r.T))) := by
  normalize_fact b0

private theorem fact3 {r : Register} (b0 : Inside false r 1 false 0 0) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact4 {r : Register} (b0 : level false r 1 false≤(-2)) :
    2 + (r.d + r.d) ≤ 2 * (r.M - r.T - r.T + -1) + (r.d + r.n + (r.n - r.d)) - 2 *
      (r.X - (1 + (-1 + r.T + r.T))) := by
  normalize_fact b0

private theorem fact5 {r : Register} (b0 : level false r 1 false≤(-1)) :
    1 + (r.d + r.d) ≤ 2 * (r.M - r.T - r.T + -1) + (r.d + r.n + (r.n - r.d)) - 2 *
      (r.X - (1 + (-1 + r.T + r.T))) := by
  normalize_fact b0

private theorem fact6 {r : Register} (b0 : (-1)≤level false r 1 false) :
    2 * (r.M - r.T - r.T + -1) + (r.d + r.n + (r.n - r.d)) ≤ r.d + r.d + 1 + 2 *
      (r.X - (1 + (-1 + r.T + r.T))) := by
  normalize_fact b0

private theorem fact7 {r : Register} (b0 : Frame false r 1 false 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact8 {r : Register} (b0 : Frame false r 1 false 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact9 {r : Register} (b0 : level false r 1 false≤0) :
    r.d + r.d ≤ 2 * (r.M - r.T - r.T + -1) + (r.d + r.n + (r.n - r.d)) - 2 *
      (r.X - (1 + (-1 + r.T + r.T))) := by
  normalize_fact b0

private theorem fact10 {r : Register} (b0 : level false r 1 false≤1) :
    r.d + r.d ≤ 1 +
      (2 * (r.M - r.T - r.T + -1) + (r.d + r.n + (r.n - r.d)) - 2 * (r.X - (1 + (-1 + r.T + r.T))))
      := by
  normalize_fact b0

private theorem fact11 {r : Register} (b0 : 1≤level false r 1 false) :
    1 ≤ r.d + r.d -
      (2 * (r.M - r.T - r.T + -1) + (r.d + r.n + (r.n - r.d)) - 2 * (r.X - (1 + (-1 + r.T + r.T))))
      := by
  normalize_fact b0

private theorem fact12 {r : Register} (b0 : Frame false r 1 false 0) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact13 {r : Register} (b0 : Frame false r 1 false 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact14 {r : Register} (b0 : 2*(width false r)≤signed false r 1 false) :
    r.M ≤ -2 + (r.M - 2 * r.T) + (-r.d - r.n) - (r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1))) -
      (r.d - r.n) + 2 * r.T := by
  normalize_fact b0

private theorem fact15 {r : Register} (b0 : Inside false r 1 false 0 3) :
    -4 ≤ r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact16 {r : Register} (b0 : Frame false r 1 false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact17 {r : Register} (b0 : Frame false r 1 false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact18 {r : Register} (b0 : Frame false r 1 false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact19 {r : Register} (b0 : Frame false r 1 false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact20 {r : Register} (b0 : Frame false r 1 false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact21 {r : Register} (b0 : Inside false r 1 false 1 0) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact22 {r : Register} (b0 : Frame false r 1 false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact23 {r : Register} (b0 : Frame false r 1 false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact24 {r : Register} (b0 : Inside false r 1 false 1 1) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact25 {r : Register} (b0 : Inside false r 1 false 1 0) :
    -4 ≤ r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact26 {r : Register} (b0 : Inside false r 1 false 1 3) :
    -4 ≤ r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact27 {r : Register} (b0 : Frame false r 1 false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact28 {r : Register} (b0 : Frame false r 1 false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact29 {r : Register} (b0 : Inside false r 1 false 2 0) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact30 {r : Register} (b0 : Frame false r 1 false 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact31 {r : Register} (b0 : Frame false r 1 false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact32 {r : Register} (b0 : Frame false r 1 false 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact33 {r : Register} (b0 : Inside false r 1 false 2 1) :
    r.X ≤ r.M - r.T + r.n + 1 := by
  normalize_fact b0 3 0

private theorem fact34 {r : Register} (b0 : Inside false r 1 false 2 0) :
    -4 ≤ r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact35 {r : Register} (b0 : Inside false r 1 false 2 0) :
    -1 < r.Y - r.M + 2 * r.n ∨ r.X - r.M + (-r.d + -r.n) ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact36 {r : Register} (b0 : Inside false r 1 false 2 0) :
    r.Y - r.M + (r.d - r.n) ≤ 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact37 {r : Register} (b0 : Inside false r 1 false 2 0) :
    r.Y - r.M + (r.d - r.n) < 4 + 2 * r.T ∨ 4 * r.T + 1 ≤ r.X - r.M + r.d := by
  normalize_fact b0 1 1

private theorem fact38 {r : Register} (b0 : Inside false r 1 false 2 0) :
    r.M < 4 + r.X ∨ 4 * (2 * r.T) + r.Y ≤ r.M := by
  normalize_fact b0 2 1

private theorem fact39 {r : Register} (b0 : Frame false r 1 true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact40 {r : Register} (b0 : Frame false r 1 true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact41 {r : Register} (b0 : level false r 1 true≤ -3) :
    3 + (r.d + r.n) ≤ 2 * (r.M - r.T - r.T + -1) + (r.d + r.n + (r.n - r.d)) -
      (2 * (r.X - (1 + (-1 + r.T + r.T))) + (r.d + r.n)) := by
  normalize_fact b0

private theorem fact42 {r : Register} (b0 : Inside false r 1 true 0 0) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact43 {r : Register} (b0 : Frame false r 1 true 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact44 {r : Register} (b0 : Frame false r 1 true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact45 {r : Register} (b0 : Frame false r 1 true 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact46 {r : Register} (b0 : Inside false r 1 true 0 1) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact47 {r : Register} (b0 : level false r 1 true≤(-1)) :
    1 + (r.d + r.n) ≤ 2 * (r.M - r.T - r.T + -1) + (r.d + r.n + (r.n - r.d)) -
      (2 * (r.X - (1 + (-1 + r.T + r.T))) + (r.d + r.n)) := by
  normalize_fact b0

private theorem fact48 {r : Register} (b0 : (-1)≤level false r 1 true) :
    2 * (r.M - r.T - r.T + -1) + (r.d + r.n + (r.n - r.d)) ≤ r.d + r.n + 1 +
      (2 * (r.X - (1 + (-1 + r.T + r.T))) + (r.d + r.n)) := by
  normalize_fact b0

private theorem fact49 {r : Register} (b0 : 0≤level false r 1 true) :
    2 * (r.M - r.T - r.T + -1) + (r.d + r.n + (r.n - r.d)) ≤ r.d + r.n +
      (2 * (r.X - (1 + (-1 + r.T + r.T))) + (r.d + r.n)) := by
  normalize_fact b0

private theorem fact50 {r : Register} (b0 : Inside false r 1 true 0 0) :
    r.X - r.M + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact51 {r : Register} (b0 : level false r 1 true≤1) :
    r.d + r.n ≤ 1 +
      (2 * (r.M - r.T - r.T + -1) + (r.d + r.n + (r.n - r.d)) - (2 * (r.X - (1 + (-1 + r.T + r.T))) + (r.d + r.n)))
      := by
  normalize_fact b0

private theorem fact52 {r : Register} (b0 : 1≤level false r 1 true) :
    1 ≤ r.d + r.n -
      (2 * (r.M - r.T - r.T + -1) + (r.d + r.n + (r.n - r.d)) - (2 * (r.X - (1 + (-1 + r.T + r.T))) + (r.d + r.n)))
      := by
  normalize_fact b0

private theorem fact53 {r : Register} (b0 : 2≤level false r 1 true) :
    2 ≤ r.d + r.n -
      (2 * (r.M - r.T - r.T + -1) + (r.d + r.n + (r.n - r.d)) - (2 * (r.X - (1 + (-1 + r.T + r.T))) + (r.d + r.n)))
      := by
  normalize_fact b0

private theorem fact54 {r : Register} (b0 : Frame false r 1 true 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact55 {r : Register} (b0 : level false r 1 true≤(-2)) :
    2 + (r.d + r.n) ≤ 2 * (r.M - r.T - r.T + -1) + (r.d + r.n + (r.n - r.d)) -
      (2 * (r.X - (1 + (-1 + r.T + r.T))) + (r.d + r.n)) := by
  normalize_fact b0

private theorem fact56 {r : Register} (b0 : Inside false r 1 true 0 0) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact57 {r : Register} (b0 : Inside false r 1 true 0 0) :
    r.Y - r.M < 2 * r.T ∨ 1 ≤ r.X - r.M := by
  normalize_fact b0 1 5

private theorem fact58 {r : Register} (b0 : Inside false r 1 true 0 0) :
    -4 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(4 * (2 * r.T)) := by
  normalize_fact b0 2 1

private theorem fact59 {r : Register} (b0 : Inside false r 1 true 0 2) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact60 {r : Register} (b0 : level false r 1 true≤0) :
    r.d + r.n ≤ 2 * (r.M - r.T - r.T + -1) + (r.d + r.n + (r.n - r.d)) -
      (2 * (r.X - (1 + (-1 + r.T + r.T))) + (r.d + r.n)) := by
  normalize_fact b0

private theorem fact61 {r : Register} (b0 : Inside false r 1 true 0 0) :
    -3 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(3 * (2 * r.T)) := by
  normalize_fact b0 2 2

private theorem fact62 {r : Register} (b0 : 2*(width false r)≤signed false r 1 true) :
    r.M ≤ -2 + (r.M - 2 * r.T) + (-r.d - r.n) - (r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + -r.n) +
      r.n + 2 * r.T := by
  normalize_fact b0

private theorem fact63 {r : Register} (b0 : Inside false r 1 true 0 0) :
    0 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact64 {r : Register} (b0 : Inside false r 1 true 0 0) :
    -2 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(2 * (2 * r.T)) := by
  normalize_fact b0 2 3

private theorem fact65 {r : Register} (b0 : Inside false r 1 true 0 3) :
    -4 ≤ r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact66 {r : Register} (b0 : Frame false r 1 true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact67 {r : Register} (b0 : Frame false r 1 true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact68 {r : Register} (b0 : Frame false r 1 true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact69 {r : Register} (b0 : Frame false r 1 true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact70 {r : Register} (b0 : Frame false r 1 true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact71 {r : Register} (b0 : Frame false r 1 true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact72 {r : Register} (b0 : Inside false r 1 true 1 0) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact73 {r : Register} (b0 : Inside false r 1 true 1 1) :
    r.X - 1 + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact74 {r : Register} (b0 : Frame false r 1 true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact75 {r : Register} (b0 : Frame false r 1 true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact76 {r : Register} (b0 : (-2)≤level false r 1 true) :
    2 * (r.M - r.T - r.T + -1) + (r.d + r.n + (r.n - r.d)) ≤ r.d + r.n + 2 +
      (2 * (r.X - (1 + (-1 + r.T + r.T))) + (r.d + r.n)) := by
  normalize_fact b0

private theorem fact77 {r : Register} (b0 : Inside false r 1 true 1 0) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact78 {r : Register} (b0 : Inside false r 1 true 1 0) :
    r.Y - r.M < 2 * r.T ∨ 1 ≤ r.X - r.M := by
  normalize_fact b0 1 5

private theorem fact79 {r : Register} (b0 : Inside false r 1 true 1 0) :
    -4 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(4 * (2 * r.T)) := by
  normalize_fact b0 2 1

private theorem fact80 {r : Register} (b0 : Inside false r 1 true 1 2) :
    r.X - r.T + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact81 {r : Register} (b0 : Inside false r 1 true 1 0) :
    -3 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(3 * (2 * r.T)) := by
  normalize_fact b0 2 2

private theorem fact82 {r : Register} (b0 : Frame false r 1 true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact83 {r : Register} (b0 : Frame false r 1 true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact84 {r : Register} (b0 : Inside false r 1 true 2 0) :
    -4 ≤ r.X - r.M + r.n := by
  normalize_fact b0 2 0

private theorem fact85 {r : Register} (b0 : Frame false r 1 true 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact86 {r : Register} (b0 : Frame false r 1 true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact87 {r : Register} (b0 : Frame false r 1 true 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact88 {r : Register} (b0 : Inside false r 1 true 2 1) :
    r.X - 1 + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact89 {r : Register} (b0 : Inside false r 1 true 2 0) :
    r.X - r.M + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact90 {r : Register} (b0 : Inside false r 1 true 2 0) :
    -1 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ -r.T := by
  normalize_fact b0 0 4

private theorem fact91 {r : Register} (b0 : Inside false r 1 true 2 0) :
    r.Y - r.M < 2 * r.T ∨ 1 ≤ r.X - r.M := by
  normalize_fact b0 1 5

private theorem fact92 {r : Register} (b0 : Inside false r 1 true 2 0) :
    -4 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(4 * (2 * r.T)) := by
  normalize_fact b0 2 1

private theorem fact93 {r : Register} (b0 : Inside false r 1 true 2 2) :
    r.X - r.T + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact94 {r : Register} (b0 : Inside false r 1 true 2 0) :
    0 < r.Y - r.M + (r.d - r.n) ∨ r.X - r.M + r.d ≤ 0 := by
  normalize_fact b0 0 5

private theorem fact95 {r : Register} (b0 : Inside false r 1 true 2 0) :
    -3 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(3 * (2 * r.T)) := by
  normalize_fact b0 2 2

private theorem fact96 {r : Register} (b0 : Inside false r 1 true 2 3) :
    -4 ≤ r.Y - (2 * r.T + (r.M - 2 * r.T + 1 + 1)) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact97 {r : Register} (b0 : Frame false r (-1) false 0) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact98 {r : Register} (b0 : Frame false r (-1) false 0) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact99 {r : Register} (b0 : level false r (-1) false≤ -3) :
    3 + (r.d + r.d) ≤ 2 * (r.X - (r.T + r.T + -1 + (1 - r.T))) := by
  normalize_fact b0

private theorem fact100 {r : Register} (b0 : Inside false r (-1) false 0 0) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact101 {r : Register} (b0 : Frame false r (-1) false 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact102 {r : Register} (b0 : Frame false r (-1) false 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact103 {r : Register} (b0 : level false r (-1) false≤(-2)) :
    2 + (r.d + r.d) ≤ 2 * (r.X - (r.T + r.T + -1 + (1 - r.T))) := by
  normalize_fact b0

private theorem fact104 {r : Register} (b0 : level false r (-1) false≤(-1)) :
    1 + (r.d + r.d) ≤ 2 * (r.X - (r.T + r.T + -1 + (1 - r.T))) := by
  normalize_fact b0

private theorem fact105 {r : Register} (b0 : (-1)≤level false r (-1) false) :
    2 * (r.X - (r.T + r.T + -1 + (1 - r.T))) ≤ r.d + r.d + 1 := by
  normalize_fact b0

private theorem fact106 {r : Register} (b0 : Frame false r (-1) false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact107 {r : Register} (b0 : Frame false r (-1) false 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact108 {r : Register} (b0 : 0≤level false r (-1) false) :
    2 * (r.X - (r.T + r.T + -1 + (1 - r.T))) ≤ r.d + r.d := by
  normalize_fact b0

private theorem fact109 {r : Register} (b0 : Inside false r (-1) false 0 0) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact110 {r : Register} (b0 : Inside false r (-1) false 0 1) :
    r.Y - (-2 + 2 * r.T) + 2 * r.n ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact111 {r : Register} (b0 : Inside false r (-1) false 0 1) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact112 {r : Register} (b0 : level false r (-1) false≤1) :
    r.d + r.d ≤ 1 + 2 * (r.X - (r.T + r.T + -1 + (1 - r.T))) := by
  normalize_fact b0

private theorem fact113 {r : Register} (b0 : 1≤level false r (-1) false) :
    1 ≤ r.d + r.d - 2 * (r.X - (r.T + r.T + -1 + (1 - r.T))) := by
  normalize_fact b0

private theorem fact114 {r : Register} (b0 : 2≤level false r (-1) false) :
    2 ≤ r.d + r.d - 2 * (r.X - (r.T + r.T + -1 + (1 - r.T))) := by
  normalize_fact b0

private theorem fact115 {r : Register} (b0 : Inside false r (-1) false 0 3) :
    -4 ≤ r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact116 {r : Register} (b0 : Frame false r (-1) false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact117 {r : Register} (b0 : level false r (-1) false≤0) :
    r.d + r.d ≤ 2 * (r.X - (r.T + r.T + -1 + (1 - r.T))) := by
  normalize_fact b0

private theorem fact118 {r : Register} (b0 : Frame false r (-1) false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact119 {r : Register} (b0 : 2*(width false r)≤signed false r (-1) false) :
    2 * (r.M - 2 * r.T) ≤ -(2 * (r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) - (r.d - r.n))) := by
  normalize_fact b0

private theorem fact120 {r : Register} (b0 : Inside false r (-1) false 0 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact121 {r : Register} (b0 : Inside false r (-1) false 0 3) :
    r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + 2 * r.n ≤ r.M - 2 * r.T + 4 := by
  normalize_fact b0 1 0

private theorem fact122 {r : Register} (b0 : Frame false r (-1) false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact123 {r : Register} (b0 : Frame false r (-1) false 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact124 {r : Register} (b0 : Frame false r (-1) false 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact125 {r : Register} (b0 : Frame false r (-1) false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact126 {r : Register} (b0 : Frame false r (-1) false 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact127 {r : Register} (b0 : Frame false r (-1) false 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact128 {r : Register} (b0 : Inside false r (-1) false 1 0) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact129 {r : Register} (b0 : Frame false r (-1) false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact130 {r : Register} (b0 : Inside false r (-1) false 1 1) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact131 {r : Register} (b0 : 0*(width false r)≤signed false r (-1) false) :
    2 * (r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) - (r.d - r.n)) ≤ 0 := by
  normalize_fact b0

private theorem fact132 {r : Register} (b0 : Inside false r (-1) false 1 0) :
    -1 < r.Y - r.M + 2 * r.n ∨ r.T + (r.n + r.d) ≤ r.X := by
  normalize_fact b0 0 4

private theorem fact133 {r : Register} (b0 : Inside false r (-1) false 1 0) :
    r.X < 3 + r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(3 * (2 * r.T)) := by
  normalize_fact b0 3 2

private theorem fact134 {r : Register} (b0 : Inside false r (-1) false 1 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact135 {r : Register} (b0 : Frame false r (-1) false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact136 {r : Register} (b0 : Frame false r (-1) false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact137 {r : Register} (b0 : Inside false r (-1) false 1 0) :
    -4 ≤ r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact138 {r : Register} (b0 : Frame false r (-1) false 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact139 {r : Register} (b0 : Frame false r (-1) false 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact140 {r : Register} (b0 : Inside false r (-1) false 2 0) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact141 {r : Register} (b0 : Frame false r (-1) false 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact142 {r : Register} (b0 : Frame false r (-1) false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact143 {r : Register} (b0 : Frame false r (-1) false 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact144 {r : Register} (b0 : Inside false r (-1) false 2 1) :
    r.T + r.T ≤ r.X + 1 := by
  normalize_fact b0 2 0

private theorem fact145 {r : Register} (b0 : Frame false r (-1) false 2) :
    3 ≤ r.f := by
  normalize_fact b0.regular.evenX

private theorem fact146 {r : Register} (b0 : Frame false r (-1) false 2) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact147 {r : Register} (b0 : Inside false r (-1) false 2 0) :
    -1 < r.Y - r.M + 2 * r.n ∨ r.T + (r.n + r.d) ≤ r.X := by
  normalize_fact b0 0 4

private theorem fact148 {r : Register} (b0 : Inside false r (-1) false 2 0) :
    1 < 2 * r.T - (r.Y - r.M + (r.d - r.n)) ∨ r.X + r.d + 1 ≤ r.T := by
  normalize_fact b0 1 6

private theorem fact149 {r : Register} (b0 : Inside false r (-1) false 2 0) :
    r.X < 4 + r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(4 * (2 * r.T)) := by
  normalize_fact b0 3 1

private theorem fact150 {r : Register} (b0 : Frame false r (-1) false 2) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact151 {r : Register} (b0 : Inside false r (-1) false 2 0) :
    r.X < 3 + r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(3 * (2 * r.T)) := by
  normalize_fact b0 3 2

private theorem fact152 {r : Register} (b0 : Inside false r (-1) false 2 2) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact153 {r : Register} (b0 : Frame false r (-1) false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact154 {r : Register} (b0 : Inside false r (-1) false 2 0) :
    -4 ≤ r.Y - r.M + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact155 {r : Register} (b0 : Frame false r (-1) true 0) :
    3 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact156 {r : Register} (b0 : Frame false r (-1) true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact157 {r : Register} (b0 : Frame false r (-1) true 0) :
    1 ≤ r.g := by
  normalize_fact b0.regular.evenY

private theorem fact158 {r : Register} (b0 : Frame false r (-1) true 0) :
    3 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact159 {r : Register} (b0 : Frame false r (-1) true 0) :
    2 ≤ 2 * r.n - 2 * r.g := by
  normalize_fact b0.regular.oddY

private theorem fact160 {r : Register} (b0 : Inside false r (-1) true 0 0) :
    r.X + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact161 {r : Register} (b0 : Inside false r (-1) true 0 1) :
    0 ≤ r.X - (r.T + r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact162 {r : Register} (b0 : (-2)≤level false r (-1) true) :
    r.X ≤ 1 + (r.T + r.T + -1 + (1 - r.T)) := by
  normalize_fact b0

private theorem fact163 {r : Register} (b0 : Inside false r (-1) true 0 1) :
    r.Y ≤ r.M + 4 + (-2 + 2 * r.T) := by
  normalize_fact b0 1 0

private theorem fact164 {r : Register} (b0 : Inside false r (-1) true 0 3) :
    -4 ≤ r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact165 {r : Register} (b0 : level false r (-1) true≤(-1)) :
    1 ≤ 2 * (r.X - (r.T + r.T + -1 + (1 - r.T))) := by
  normalize_fact b0

private theorem fact166 {r : Register} (b0 : (-1)≤level false r (-1) true) :
    2 * (r.X - (r.T + r.T + -1 + (1 - r.T))) ≤ 1 := by
  normalize_fact b0

private theorem fact167 {r : Register} (b0 : 0≤level false r (-1) true) :
    2 * (r.X - (r.T + r.T + -1 + (1 - r.T))) ≤ 0 := by
  normalize_fact b0

private theorem fact168 {r : Register} (b0 : Inside false r (-1) true 0 3) :
    -4 ≤ r.X - (r.T + r.T + -1 + (1 - r.T)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact169 {r : Register} (b0 : level false r (-1) true≤1) :
    -(2 * (r.X - (r.T + r.T + -1 + (1 - r.T)))) ≤ 1 := by
  normalize_fact b0

private theorem fact170 {r : Register} (b0 : 1≤level false r (-1) true) :
    1 ≤ -(2 * (r.X - (r.T + r.T + -1 + (1 - r.T)))) := by
  normalize_fact b0

private theorem fact171 {r : Register} (b0 : 2≤level false r (-1) true) :
    2 ≤ -(2 * (r.X - (r.T + r.T + -1 + (1 - r.T)))) := by
  normalize_fact b0

private theorem fact172 {r : Register} (b0 : Frame false r (-1) true 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact173 {r : Register} (b0 : level false r (-1) true≤ -3) :
    3 ≤ 2 * (r.X - (r.T + r.T + -1 + (1 - r.T))) := by
  normalize_fact b0

private theorem fact174 {r : Register} (b0 : Inside false r (-1) true 0 0) :
    -2 < r.Y - r.M + (r.d - r.n) ∨ 2 * r.T ≤ r.X + r.d := by
  normalize_fact b0 0 3

private theorem fact175 {r : Register} (b0 : Inside false r (-1) true 0 0) :
    r.Y - r.M < 4 + 2 * r.T ∨ r.X + 1 ≤ -(4 * r.T) := by
  normalize_fact b0 1 1

private theorem fact176 {r : Register} (b0 : Inside false r (-1) true 0 0) :
    r.X + r.n < 4 + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(4 * (2 * r.T)) := by
  normalize_fact b0 3 1

private theorem fact177 {r : Register} (b0 : Inside false r (-1) true 0 2) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact178 {r : Register} (b0 : level false r (-1) true≤(-2)) :
    1 ≤ r.X - (r.T + r.T + -1 + (1 - r.T)) := by
  normalize_fact b0

private theorem fact179 {r : Register} (b0 : Inside false r (-1) true 0 0) :
    r.X + r.n < 3 + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(3 * (2 * r.T)) := by
  normalize_fact b0 3 2

private theorem fact180 {r : Register} (b0 : level false r (-1) true≤0) :
    r.T + r.T + -1 + (1 - r.T) ≤ r.X := by
  normalize_fact b0

private theorem fact181 {r : Register} (b0 : Inside false r (-1) true 0 0) :
    -4 ≤ r.X + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact182 {r : Register} (b0 : Inside false r (-1) true 0 0) :
    r.X + r.n < 2 + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(2 * (2 * r.T)) := by
  normalize_fact b0 3 3

private theorem fact183 {r : Register} (b0 : Frame false r (-1) true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact184 {r : Register} (b0 : Frame false r (-1) true 0) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact185 {r : Register} (b0 : 2*(width false r)≤signed false r (-1) true) :
    2 * (r.M - 2 * r.T) ≤ -(2 * (r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)))) := by
  normalize_fact b0

private theorem fact186 {r : Register} (b0 : Inside false r (-1) true 0 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact187 {r : Register} (b0 : Frame false r (-1) true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact188 {r : Register} (b0 : Frame false r (-1) true 1) :
    r.f ≤ 3 * r.g := by
  normalize_fact b0.regular.evenSector.1

private theorem fact189 {r : Register} (b0 : Frame false r (-1) true 1) :
    2 * r.g ≤ r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact190 {r : Register} (b0 : Frame false r (-1) true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact191 {r : Register} (b0 : Frame false r (-1) true 1) :
    2 * r.d ≤ 3 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.1

private theorem fact192 {r : Register} (b0 : Frame false r (-1) true 1) :
    2 * (2 * r.n - 2 * r.g) ≤ 2 * r.d - 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact193 {r : Register} (b0 : Inside false r (-1) true 1 0) :
    r.X + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact194 {r : Register} (b0 : Inside false r (-1) true 1 1) :
    0 ≤ r.X - (r.T + r.T + -1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact195 {r : Register} (b0 : Frame false r (-1) true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact196 {r : Register} (b0 : Frame false r (-1) true 1) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact197 {r : Register} (b0 : Inside false r (-1) true 1 0) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact198 {r : Register} (b0 : Inside false r (-1) true 1 1) :
    r.X - (r.T + r.T + -1) + r.n ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact199 {r : Register} (b0 : Frame false r (-1) true 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact200 {r : Register} (b0 : Inside false r (-1) true 1 0) :
    -2 < r.Y - r.M + (r.d - r.n) ∨ 2 * r.T ≤ r.X + r.d := by
  normalize_fact b0 0 3

private theorem fact201 {r : Register} (b0 : Inside false r (-1) true 1 0) :
    1 < 2 * r.T - (r.Y - r.M) ∨ r.X + 1 ≤ r.T := by
  normalize_fact b0 1 6

private theorem fact202 {r : Register} (b0 : Inside false r (-1) true 1 0) :
    r.X + r.n < 3 + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(3 * (2 * r.T)) := by
  normalize_fact b0 3 2

private theorem fact203 {r : Register} (b0 : Frame false r (-1) true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact204 {r : Register} (b0 : Inside false r (-1) true 1 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact205 {r : Register} (b0 : Inside false r (-1) true 1 2) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact206 {r : Register} (b0 : Frame false r (-1) true 2) :
    2 ≤ r.f - r.g := by
  normalize_fact b0.regular.evenDiff

private theorem fact207 {r : Register} (b0 : Frame false r (-1) true 2) :
    2 ≤ 2 * r.d - 2 * r.f - (2 * r.n - 2 * r.g) := by
  normalize_fact b0.regular.oddDiff

private theorem fact208 {r : Register} (b0 : Inside false r (-1) true 2 0) :
    r.X + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact209 {r : Register} (b0 : Frame false r (-1) true 2) :
    r.f ≤ 2 * r.g := by
  normalize_fact b0.regular.evenSector.2

private theorem fact210 {r : Register} (b0 : Frame false r (-1) true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * r.T := by
  normalize_fact b0.regular.evenSize

private theorem fact211 {r : Register} (b0 : Frame false r (-1) true 2) :
    2 * r.d ≤ 2 * (2 * r.n - 2 * r.g) + 2 * r.f := by
  normalize_fact b0.regular.oddSector.2

private theorem fact212 {r : Register} (b0 : Inside false r (-1) true 2 1) :
    0 ≤ r.X - (r.T + r.T + -1) + r.n := by
  normalize_fact b0 2 0

private theorem fact213 {r : Register} (b0 : Inside false r (-1) true 2 0) :
    -4 ≤ r.X + r.n := by
  normalize_fact b0 2 0

private theorem fact214 {r : Register} (b0 : Inside false r (-1) true 2 1) :
    r.X - (r.T + r.T + -1) + (r.d + -r.n) ≤ r.M - r.T := by
  normalize_fact b0 3 0

private theorem fact215 {r : Register} (b0 : Inside false r (-1) true 2 3) :
    -4 ≤ r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1)) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact216 {r : Register} (b0 : Inside false r (-1) true 2 0) :
    -2 < r.Y - r.M + (r.d - r.n) ∨ 2 * r.T ≤ r.X + r.d := by
  normalize_fact b0 0 3

private theorem fact217 {r : Register} (b0 : Inside false r (-1) true 2 0) :
    1 < 2 * r.T - (r.Y - r.M) ∨ r.X + 1 ≤ r.T := by
  normalize_fact b0 1 6

private theorem fact218 {r : Register} (b0 : Inside false r (-1) true 2 0) :
    r.X + (r.d + -r.n) < 4 + r.T ∨ r.Y - r.M + 2 * r.d + 1 ≤ -(4 * (2 * r.T)) := by
  normalize_fact b0 3 1

private theorem fact219 {r : Register} (b0 : Frame false r (-1) true 2) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact220 {r : Register} (b0 : 0*(width false r)≤signed false r (-1) true) :
    2 * (r.Y - (-2 + 2 * r.T + (r.M - 2 * r.T + 1))) ≤ 0 := by
  normalize_fact b0

private theorem fact221 {r : Register} (b0 : Inside false r (-1) true 2 0) :
    r.X + (r.d + -r.n) < 3 + r.T ∨ r.Y - r.M + 2 * r.d + 1 ≤ -(3 * (2 * r.T)) := by
  normalize_fact b0 3 2

private theorem fact222 {r : Register} (b0 : Inside false r (-1) true 2 2) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact223 {r : Register} (b0 : Frame false r (-1) true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (r.M - 2 * r.T) := by
  normalize_fact b0.regular.oddSize

private theorem fact224 {r : Register} (b0 : Inside false r (-1) true 2 2) :
    -4 ≤ r.Y - (-2 + r.M + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

end

private theorem directEvenLowFace0 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (b0 : level false r 1 false≤ -3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 b0; have f3 := fact3 s
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directEvenLowFace1 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (b0 : level false r 1 false≤(-2)) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 b0; have f3 := fact3 s
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directEvenLowFace2 {r : Register}
    (b0 : level false r 1 false≤(-1))
    (b2 : (-1)≤level false r 1 false) : False := by
  have f0 := fact5 b0; have f1 := fact6 b2; clear * - f0 f1
  all_goals omega

private theorem directEvenLowFace3 {r : Register}
    (h : Frame false r 1 false 0)
    (s : Inside false r 1 false 0 0)
    (b0 : level false r 1 false≤0) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact8 h; have f3 := fact9 b0
  have f4 := fact3 s; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem directEvenLowFace4 {r : Register}
    (b0 : level false r 1 false≤1)
    (b2 : 1≤level false r 1 false) : False := by
  have f0 := fact10 b0; have f1 := fact11 b2; clear * - f0 f1
  all_goals omega

private theorem directEvenLowFace5 {r : Register}
    (h : Frame false r 1 false 0)
    (g : Inside false r 1 false 0 3)
    (b0 : 2*(width false r)≤signed false r 1 false) : False := by
  have f0 := fact12 h; have f1 := fact13 h; have f2 := fact14 b0; have f3 := fact15 g
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directEvenLow {r : Register} (h : Frame false r 1 false 0) :
    let P := fun i => (shape false r 1 i).contains r false 0
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r 1 false<(level false r 1 false)*(width false r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width false r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width false r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact directEvenLowFace0 h s b0
    · intro b0 _ _; exact directEvenLowFace1 h s b0
    · intro b0 _ b2; exact directEvenLowFace2 b0 b2
    · intro b0 _ _; exact directEvenLowFace3 h s b0
    · intro b0 _ b2; exact directEvenLowFace4 b0 b2
    · intro b0 _; exact directEvenLowFace5 h g b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact directEvenLowFace0 h s b0
    · intro b0 _ _; exact directEvenLowFace1 h s b0
    · intro b0 _ b2; exact directEvenLowFace2 b0 b2
    · intro b0 _ _; exact directEvenLowFace3 h s b0
    · intro b0 _ b2; exact directEvenLowFace4 b0 b2
    · intro b0 _; exact directEvenLowFace5 h g b0

private theorem directEvenMiddleFace0 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (b0 : level false r 1 false≤ -3) : False := by
  have f0 := fact16 h; have f1 := fact17 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact20 h; have f5 := fact2 b0; have f6 := fact21 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenMiddleFace1 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (b0 : level false r 1 false≤(-2)) : False := by
  have f0 := fact16 h; have f1 := fact17 h; have f2 := fact18 h; have f3 := fact22 h
  have f4 := fact19 h; have f5 := fact20 h; have f6 := fact4 b0; have f7 := fact21 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace2 {r : Register}
    (b0 : level false r 1 false≤(-1))
    (b2 : (-1)≤level false r 1 false) : False := by
  have f0 := fact5 b0; have f1 := fact6 b2; clear * - f0 f1
  all_goals omega

private theorem directEvenMiddleFace3 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 1) : False := by
  have f0 := fact16 h; have f1 := fact17 h; have f2 := fact18 h; have f3 := fact23 h
  have f4 := fact19 h; have f5 := fact20 h; have f6 := fact21 s; have f7 := fact24 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace4 {r : Register}
    (b0 : level false r 1 false≤1)
    (b2 : 1≤level false r 1 false) : False := by
  have f0 := fact10 b0; have f1 := fact11 b2; clear * - f0 f1
  all_goals omega

private theorem directEvenMiddleFace5 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (b0 : 2*(width false r)≤signed false r 1 false) : False := by
  have f0 := fact16 h; have f1 := fact17 h; have f2 := fact18 h; have f3 := fact22 h
  have f4 := fact19 h; have f5 := fact20 h; have f6 := fact14 b0; have f7 := fact25 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace6 {r : Register}
    (h : Frame false r 1 false 1)
    (s : Inside false r 1 false 1 0)
    (p : Inside false r 1 false 1 2)
    (b0 : level false r 1 false≤0)
    (b2 : 0≤level false r 1 false) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenDiff
  have bd2 := h.regular.evenSector.1
  have bd3 := h.regular.evenSector.2
  have bd4 := h.regular.evenSize
  have bd5 := h.regular.oddParity
  have bd6 := h.regular.oddSector.1
  have bd7 := h.regular.oddSector.2
  have bd8 := b0
  have bd9 := b2
  have bd10 := s 0 4
  have bd11 := s 1 0
  have bd12 := s 1 1
  have bd13 := s 1 2
  have bd14 := s 1 3
  have bd15 := s 1 4
  have bd16 := s 2 0
  have bd17 := s 2 1
  have bd18 := p 3 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12 bd13 bd14 bd15 bd16 bd17 bd18
  norm_num [level,signed,width,testPoint,doubleX,pixel,right,shape,block,corner,directions,
    AltParentSharedFrame.shape,AltParentSharedFrame.block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,
    bias,displacement,oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12 bd13 bd14 bd15 bd16 bd17 bd18
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem directEvenMiddleFace7 {r : Register}
    (h : Frame false r 1 false 1)
    (g : Inside false r 1 false 1 3)
    (b0 : 2*(width false r)≤signed false r 1 false) : False := by
  have f0 := fact16 h; have f1 := fact17 h; have f2 := fact18 h; have f3 := fact19 h
  have f4 := fact20 h; have f5 := fact14 b0; have f6 := fact26 g; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenMiddle {r : Register} (h : Frame false r 1 false 1) :
    let P := fun i => (shape false r 1 i).contains r false 1
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r 1 false<(level false r 1 false)*(width false r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width false r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width false r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact directEvenMiddleFace0 h s b0
    · intro b0 _ _; exact directEvenMiddleFace1 h s b0
    · intro b0 _ b2; exact directEvenMiddleFace2 b0 b2
    · intro _ _ _; exact directEvenMiddleFace3 h s p
    · intro b0 _ b2; exact directEvenMiddleFace4 b0 b2
    · intro b0 _; exact directEvenMiddleFace5 h s b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact directEvenMiddleFace0 h s b0
    · intro b0 _ _; exact directEvenMiddleFace1 h s b0
    · intro b0 _ b2; exact directEvenMiddleFace2 b0 b2
    · intro b0 _ b2; exact directEvenMiddleFace6 h s p b0 b2
    · intro b0 _ b2; exact directEvenMiddleFace4 b0 b2
    · intro b0 _; exact directEvenMiddleFace7 h g b0

private theorem directEvenHighFace0 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (b0 : level false r 1 false≤ -3) : False := by
  have f0 := fact27 h; have f1 := fact28 h; have f2 := fact2 b0; have f3 := fact29 s
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directEvenHighFace1 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (b0 : level false r 1 false≤(-2)) : False := by
  have f0 := fact27 h; have f1 := fact28 h; have f2 := fact4 b0; have f3 := fact29 s
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directEvenHighFace2 {r : Register}
    (b0 : level false r 1 false≤(-1))
    (b2 : (-1)≤level false r 1 false) : False := by
  have f0 := fact5 b0; have f1 := fact6 b2; clear * - f0 f1
  all_goals omega

private theorem directEvenHighFace3 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (p : Inside false r 1 false 2 1) : False := by
  have f0 := fact27 h; have f1 := fact30 h; have f2 := fact31 h; have f3 := fact28 h
  have f4 := fact32 h; have f5 := fact29 s; have f6 := fact33 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace4 {r : Register}
    (b0 : level false r 1 false≤1)
    (b2 : 1≤level false r 1 false) : False := by
  have f0 := fact10 b0; have f1 := fact11 b2; clear * - f0 f1
  all_goals omega

private theorem directEvenHighFace5 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (b0 : 2*(width false r)≤signed false r 1 false) : False := by
  have f0 := fact27 h; have f1 := fact28 h; have f2 := fact14 b0; have f3 := fact34 s
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directEvenHighFace6 {r : Register}
    (h : Frame false r 1 false 2)
    (s : Inside false r 1 false 2 0)
    (b0 : level false r 1 false≤0) : False := by
  have f0 := fact27 h; have f1 := fact30 h; have f2 := fact31 h; have f3 := fact28 h
  have f4 := fact32 h; have f5 := fact9 b0; have f6 := fact34 s; have f7 := fact35 s
  have f8 := fact36 s; have f9 := fact37 s; have f10 := fact29 s; have f11 := fact38 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem directEvenHigh {r : Register} (h : Frame false r 1 false 2) :
    let P := fun i => (shape false r 1 i).contains r false 2
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r 1 false<(level false r 1 false)*(width false r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width false r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width false r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact directEvenHighFace0 h s b0
    · intro b0 _ _; exact directEvenHighFace1 h s b0
    · intro b0 _ b2; exact directEvenHighFace2 b0 b2
    · intro _ _ _; exact directEvenHighFace3 h s p
    · intro b0 _ b2; exact directEvenHighFace4 b0 b2
    · intro b0 _; exact directEvenHighFace5 h s b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact directEvenHighFace0 h s b0
    · intro b0 _ _; exact directEvenHighFace1 h s b0
    · intro b0 _ b2; exact directEvenHighFace2 b0 b2
    · intro b0 _ _; exact directEvenHighFace6 h s b0
    · intro b0 _ b2; exact directEvenHighFace4 b0 b2
    · intro b0 _; exact directEvenHighFace5 h s b0

private theorem directOddLowFace0 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (b0 : level false r 1 true≤ -3) : False := by
  have f0 := fact39 h; have f1 := fact40 h; have f2 := fact41 b0; have f3 := fact42 s
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directOddLowFace1 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 1) : False := by
  have f0 := fact43 h; have f1 := fact44 h; have f2 := fact39 h; have f3 := fact45 h
  have f4 := fact40 h; have f5 := fact42 s; have f6 := fact46 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace2 {r : Register}
    (b0 : level false r 1 true≤(-1))
    (b2 : (-1)≤level false r 1 true) : False := by
  have f0 := fact47 b0; have f1 := fact48 b2; clear * - f0 f1
  all_goals omega

private theorem directOddLowFace3 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 1)
    (b2 : 0≤level false r 1 true) : False := by
  have f0 := fact44 h; have f1 := fact39 h; have f2 := fact40 h; have f3 := fact49 b2
  have f4 := fact50 s; have f5 := fact46 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directOddLowFace4 {r : Register}
    (b0 : level false r 1 true≤1)
    (b2 : 1≤level false r 1 true) : False := by
  have f0 := fact51 b0; have f1 := fact52 b2; clear * - f0 f1
  all_goals omega

private theorem directOddLowFace5 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 1)
    (b1 : 2≤level false r 1 true) : False := by
  have f0 := fact44 h; have f1 := fact39 h; have f2 := fact40 h; have f3 := fact53 b1
  have f4 := fact50 s; have f5 := fact46 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directOddLowFace6 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 2)
    (b0 : level false r 1 true≤(-2)) : False := by
  have f0 := fact43 h; have f1 := fact44 h; have f2 := fact39 h; have f3 := fact54 h
  have f4 := fact45 h; have f5 := fact40 h; have f6 := fact55 b0; have f7 := fact56 s
  have f8 := fact57 s; have f9 := fact42 s; have f10 := fact58 s; have f11 := fact59 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem directOddLowFace7 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 2)
    (b0 : level false r 1 true≤0)
    (b2 : 0≤level false r 1 true) : False := by
  have f0 := fact43 h; have f1 := fact44 h; have f2 := fact39 h; have f3 := fact45 h
  have f4 := fact40 h; have f5 := fact60 b0; have f6 := fact49 b2; have f7 := fact56 s
  have f8 := fact57 s; have f9 := fact61 s; have f10 := fact59 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem directOddLowFace8 {r : Register}
    (h : Frame false r 1 true 0)
    (s : Inside false r 1 true 0 0)
    (p : Inside false r 1 true 0 2)
    (g : Inside false r 1 true 0 3)
    (b0 : 2*(width false r)≤signed false r 1 true)
    (b1 : 2≤level false r 1 true) : False := by
  have f0 := fact44 h; have f1 := fact39 h; have f2 := fact40 h; have f3 := fact62 b0
  have f4 := fact53 b1; have f5 := fact56 s; have f6 := fact63 s; have f7 := fact42 s
  have f8 := fact58 s; have f9 := fact61 s; have f10 := fact64 s; have f11 := fact59 p
  have f12 := fact65 g; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem directOddLow {r : Register} (h : Frame false r 1 true 0) :
    let P := fun i => (shape false r 1 i).contains r true 0
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r 1 true<(level false r 1 true)*(width false r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width false r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width false r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact directOddLowFace0 h s b0
    · intro _ _ _; exact directOddLowFace1 h s p
    · intro b0 _ b2; exact directOddLowFace2 b0 b2
    · intro _ _ b2; exact directOddLowFace3 h s p b2
    · intro b0 _ b2; exact directOddLowFace4 b0 b2
    · intro _ b1; exact directOddLowFace5 h s p b1
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact directOddLowFace0 h s b0
    · intro b0 _ _; exact directOddLowFace6 h s p b0
    · intro b0 _ b2; exact directOddLowFace2 b0 b2
    · intro b0 _ b2; exact directOddLowFace7 h s p b0 b2
    · intro b0 _ b2; exact directOddLowFace4 b0 b2
    · intro b0 b1; exact directOddLowFace8 h s p g b0 b1

private theorem directOddMiddleFace0 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (b0 : level false r 1 true≤ -3) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.oddParity
  have bd4 := h.regular.oddSector.1
  have bd5 := h.regular.oddSector.2
  have bd6 := b0
  have bd7 := s 2 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7
  norm_num [level,signed,width,testPoint,doubleX,pixel,right,shape,block,corner,directions,
    AltParentSharedFrame.shape,AltParentSharedFrame.block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,
    bias,displacement,oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem directOddMiddleFace1 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 1) : False := by
  have f0 := fact66 h; have f1 := fact67 h; have f2 := fact68 h; have f3 := fact69 h
  have f4 := fact70 h; have f5 := fact71 h; have f6 := fact72 s; have f7 := fact73 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace2 {r : Register}
    (b0 : level false r 1 true≤(-1))
    (b2 : (-1)≤level false r 1 true) : False := by
  have f0 := fact47 b0; have f1 := fact48 b2; clear * - f0 f1
  all_goals omega

private theorem directOddMiddleFace3 {r : Register}
    (b0 : level false r 1 true≤1)
    (b2 : 1≤level false r 1 true) : False := by
  have f0 := fact51 b0; have f1 := fact52 b2; clear * - f0 f1
  all_goals omega

private theorem directOddMiddleFace4 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 2)
    (b0 : level false r 1 true≤(-2))
    (b2 : (-2)≤level false r 1 true) : False := by
  have f0 := fact66 h; have f1 := fact74 h; have f2 := fact67 h; have f3 := fact68 h
  have f4 := fact69 h; have f5 := fact75 h; have f6 := fact70 h; have f7 := fact71 h
  have f8 := fact55 b0; have f9 := fact76 b2; have f10 := fact77 s; have f11 := fact78 s
  have f12 := fact72 s; have f13 := fact79 s; have f14 := fact80 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem directOddMiddleFace5 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 2)
    (b0 : level false r 1 true≤0)
    (b2 : 0≤level false r 1 true) : False := by
  have f0 := fact66 h; have f1 := fact74 h; have f2 := fact67 h; have f3 := fact68 h
  have f4 := fact69 h; have f5 := fact75 h; have f6 := fact70 h; have f7 := fact71 h
  have f8 := fact60 b0; have f9 := fact49 b2; have f10 := fact77 s; have f11 := fact78 s
  have f12 := fact72 s; have f13 := fact81 s; have f14 := fact80 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14
  all_goals omega

private theorem directOddMiddleFace6 {r : Register}
    (h : Frame false r 1 true 1)
    (s : Inside false r 1 true 1 0)
    (p : Inside false r 1 true 1 2)
    (g : Inside false r 1 true 1 3)
    (b0 : 2*(width false r)≤signed false r 1 true)
    (b1 : 2≤level false r 1 true) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.evenSize
  have bd4 := h.regular.oddParity
  have bd5 := h.regular.oddSector.1
  have bd6 := h.regular.oddSector.2
  have bd7 := b0
  have bd8 := b1
  have bd9 := s 0 5
  have bd10 := s 2 3
  have bd11 := p 3 0
  have bd12 := g 0 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  norm_num [level,signed,width,testPoint,doubleX,pixel,right,shape,block,corner,directions,
    AltParentSharedFrame.shape,AltParentSharedFrame.block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,
    bias,displacement,oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem directOddMiddle {r : Register} (h : Frame false r 1 true 1) :
    let P := fun i => (shape false r 1 i).contains r true 1
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r 1 true<(level false r 1 true)*(width false r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width false r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width false r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact directOddMiddleFace0 h s b0
    · intro _ _ _; exact directOddMiddleFace1 h s p
    · intro b0 _ b2; exact directOddMiddleFace2 b0 b2
    · intro _ _ _; exact directOddMiddleFace1 h s p
    · intro b0 _ b2; exact directOddMiddleFace3 b0 b2
    · intro _ _; exact directOddMiddleFace1 h s p
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact directOddMiddleFace0 h s b0
    · intro b0 _ b2; exact directOddMiddleFace4 h s p b0 b2
    · intro b0 _ b2; exact directOddMiddleFace2 b0 b2
    · intro b0 _ b2; exact directOddMiddleFace5 h s p b0 b2
    · intro b0 _ b2; exact directOddMiddleFace3 b0 b2
    · intro b0 b1; exact directOddMiddleFace6 h s p g b0 b1

private theorem directOddHighFace0 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (b0 : level false r 1 true≤ -3) : False := by
  have f0 := fact82 h; have f1 := fact83 h; have f2 := fact41 b0; have f3 := fact84 s
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directOddHighFace1 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (b0 : level false r 1 true≤(-2)) : False := by
  have f0 := fact82 h; have f1 := fact83 h; have f2 := fact55 b0; have f3 := fact84 s
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directOddHighFace2 {r : Register}
    (b0 : level false r 1 true≤(-1))
    (b2 : (-1)≤level false r 1 true) : False := by
  have f0 := fact47 b0; have f1 := fact48 b2; clear * - f0 f1
  all_goals omega

private theorem directOddHighFace3 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 1) : False := by
  have f0 := fact82 h; have f1 := fact85 h; have f2 := fact86 h; have f3 := fact83 h
  have f4 := fact87 h; have f5 := fact84 s; have f6 := fact88 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHighFace4 {r : Register}
    (b0 : level false r 1 true≤1)
    (b2 : 1≤level false r 1 true) : False := by
  have f0 := fact51 b0; have f1 := fact52 b2; clear * - f0 f1
  all_goals omega

private theorem directOddHighFace5 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 1)
    (b1 : 2≤level false r 1 true) : False := by
  have f0 := fact82 h; have f1 := fact86 h; have f2 := fact83 h; have f3 := fact53 b1
  have f4 := fact89 s; have f5 := fact88 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directOddHighFace6 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 2)
    (b0 : level false r 1 true≤0) : False := by
  have f0 := fact82 h; have f1 := fact85 h; have f2 := fact86 h; have f3 := fact83 h
  have f4 := fact87 h; have f5 := fact60 b0; have f6 := fact90 s; have f7 := fact91 s
  have f8 := fact84 s; have f9 := fact92 s; have f10 := fact93 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem directOddHighFace7 {r : Register}
    (h : Frame false r 1 true 2)
    (s : Inside false r 1 true 2 0)
    (p : Inside false r 1 true 2 2)
    (g : Inside false r 1 true 2 3)
    (b0 : 2*(width false r)≤signed false r 1 true) : False := by
  have f0 := fact82 h; have f1 := fact86 h; have f2 := fact83 h; have f3 := fact62 b0
  have f4 := fact94 s; have f5 := fact84 s; have f6 := fact95 s; have f7 := fact93 p
  have f8 := fact96 g; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directOddHigh {r : Register} (h : Frame false r 1 true 2) :
    let P := fun i => (shape false r 1 i).contains r true 2
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r 1 true<(level false r 1 true)*(width false r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width false r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width false r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact directOddHighFace0 h s b0
    · intro b0 _ _; exact directOddHighFace1 h s b0
    · intro b0 _ b2; exact directOddHighFace2 b0 b2
    · intro _ _ _; exact directOddHighFace3 h s p
    · intro b0 _ b2; exact directOddHighFace4 b0 b2
    · intro _ b1; exact directOddHighFace5 h s p b1
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact directOddHighFace0 h s b0
    · intro b0 _ _; exact directOddHighFace1 h s b0
    · intro b0 _ b2; exact directOddHighFace2 b0 b2
    · intro b0 _ _; exact directOddHighFace6 h s p b0
    · intro b0 _ b2; exact directOddHighFace4 b0 b2
    · intro b0 _; exact directOddHighFace7 h s p g b0

private theorem reverseEvenLowFace0 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (b0 : level false r (-1) false≤ -3) : False := by
  have f0 := fact97 h; have f1 := fact98 h; have f2 := fact99 b0; have f3 := fact100 s
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem reverseEvenLowFace1 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (b0 : level false r (-1) false≤(-2)) : False := by
  have f0 := fact97 h; have f1 := fact101 h; have f2 := fact102 h; have f3 := fact103 b0
  have f4 := fact100 s; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem reverseEvenLowFace2 {r : Register}
    (b0 : level false r (-1) false≤(-1))
    (b2 : (-1)≤level false r (-1) false) : False := by
  have f0 := fact104 b0; have f1 := fact105 b2; clear * - f0 f1
  all_goals omega

private theorem reverseEvenLowFace3 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (p : Inside false r (-1) false 0 1)
    (b2 : 0≤level false r (-1) false) : False := by
  have f0 := fact106 h; have f1 := fact107 h; have f2 := fact102 h; have f3 := fact108 b2
  have f4 := fact109 s; have f5 := fact110 p; have f6 := fact111 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace4 {r : Register}
    (b0 : level false r (-1) false≤1)
    (b2 : 1≤level false r (-1) false) : False := by
  have f0 := fact112 b0; have f1 := fact113 b2; clear * - f0 f1
  all_goals omega

private theorem reverseEvenLowFace5 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 1)
    (g : Inside false r (-1) false 0 3)
    (b1 : 2≤level false r (-1) false) : False := by
  have f0 := fact106 h; have f1 := fact107 h; have f2 := fact102 h; have f3 := fact114 b1
  have f4 := fact110 p; have f5 := fact111 p; have f6 := fact115 g; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLowFace6 {r : Register}
    (h : Frame false r (-1) false 0)
    (s : Inside false r (-1) false 0 0)
    (b0 : level false r (-1) false≤0) : False := by
  have f0 := fact97 h; have f1 := fact116 h; have f2 := fact101 h; have f3 := fact102 h
  have f4 := fact117 b0; have f5 := fact100 s; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseEvenLowFace7 {r : Register}
    (h : Frame false r (-1) false 0)
    (p : Inside false r (-1) false 0 2)
    (g : Inside false r (-1) false 0 3)
    (b0 : 2*(width false r)≤signed false r (-1) false) : False := by
  have f0 := fact107 h; have f1 := fact118 h; have f2 := fact102 h; have f3 := fact119 b0
  have f4 := fact120 p; have f5 := fact121 g; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseEvenLow {r : Register} (h : Frame false r (-1) false 0) :
    let P := fun i => (shape false r (-1) i).contains r false 0
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r (-1) false<(level false r (-1) false)*(width false r)
      := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width false r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width false r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact reverseEvenLowFace0 h s b0
    · intro b0 _ _; exact reverseEvenLowFace1 h s b0
    · intro b0 _ b2; exact reverseEvenLowFace2 b0 b2
    · intro _ _ b2; exact reverseEvenLowFace3 h s p b2
    · intro b0 _ b2; exact reverseEvenLowFace4 b0 b2
    · intro _ b1; exact reverseEvenLowFace5 h p g b1
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact reverseEvenLowFace0 h s b0
    · intro b0 _ _; exact reverseEvenLowFace1 h s b0
    · intro b0 _ b2; exact reverseEvenLowFace2 b0 b2
    · intro b0 _ _; exact reverseEvenLowFace6 h s b0
    · intro b0 _ b2; exact reverseEvenLowFace4 b0 b2
    · intro b0 _; exact reverseEvenLowFace7 h p g b0

private theorem reverseEvenMiddleFace0 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (b0 : level false r (-1) false≤ -3) : False := by
  have f0 := fact122 h; have f1 := fact123 h; have f2 := fact124 h; have f3 := fact125 h
  have f4 := fact126 h; have f5 := fact127 h; have f6 := fact99 b0; have f7 := fact128 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace1 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 1) : False := by
  have f0 := fact122 h; have f1 := fact123 h; have f2 := fact124 h; have f3 := fact129 h
  have f4 := fact126 h; have f5 := fact127 h; have f6 := fact128 s; have f7 := fact130 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace2 {r : Register}
    (b0 : level false r (-1) false≤(-1))
    (b2 : (-1)≤level false r (-1) false) : False := by
  have f0 := fact104 b0; have f1 := fact105 b2; clear * - f0 f1
  all_goals omega

private theorem reverseEvenMiddleFace3 {r : Register}
    (b0 : level false r (-1) false≤1)
    (b2 : 1≤level false r (-1) false) : False := by
  have f0 := fact112 b0; have f1 := fact113 b2; clear * - f0 f1
  all_goals omega

private theorem reverseEvenMiddleFace4 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (b0 : level false r (-1) false≤(-2)) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.evenSize
  have bd4 := h.regular.oddParity
  have bd5 := h.regular.oddSector.1
  have bd6 := h.regular.oddSector.2
  have bd7 := b0
  have bd8 := s 0 4
  have bd9 := s 1 6
  have bd10 := s 3 0
  have bd11 := s 3 1
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11
  norm_num [level,signed,width,testPoint,doubleX,pixel,right,shape,block,corner,directions,
    AltParentSharedFrame.shape,AltParentSharedFrame.block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,
    bias,displacement,oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem reverseEvenMiddleFace5 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (p : Inside false r (-1) false 1 2)
    (b0 : level false r (-1) false≤0)
    (b1 : 0*(width false r)≤signed false r (-1) false)
    (b2 : 0≤level false r (-1) false) : False := by
  have f0 := fact122 h; have f1 := fact123 h; have f2 := fact124 h; have f3 := fact129 h
  have f4 := fact125 h; have f5 := fact126 h; have f6 := fact127 h; have f7 := fact117 b0
  have f8 := fact131 b1; have f9 := fact108 b2; have f10 := fact132 s; have f11 := fact133 s
  have f12 := fact134 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem reverseEvenMiddleFace6 {r : Register}
    (h : Frame false r (-1) false 1)
    (s : Inside false r (-1) false 1 0)
    (b0 : 2*(width false r)≤signed false r (-1) false) : False := by
  have f0 := fact135 h; have f1 := fact123 h; have f2 := fact124 h; have f3 := fact126 h
  have f4 := fact127 h; have f5 := fact136 h; have f6 := fact119 b0; have f7 := fact137 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddle {r : Register} (h : Frame false r (-1) false 1) :
    let P := fun i => (shape false r (-1) i).contains r false 1
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r (-1) false<(level false r (-1) false)*(width false r)
      := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width false r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width false r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact reverseEvenMiddleFace0 h s b0
    · intro _ _ _; exact reverseEvenMiddleFace1 h s p
    · intro b0 _ b2; exact reverseEvenMiddleFace2 b0 b2
    · intro _ _ _; exact reverseEvenMiddleFace1 h s p
    · intro b0 _ b2; exact reverseEvenMiddleFace3 b0 b2
    · intro _ _; exact reverseEvenMiddleFace1 h s p
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact reverseEvenMiddleFace0 h s b0
    · intro b0 _ _; exact reverseEvenMiddleFace4 h s b0
    · intro b0 _ b2; exact reverseEvenMiddleFace2 b0 b2
    · intro b0 b1 b2; exact reverseEvenMiddleFace5 h s p b0 b1 b2
    · intro b0 _ b2; exact reverseEvenMiddleFace3 b0 b2
    · intro b0 _; exact reverseEvenMiddleFace6 h s b0

private theorem reverseEvenHighFace0 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (b0 : level false r (-1) false≤ -3) : False := by
  have f0 := fact138 h; have f1 := fact139 h; have f2 := fact99 b0; have f3 := fact140 s
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem reverseEvenHighFace1 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (p : Inside false r (-1) false 2 1) : False := by
  have f0 := fact138 h; have f1 := fact141 h; have f2 := fact142 h; have f3 := fact139 h
  have f4 := fact143 h; have f5 := fact140 s; have f6 := fact144 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace2 {r : Register}
    (b0 : level false r (-1) false≤(-1))
    (b2 : (-1)≤level false r (-1) false) : False := by
  have f0 := fact104 b0; have f1 := fact105 b2; clear * - f0 f1
  all_goals omega

private theorem reverseEvenHighFace3 {r : Register}
    (b0 : level false r (-1) false≤1)
    (b2 : 1≤level false r (-1) false) : False := by
  have f0 := fact112 b0; have f1 := fact113 b2; clear * - f0 f1
  all_goals omega

private theorem reverseEvenHighFace4 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (b0 : level false r (-1) false≤(-2)) : False := by
  have f0 := fact138 h; have f1 := fact141 h; have f2 := fact142 h; have f3 := fact145 h
  have f4 := fact139 h; have f5 := fact143 h; have f6 := fact146 h; have f7 := fact103 b0
  have f8 := fact147 s; have f9 := fact148 s; have f10 := fact140 s; have f11 := fact149 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem reverseEvenHighFace5 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (p : Inside false r (-1) false 2 2)
    (b0 : level false r (-1) false≤0)
    (b1 : 0*(width false r)≤signed false r (-1) false)
    (b2 : 0≤level false r (-1) false) : False := by
  have f0 := fact150 h; have f1 := fact138 h; have f2 := fact141 h; have f3 := fact142 h
  have f4 := fact139 h; have f5 := fact143 h; have f6 := fact117 b0; have f7 := fact131 b1
  have f8 := fact108 b2; have f9 := fact147 s; have f10 := fact151 s; have f11 := fact152 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem reverseEvenHighFace6 {r : Register}
    (h : Frame false r (-1) false 2)
    (s : Inside false r (-1) false 2 0)
    (b0 : 2*(width false r)≤signed false r (-1) false) : False := by
  have f0 := fact138 h; have f1 := fact141 h; have f2 := fact139 h; have f3 := fact143 h
  have f4 := fact153 h; have f5 := fact119 b0; have f6 := fact154 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHigh {r : Register} (h : Frame false r (-1) false 2) :
    let P := fun i => (shape false r (-1) i).contains r false 2
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r (-1) false<(level false r (-1) false)*(width false r)
      := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width false r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width false r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact reverseEvenHighFace0 h s b0
    · intro _ _ _; exact reverseEvenHighFace1 h s p
    · intro b0 _ b2; exact reverseEvenHighFace2 b0 b2
    · intro _ _ _; exact reverseEvenHighFace1 h s p
    · intro b0 _ b2; exact reverseEvenHighFace3 b0 b2
    · intro _ _; exact reverseEvenHighFace1 h s p
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact reverseEvenHighFace0 h s b0
    · intro b0 _ _; exact reverseEvenHighFace4 h s b0
    · intro b0 _ b2; exact reverseEvenHighFace2 b0 b2
    · intro b0 b1 b2; exact reverseEvenHighFace5 h s p b0 b1 b2
    · intro b0 _ b2; exact reverseEvenHighFace3 b0 b2
    · intro b0 _; exact reverseEvenHighFace6 h s b0

private theorem reverseOddLowFace0 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 1) : False := by
  have f0 := fact155 h; have f1 := fact156 h; have f2 := fact157 h; have f3 := fact158 h
  have f4 := fact159 h; have f5 := fact160 s; have f6 := fact161 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace1 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 1)
    (g : Inside false r (-1) true 0 3)
    (b2 : (-2)≤level false r (-1) true) : False := by
  have f0 := fact156 h; have f1 := fact157 h; have f2 := fact159 h; have f3 := fact162 b2
  have f4 := fact163 p; have f5 := fact161 p; have f6 := fact164 g; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace2 {r : Register}
    (b0 : level false r (-1) true≤(-1))
    (b2 : (-1)≤level false r (-1) true) : False := by
  have f0 := fact165 b0; have f1 := fact166 b2; clear * - f0 f1
  all_goals omega

private theorem reverseOddLowFace3 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 1)
    (g : Inside false r (-1) true 0 3)
    (b2 : 0≤level false r (-1) true) : False := by
  have f0 := fact156 h; have f1 := fact157 h; have f2 := fact159 h; have f3 := fact167 b2
  have f4 := fact161 p; have f5 := fact168 g; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseOddLowFace4 {r : Register}
    (b0 : level false r (-1) true≤1)
    (b2 : 1≤level false r (-1) true) : False := by
  have f0 := fact169 b0; have f1 := fact170 b2; clear * - f0 f1
  all_goals omega

private theorem reverseOddLowFace5 {r : Register}
    (h : Frame false r (-1) true 0)
    (p : Inside false r (-1) true 0 1)
    (g : Inside false r (-1) true 0 3)
    (b1 : 2≤level false r (-1) true) : False := by
  have f0 := fact156 h; have f1 := fact157 h; have f2 := fact159 h; have f3 := fact171 b1
  have f4 := fact161 p; have f5 := fact168 g; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseOddLowFace6 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 2)
    (b0 : level false r (-1) true≤ -3) : False := by
  have f0 := fact156 h; have f1 := fact157 h; have f2 := fact172 h; have f3 := fact159 h
  have f4 := fact173 b0; have f5 := fact174 s; have f6 := fact175 s; have f7 := fact160 s
  have f8 := fact176 s; have f9 := fact177 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem reverseOddLowFace7 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 2)
    (b0 : level false r (-1) true≤(-2))
    (b2 : (-2)≤level false r (-1) true) : False := by
  have f0 := fact156 h; have f1 := fact157 h; have f2 := fact159 h; have f3 := fact178 b0
  have f4 := fact162 b2; have f5 := fact174 s; have f6 := fact175 s; have f7 := fact160 s
  have f8 := fact179 s; have f9 := fact177 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem reverseOddLowFace8 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 2)
    (b0 : level false r (-1) true≤0)
    (b2 : 0≤level false r (-1) true) : False := by
  have f0 := fact156 h; have f1 := fact157 h; have f2 := fact159 h; have f3 := fact180 b0
  have f4 := fact167 b2; have f5 := fact174 s; have f6 := fact181 s; have f7 := fact160 s
  have f8 := fact176 s; have f9 := fact179 s; have f10 := fact182 s; have f11 := fact177 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem reverseOddLowFace9 {r : Register}
    (h : Frame false r (-1) true 0)
    (s : Inside false r (-1) true 0 0)
    (p : Inside false r (-1) true 0 2)
    (b0 : 2*(width false r)≤signed false r (-1) true) : False := by
  have f0 := fact157 h; have f1 := fact183 h; have f2 := fact159 h; have f3 := fact184 h
  have f4 := fact185 b0; have f5 := fact160 s; have f6 := fact186 p; have f7 := fact177 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddLow {r : Register} (h : Frame false r (-1) true 0) :
    let P := fun i => (shape false r (-1) i).contains r true 0
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r (-1) true<(level false r (-1) true)*(width false r) :=
      by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width false r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width false r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro _; exact reverseOddLowFace0 h s p
    · intro _ _ b2; exact reverseOddLowFace1 h p g b2
    · intro b0 _ b2; exact reverseOddLowFace2 b0 b2
    · intro _ _ b2; exact reverseOddLowFace3 h p g b2
    · intro b0 _ b2; exact reverseOddLowFace4 b0 b2
    · intro _ b1; exact reverseOddLowFace5 h p g b1
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact reverseOddLowFace6 h s p b0
    · intro b0 _ b2; exact reverseOddLowFace7 h s p b0 b2
    · intro b0 _ b2; exact reverseOddLowFace2 b0 b2
    · intro b0 _ b2; exact reverseOddLowFace8 h s p b0 b2
    · intro b0 _ b2; exact reverseOddLowFace4 b0 b2
    · intro b0 _; exact reverseOddLowFace9 h s p b0

private theorem reverseOddMiddleFace0 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 1) : False := by
  have f0 := fact187 h; have f1 := fact188 h; have f2 := fact189 h; have f3 := fact190 h
  have f4 := fact191 h; have f5 := fact192 h; have f6 := fact193 s; have f7 := fact194 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace1 {r : Register}
    (b0 : level false r (-1) true≤(-1))
    (b2 : (-1)≤level false r (-1) true) : False := by
  have f0 := fact165 b0; have f1 := fact166 b2; clear * - f0 f1
  all_goals omega

private theorem reverseOddMiddleFace2 {r : Register}
    (b0 : level false r (-1) true≤1)
    (b2 : 1≤level false r (-1) true) : False := by
  have f0 := fact169 b0; have f1 := fact170 b2; clear * - f0 f1
  all_goals omega

private theorem reverseOddMiddleFace3 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 1)
    (b0 : 2*(width false r)≤signed false r (-1) true)
    (b1 : 2≤level false r (-1) true) : False := by
  have f0 := fact188 h; have f1 := fact190 h; have f2 := fact195 h; have f3 := fact191 h
  have f4 := fact196 h; have f5 := fact185 b0; have f6 := fact171 b1; have f7 := fact197 s
  have f8 := fact194 p; have f9 := fact198 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem reverseOddMiddleFace4 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (b0 : level false r (-1) true≤ -3) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.evenSize
  have bd4 := h.regular.oddParity
  have bd5 := h.regular.oddSector.1
  have bd6 := h.regular.oddSector.2
  have bd7 := b0
  have bd8 := s 0 3
  have bd9 := s 1 6
  have bd10 := s 3 0
  have bd11 := s 3 1
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11
  norm_num [level,signed,width,testPoint,doubleX,pixel,right,shape,block,corner,directions,
    AltParentSharedFrame.shape,AltParentSharedFrame.block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,
    bias,displacement,oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem reverseOddMiddleFace5 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (b0 : level false r (-1) true≤(-2))
    (b2 : (-2)≤level false r (-1) true) : False := by
  have f0 := fact187 h; have f1 := fact199 h; have f2 := fact188 h; have f3 := fact189 h
  have f4 := fact190 h; have f5 := fact195 h; have f6 := fact191 h; have f7 := fact192 h
  have f8 := fact178 b0; have f9 := fact162 b2; have f10 := fact200 s; have f11 := fact201 s
  have f12 := fact202 s; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem reverseOddMiddleFace6 {r : Register}
    (h : Frame false r (-1) true 1)
    (s : Inside false r (-1) true 1 0)
    (p : Inside false r (-1) true 1 2)
    (b0 : level false r (-1) true≤0)
    (b2 : 0≤level false r (-1) true) : False := by
  have bd0 := h.regular.evenDenParity
  have bd1 := h.regular.evenSector.1
  have bd2 := h.regular.evenSector.2
  have bd3 := h.regular.evenSize
  have bd4 := h.regular.oddParity
  have bd5 := h.regular.oddSector.1
  have bd6 := h.regular.oddSector.2
  have bd7 := b0
  have bd8 := b2
  have bd9 := s 0 3
  have bd10 := s 3 3
  have bd11 := p 2 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11
  norm_num [level,signed,width,testPoint,doubleX,pixel,right,shape,block,corner,directions,
    AltParentSharedFrame.shape,AltParentSharedFrame.block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,
    bias,displacement,oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem reverseOddMiddleFace7 {r : Register}
    (h : Frame false r (-1) true 1)
    (p : Inside false r (-1) true 1 2)
    (b0 : 2*(width false r)≤signed false r (-1) true)
    (b1 : 2≤level false r (-1) true) : False := by
  have f0 := fact188 h; have f1 := fact191 h; have f2 := fact203 h; have f3 := fact185 b0
  have f4 := fact171 b1; have f5 := fact204 p; have f6 := fact205 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddMiddle {r : Register} (h : Frame false r (-1) true 1) :
    let P := fun i => (shape false r (-1) i).contains r true 1
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r (-1) true<(level false r (-1) true)*(width false r) :=
      by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width false r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width false r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro _; exact reverseOddMiddleFace0 h s p
    · intro _ _ _; exact reverseOddMiddleFace0 h s p
    · intro b0 _ b2; exact reverseOddMiddleFace1 b0 b2
    · intro _ _ _; exact reverseOddMiddleFace0 h s p
    · intro b0 _ b2; exact reverseOddMiddleFace2 b0 b2
    · intro b0 b1; exact reverseOddMiddleFace3 h s p b0 b1
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact reverseOddMiddleFace4 h s b0
    · intro b0 _ b2; exact reverseOddMiddleFace5 h s b0 b2
    · intro b0 _ b2; exact reverseOddMiddleFace1 b0 b2
    · intro b0 _ b2; exact reverseOddMiddleFace6 h s p b0 b2
    · intro b0 _ b2; exact reverseOddMiddleFace2 b0 b2
    · intro b0 b1; exact reverseOddMiddleFace7 h p b0 b1

private theorem reverseOddHighFace0 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (b0 : level false r (-1) true≤ -3) : False := by
  have f0 := fact206 h; have f1 := fact207 h; have f2 := fact173 b0; have f3 := fact208 s
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem reverseOddHighFace1 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 1) : False := by
  have f0 := fact206 h; have f1 := fact209 h; have f2 := fact210 h; have f3 := fact207 h
  have f4 := fact211 h; have f5 := fact208 s; have f6 := fact212 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace2 {r : Register}
    (b0 : level false r (-1) true≤(-1))
    (b2 : (-1)≤level false r (-1) true) : False := by
  have f0 := fact165 b0; have f1 := fact166 b2; clear * - f0 f1
  all_goals omega

private theorem reverseOddHighFace3 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 1)
    (b2 : 0≤level false r (-1) true) : False := by
  have f0 := fact206 h; have f1 := fact210 h; have f2 := fact207 h; have f3 := fact167 b2
  have f4 := fact213 s; have f5 := fact212 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseOddHighFace4 {r : Register}
    (b0 : level false r (-1) true≤1)
    (b2 : 1≤level false r (-1) true) : False := by
  have f0 := fact169 b0; have f1 := fact170 b2; clear * - f0 f1
  all_goals omega

private theorem reverseOddHighFace5 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 1)
    (g : Inside false r (-1) true 2 3)
    (b0 : 2*(width false r)≤signed false r (-1) true)
    (b1 : 2≤level false r (-1) true) : False := by
  have f0 := fact206 h; have f1 := fact210 h; have f2 := fact207 h; have f3 := fact185 b0
  have f4 := fact171 b1; have f5 := fact212 p; have f6 := fact214 p; have f7 := fact215 g
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddHighFace6 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (b0 : level false r (-1) true≤(-2)) : False := by
  have f0 := fact206 h; have f1 := fact209 h; have f2 := fact210 h; have f3 := fact207 h
  have f4 := fact211 h; have f5 := fact178 b0; have f6 := fact216 s; have f7 := fact217 s
  have f8 := fact208 s; have f9 := fact218 s; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem reverseOddHighFace7 {r : Register}
    (h : Frame false r (-1) true 2)
    (s : Inside false r (-1) true 2 0)
    (p : Inside false r (-1) true 2 2)
    (b0 : level false r (-1) true≤0)
    (b1 : 0*(width false r)≤signed false r (-1) true)
    (b2 : 0≤level false r (-1) true) : False := by
  have f0 := fact206 h; have f1 := fact210 h; have f2 := fact207 h; have f3 := fact219 h
  have f4 := fact180 b0; have f5 := fact220 b1; have f6 := fact167 b2; have f7 := fact216 s
  have f8 := fact221 s; have f9 := fact222 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem reverseOddHighFace8 {r : Register}
    (h : Frame false r (-1) true 2)
    (p : Inside false r (-1) true 2 2)
    (b0 : 2*(width false r)≤signed false r (-1) true)
    (b1 : 2≤level false r (-1) true) : False := by
  have f0 := fact206 h; have f1 := fact207 h; have f2 := fact223 h; have f3 := fact185 b0
  have f4 := fact171 b1; have f5 := fact224 p; have f6 := fact222 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHigh {r : Register} (h : Frame false r (-1) true 2) :
    let P := fun i => (shape false r (-1) i).contains r true 2
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r (-1) true<(level false r (-1) true)*(width false r) :=
      by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width false r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width false r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact reverseOddHighFace0 h s b0
    · intro _ _ _; exact reverseOddHighFace1 h s p
    · intro b0 _ b2; exact reverseOddHighFace2 b0 b2
    · intro _ _ b2; exact reverseOddHighFace3 h s p b2
    · intro b0 _ b2; exact reverseOddHighFace4 b0 b2
    · intro b0 b1; exact reverseOddHighFace5 h p g b0 b1
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact reverseOddHighFace0 h s b0
    · intro b0 _ _; exact reverseOddHighFace6 h s b0
    · intro b0 _ b2; exact reverseOddHighFace2 b0 b2
    · intro b0 b1 b2; exact reverseOddHighFace7 h s p b0 b1 b2
    · intro b0 _ b2; exact reverseOddHighFace4 b0 b2
    · intro b0 b1; exact reverseOddHighFace8 h p b0 b1

/-- The parity-dependent cutoff for either forward or reversed vertical marks. -/
theorem bound (r : Register) (e : ℤ) (par : Bool) (sec : Fin 3) (h : Frame false r e par sec)
    (sg : e=1 ∨ e= -1) :
    let P := fun i => (shape false r e i).contains r par sec
    P 0 → (P 1 ∨ P 2) → P 3 → signed false r e par<level false r e par*width false r := by
  rcases sg with rfl|rfl <;> cases par <;> fin_cases sec
  exacts [directEvenLow h, directEvenMiddle h, directEvenHigh h, directOddLow h, directOddMiddle h, directOddHigh h, reverseEvenLow h, reverseEvenMiddle h, reverseEvenHigh h, reverseOddLow h, reverseOddMiddle h, reverseOddHigh h]

end FLatticePaper.Tiles.AltParentMinusTwoGrade
