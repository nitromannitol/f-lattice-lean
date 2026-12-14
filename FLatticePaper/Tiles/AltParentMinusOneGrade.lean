import FLatticePaper.Tiles.AltParentMinusBounds

/-! The odd subtile of the negative even interface lies on its selected vertical side. -/

namespace FLatticePaper.Tiles.AltParentMinusOneGrade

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

private theorem fact0 {r : Register} (b0 : Frame true r 1 false 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact1 {r : Register} (b0 : Frame true r 1 false 0) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact2 {r : Register} (b0 : level true r 1 false≤ -3) :
    3 + (r.d + r.d) ≤ 2 * (r.X - (r.T + 1)) := by
  normalize_fact b0

private theorem fact3 {r : Register} (b0 : Inside true r 1 false 0 0) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact4 {r : Register} (b0 : level true r 1 false≤(-2)) :
    2 + (r.d + r.d) ≤ 2 * (r.X - (r.T + 1)) := by
  normalize_fact b0

private theorem fact5 {r : Register} (b0 : level true r 1 false≤(-1)) :
    1 + (r.d + r.d) ≤ 2 * (r.X - (r.T + 1)) := by
  normalize_fact b0

private theorem fact6 {r : Register} (b0 : (-1)≤level true r 1 false) :
    2 * (r.X - (r.T + 1)) ≤ r.d + r.d + 1 := by
  normalize_fact b0

private theorem fact7 {r : Register} (b0 : Frame true r 1 false 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact8 {r : Register} (b0 : Frame true r 1 false 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact9 {r : Register} (b0 : level true r 1 false≤0) :
    r.d + r.d ≤ 2 * (r.X - (r.T + 1)) := by
  normalize_fact b0

private theorem fact10 {r : Register} (b0 : level true r 1 false≤1) :
    r.d + r.d ≤ 1 + 2 * (r.X - (r.T + 1)) := by
  normalize_fact b0

private theorem fact11 {r : Register} (b0 : 1≤level true r 1 false) :
    1 ≤ r.d + r.d - 2 * (r.X - (r.T + 1)) := by
  normalize_fact b0

private theorem fact12 {r : Register} (b0 : Frame true r 1 false 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact13 {r : Register} (b0 : Frame true r 1 false 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact14 {r : Register} (b0 : 2*(width true r)≤signed true r 1 false) :
    2 * r.T ≤ r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) - (r.d - r.n) + r.M := by
  normalize_fact b0

private theorem fact15 {r : Register} (b0 : Inside true r 1 false 0 1) :
    r.Y - (r.M + -1) + 2 * r.n ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact16 {r : Register} (b0 : Inside true r 1 false 0 3) :
    r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) + 2 * r.n ≤ 2 * r.T - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact17 {r : Register} (b0 : Frame true r 1 false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact18 {r : Register} (b0 : Frame true r 1 false 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact19 {r : Register} (b0 : Frame true r 1 false 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact20 {r : Register} (b0 : Frame true r 1 false 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact21 {r : Register} (b0 : Frame true r 1 false 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact22 {r : Register} (b0 : Inside true r 1 false 1 0) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact23 {r : Register} (b0 : Frame true r 1 false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact24 {r : Register} (b0 : Inside true r 1 false 1 0) :
    r.X < 4 + r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(4 * (2 * r.T)) := by
  normalize_fact b0 3 1

private theorem fact25 {r : Register} (b0 : Inside true r 1 false 1 1) :
    -4 ≤ r.Y - (r.M + -1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact26 {r : Register} (b0 : Inside true r 1 false 1 1) :
    r.T ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact27 {r : Register} (b0 : Inside true r 1 false 1 1) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact28 {r : Register} (b0 : Inside true r 1 false 1 1) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact29 {r : Register} (b0 : Frame true r 1 false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact30 {r : Register} (b0 : Inside true r 1 false 1 2) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact31 {r : Register} (b0 : Inside true r 1 false 1 3) :
    r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) + (r.d - r.n) ≤ 2 * r.T - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact32 {r : Register} (b0 : Frame true r 1 false 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact33 {r : Register} (b0 : Frame true r 1 false 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact34 {r : Register} (b0 : Inside true r 1 false 2 0) :
    r.X ≤ r.T + 4 + r.n := by
  normalize_fact b0 3 0

private theorem fact35 {r : Register} (b0 : Frame true r 1 false 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact36 {r : Register} (b0 : Inside true r 1 false 2 0) :
    r.X < 4 + r.T + r.n ∨ r.Y - r.M + (r.d + r.n) + 1 ≤ -(4 * (2 * r.T)) := by
  normalize_fact b0 3 1

private theorem fact37 {r : Register} (b0 : Inside true r 1 false 2 1) :
    -4 ≤ r.Y - (r.M + -1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact38 {r : Register} (b0 : Inside true r 1 false 2 1) :
    r.X ≤ r.T + r.n + r.T := by
  normalize_fact b0 3 0

private theorem fact39 {r : Register} (b0 : Inside true r 1 false 2 1) :
    r.Y - (r.M + -1) + (r.d - r.n) ≤ r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact40 {r : Register} (b0 : Frame true r 1 false 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact41 {r : Register} (b0 : Frame true r 1 false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact42 {r : Register} (b0 : Frame true r 1 false 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact43 {r : Register} (b0 : Inside true r 1 false 2 2) :
    r.T + -1 + (r.M - r.T) ≤ r.X := by
  normalize_fact b0 2 0

private theorem fact44 {r : Register} (b0 : Inside true r 1 false 2 3) :
    r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) + (r.d - r.n) ≤ 2 * r.T - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact45 {r : Register} (b0 : Frame true r 1 true 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact46 {r : Register} (b0 : Frame true r 1 true 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact47 {r : Register} (b0 : level true r 1 true≤ -3) :
    3 ≤ 2 * (r.X - (r.T + 1)) := by
  normalize_fact b0

private theorem fact48 {r : Register} (b0 : Inside true r 1 true 0 0) :
    r.X + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact49 {r : Register} (b0 : Frame true r 1 true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact50 {r : Register} (b0 : level true r 1 true≤(-2)) :
    1 ≤ r.X - (r.T + 1) := by
  normalize_fact b0

private theorem fact51 {r : Register} (b0 : Inside true r 1 true 0 0) :
    r.X + r.n < 4 + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(4 * (2 * r.T)) := by
  normalize_fact b0 3 1

private theorem fact52 {r : Register} (b0 : Inside true r 1 true 0 1) :
    r.X - r.T + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact53 {r : Register} (b0 : Inside true r 1 true 0 3) :
    -4 ≤ r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact54 {r : Register} (b0 : Inside true r 1 true 0 3) :
    -4 ≤ r.X - (r.T + 1) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact55 {r : Register} (b0 : Inside true r 1 true 0 3) :
    r.X - (r.T + 1) + r.n ≤ r.T + r.T - r.M + 4 := by
  normalize_fact b0 3 0

private theorem fact56 {r : Register} (b0 : level true r 1 true≤(-1)) :
    1 ≤ 2 * (r.X - (r.T + 1)) := by
  normalize_fact b0

private theorem fact57 {r : Register} (b0 : (-1)≤level true r 1 true) :
    2 * (r.X - (r.T + 1)) ≤ 1 := by
  normalize_fact b0

private theorem fact58 {r : Register} (b0 : level true r 1 true≤0) :
    r.T + 1 ≤ r.X := by
  normalize_fact b0

private theorem fact59 {r : Register} (b0 : Inside true r 1 true 0 0) :
    r.X + r.n < 3 + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(3 * (2 * r.T)) := by
  normalize_fact b0 3 2

private theorem fact60 {r : Register} (b0 : level true r 1 true≤1) :
    -(2 * (r.X - (r.T + 1))) ≤ 1 := by
  normalize_fact b0

private theorem fact61 {r : Register} (b0 : 1≤level true r 1 true) :
    1 ≤ -(2 * (r.X - (r.T + 1))) := by
  normalize_fact b0

private theorem fact62 {r : Register} (b0 : Frame true r 1 true 0) :
    2 * r.T - r.M < r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) ∨ r.Y -
      (r.M + -1 + (r.M + r.M - 2 * r.T)) < 2 * r.T - r.M ∨ r.X - (r.T + 1) + 1 ≤ -r.M ∨ 0 ≤ r.X -
      (r.T + 1) + 1 := by
  normalize_fact gap b0 3 1 0 (-1)

private theorem fact63 {r : Register} (b0 : 2*(width true r)≤signed true r 1 true) :
    2 * r.T ≤ r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) + r.M := by
  normalize_fact b0

private theorem fact64 {r : Register} (b0 : Inside true r 1 true 0 0) :
    r.Y ≤ 2 * r.T + 4 + r.M := by
  normalize_fact b0 1 0

private theorem fact65 {r : Register} (b0 : Inside true r 1 true 0 0) :
    r.X + r.n < 1 + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact66 {r : Register} (b0 : Inside true r 1 true 0 0) :
    r.X + r.n < r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact67 {r : Register} (b0 : Inside true r 1 true 0 1) :
    r.Y - (r.M + -1) < 1 + r.M ∨ r.X ≤ 0 := by
  normalize_fact b0 1 4

private theorem fact68 {r : Register} (b0 : Inside true r 1 true 0 1) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact69 {r : Register} (b0 : Frame true r 1 true 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact70 {r : Register} (b0 : Frame true r 1 true 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact71 {r : Register} (b0 : Inside true r 1 true 0 2) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact72 {r : Register} (b0 : 0≤level true r 1 true) :
    2 * (r.X - (r.T + 1)) ≤ 0 := by
  normalize_fact b0

private theorem fact73 {r : Register} (b0 : Inside true r 1 true 0 2) :
    -4 ≤ r.Y - (r.M + -1 + (2 * r.T - r.M) + 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact74 {r : Register} (b0 : Inside true r 1 true 0 3) :
    r.Y ≤ 2 * r.T - r.M + 4 + (r.M + -1 + (r.M + r.M - 2 * r.T)) := by
  normalize_fact b0 1 0

private theorem fact75 {r : Register} (b0 : 2≤level true r 1 true) :
    2 ≤ -(2 * (r.X - (r.T + 1))) := by
  normalize_fact b0

private theorem fact76 {r : Register} (b0 : Frame true r 1 true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact77 {r : Register} (b0 : Frame true r 1 true 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact78 {r : Register} (b0 : Frame true r 1 true 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact79 {r : Register} (b0 : Frame true r 1 true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact80 {r : Register} (b0 : Frame true r 1 true 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact81 {r : Register} (b0 : Frame true r 1 true 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact82 {r : Register} (b0 : Inside true r 1 true 1 0) :
    r.X + r.n ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact83 {r : Register} (b0 : Inside true r 1 true 1 0) :
    r.X + r.n < 4 + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(4 * (2 * r.T)) := by
  normalize_fact b0 3 1

private theorem fact84 {r : Register} (b0 : Inside true r 1 true 1 1) :
    -4 ≤ r.Y - (r.M + -1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact85 {r : Register} (b0 : Inside true r 1 true 1 1) :
    0 ≤ r.X - r.T + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact86 {r : Register} (b0 : Inside true r 1 true 1 1) :
    r.X - r.T + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact87 {r : Register} (b0 : Inside true r 1 true 1 0) :
    r.X + r.n < 3 + r.T ∨ r.Y - r.M + (-r.d + -r.n) + 1 ≤ -(3 * (2 * r.T)) := by
  normalize_fact b0 3 2

private theorem fact88 {r : Register} (b0 : Frame true r 1 true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact89 {r : Register} (b0 : Inside true r 1 true 1 2) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact90 {r : Register} (b0 : Frame true r 1 true 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact91 {r : Register} (b0 : Frame true r 1 true 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact92 {r : Register} (b0 : Inside true r 1 true 2 0) :
    r.X + (r.d + -r.n) ≤ r.T + 4 := by
  normalize_fact b0 3 0

private theorem fact93 {r : Register} (b0 : Frame true r 1 true 2) :
    7 ≤ r.M := by
  normalize_fact b0.regular.scale

private theorem fact94 {r : Register} (b0 : Inside true r 1 true 2 0) :
    r.X + (r.d + -r.n) < 4 + r.T ∨ r.Y - r.M + 2 * r.d + 1 ≤ -(4 * (2 * r.T)) := by
  normalize_fact b0 3 1

private theorem fact95 {r : Register} (b0 : Inside true r 1 true 2 1) :
    r.Y ≤ r.M + 4 + (r.M + -1) := by
  normalize_fact b0 1 0

private theorem fact96 {r : Register} (b0 : Inside true r 1 true 2 3) :
    -4 ≤ r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact97 {r : Register} (b0 : Inside true r 1 true 2 3) :
    -4 ≤ r.X - (r.T + 1) + r.n := by
  normalize_fact b0 2 0

private theorem fact98 {r : Register} (b0 : Inside true r 1 true 2 3) :
    r.X - (r.T + 1) + (r.d + -r.n) ≤ r.T + r.T - r.M + 4 := by
  normalize_fact b0 3 0

private theorem fact99 {r : Register} (b0 : Frame true r 1 true 2) :
    1 ≤ r.d - r.n := by
  normalize_fact b0.regular.den

private theorem fact100 {r : Register} (b0 : Frame true r 1 true 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact101 {r : Register} (b0 : Frame true r 1 true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact102 {r : Register} (b0 : Frame true r 1 true 2) :
    3 ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenX

private theorem fact103 {r : Register} (b0 : Frame true r 1 true 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact104 {r : Register} (b0 : Frame true r 1 true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact105 {r : Register} (b0 : Frame true r 1 true 2) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact106 {r : Register} (b0 : Frame true r 1 true 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact107 {r : Register} (b0 : Frame true r 1 true 2) :
    2 * r.T - r.M < r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) ∨ r.Y -
      (r.M + -1 + (r.M + r.M - 2 * r.T)) < 2 * r.T - r.M ∨ r.X - (r.T + 1) + 1 ≤ -r.M ∨ 0 ≤ r.X -
      (r.T + 1) + 1 := by
  normalize_fact gap b0 3 1 0 (-1)

private theorem fact108 {r : Register} (b0 : Frame true r 1 true 2) :
    0 < r.X - (r.T + 1) + r.n ∨ r.X - (r.T + 1) + r.n < 0 ∨ r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T))
      + (-r.d - r.n) ≤ 0 ∨ r.M ≤ r.Y - (r.M + -1 + (r.M + r.M - 2 * r.T)) + (-r.d - r.n) := by
  normalize_fact gap b0 3 2 0 0

private theorem fact109 {r : Register} (b0 : Inside true r 1 true 2 0) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact110 {r : Register} (b0 : Inside true r 1 true 2 0) :
    r.X + (r.d + -r.n) < 2 + r.T ∨ r.Y - r.M + 2 * r.d + 1 ≤ -(2 * (2 * r.T)) := by
  normalize_fact b0 3 3

private theorem fact111 {r : Register} (b0 : Inside true r 1 true 2 0) :
    r.X + (r.d + -r.n) < 1 + r.T ∨ r.Y - r.M + 2 * r.d + 1 ≤ -(2 * r.T) := by
  normalize_fact b0 3 4

private theorem fact112 {r : Register} (b0 : Inside true r 1 true 2 0) :
    r.X + (r.d + -r.n) < r.T ∨ r.Y - r.M + 2 * r.d + 1 ≤ 0 := by
  normalize_fact b0 3 5

private theorem fact113 {r : Register} (b0 : Inside true r 1 true 2 1) :
    -4 ≤ r.Y - (r.M + -1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact114 {r : Register} (b0 : Inside true r 1 true 2 1) :
    r.Y - (r.M + -1) < 4 + r.M ∨ 4 * r.T + r.X ≤ r.T := by
  normalize_fact b0 1 1

private theorem fact115 {r : Register} (b0 : Inside true r 1 true 2 1) :
    r.Y - (r.M + -1) < 1 + r.M ∨ r.X ≤ 0 := by
  normalize_fact b0 1 4

private theorem fact116 {r : Register} (b0 : Inside true r 1 true 2 1) :
    0 ≤ r.X - r.T + r.n := by
  normalize_fact b0 2 0

private theorem fact117 {r : Register} (b0 : Inside true r 1 true 2 1) :
    r.X - r.T + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact118 {r : Register} (b0 : Inside true r 1 true 2 3) :
    -1 < r.X - (r.T + 1) + r.n ∨ r.n + r.d + (r.M + -1 + (r.M + r.M - 2 * r.T) - r.Y) ≤ r.M - 2 *
      r.T := by
  normalize_fact b0 2 4

private theorem fact119 {r : Register} (b0 : Inside true r 1 true 2 2) :
    0 ≤ r.X - (r.T + -1 + (r.M - r.T)) + r.n := by
  normalize_fact b0 2 0

private theorem fact120 {r : Register} (b0 : Frame true r (-1) false 0) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact121 {r : Register} (b0 : Frame true r (-1) false 0) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact122 {r : Register} (b0 : level true r (-1) false≤ -3) :
    3 + (r.d + r.d) ≤ 2 * (r.T + r.T - r.M + 1) + (r.d + r.n + (r.n - r.d)) - 2 *
      (r.X - (r.M - r.T + (r.M - r.T + -1))) := by
  normalize_fact b0

private theorem fact123 {r : Register} (b0 : Inside true r (-1) false 0 0) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact124 {r : Register} (b0 : Frame true r (-1) false 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact125 {r : Register} (b0 : Frame true r (-1) false 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact126 {r : Register} (b0 : level true r (-1) false≤(-2)) :
    2 + (r.d + r.d) ≤ 2 * (r.T + r.T - r.M + 1) + (r.d + r.n + (r.n - r.d)) - 2 *
      (r.X - (r.M - r.T + (r.M - r.T + -1))) := by
  normalize_fact b0

private theorem fact127 {r : Register} (b0 : level true r (-1) false≤(-1)) :
    1 + (r.d + r.d) ≤ 2 * (r.T + r.T - r.M + 1) + (r.d + r.n + (r.n - r.d)) - 2 *
      (r.X - (r.M - r.T + (r.M - r.T + -1))) := by
  normalize_fact b0

private theorem fact128 {r : Register} (b0 : (-1)≤level true r (-1) false) :
    2 * (r.T + r.T - r.M + 1) + (r.d + r.n + (r.n - r.d)) ≤ r.d + r.d + 1 + 2 *
      (r.X - (r.M - r.T + (r.M - r.T + -1))) := by
  normalize_fact b0

private theorem fact129 {r : Register} (b0 : Frame true r (-1) false 0) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact130 {r : Register} (b0 : level true r (-1) false≤0) :
    r.d + r.d ≤ 2 * (r.T + r.T - r.M + 1) + (r.d + r.n + (r.n - r.d)) - 2 *
      (r.X - (r.M - r.T + (r.M - r.T + -1))) := by
  normalize_fact b0

private theorem fact131 {r : Register} (b0 : level true r (-1) false≤1) :
    r.d + r.d ≤ 1 +
      (2 * (r.T + r.T - r.M + 1) + (r.d + r.n + (r.n - r.d)) - 2 * (r.X - (r.M - r.T + (r.M - r.T + -1))))
      := by
  normalize_fact b0

private theorem fact132 {r : Register} (b0 : 1≤level true r (-1) false) :
    1 ≤ r.d + r.d -
      (2 * (r.T + r.T - r.M + 1) + (r.d + r.n + (r.n - r.d)) - 2 * (r.X - (r.M - r.T + (r.M - r.T + -1))))
      := by
  normalize_fact b0

private theorem fact133 {r : Register} (b0 : Frame true r (-1) false 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact134 {r : Register} (b0 : Frame true r (-1) false 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact135 {r : Register} (b0 : 2*(width true r)≤signed true r (-1) false) :
    2 * (2 * r.T - r.M) ≤
      -(2 * (2 + (2 * r.T - r.M) + (-r.d - r.n) - (r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T)))) - (r.d - r.n)))
      := by
  normalize_fact b0

private theorem fact136 {r : Register} (b0 : Inside true r (-1) false 0 3) :
    -4 ≤ r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact137 {r : Register} (b0 : Inside true r (-1) false 0 3) :
    r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + 2 * r.n ≤ 2 * r.T - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact138 {r : Register} (b0 : Frame true r (-1) false 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact139 {r : Register} (b0 : 0≤level true r (-1) false) :
    2 * (r.T + r.T - r.M + 1) + (r.d + r.n + (r.n - r.d)) ≤ r.d + r.d + 2 *
      (r.X - (r.M - r.T + (r.M - r.T + -1))) := by
  normalize_fact b0

private theorem fact140 {r : Register} (b0 : Inside true r (-1) false 0 2) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact141 {r : Register} (b0 : Inside true r (-1) false 0 2) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact142 {r : Register} (b0 : Frame true r (-1) false 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact143 {r : Register} (b0 : Frame true r (-1) false 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact144 {r : Register} (b0 : Frame true r (-1) false 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact145 {r : Register} (b0 : Frame true r (-1) false 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact146 {r : Register} (b0 : Frame true r (-1) false 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact147 {r : Register} (b0 : Frame true r (-1) false 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact148 {r : Register} (b0 : Inside true r (-1) false 1 0) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact149 {r : Register} (b0 : Inside true r (-1) false 1 0) :
    r.M < 4 + r.X ∨ 4 * (2 * r.T) + r.Y ≤ r.M := by
  normalize_fact b0 2 1

private theorem fact150 {r : Register} (b0 : Inside true r (-1) false 1 1) :
    -4 ≤ r.Y - (r.M - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact151 {r : Register} (b0 : Inside true r (-1) false 1 1) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact152 {r : Register} (b0 : Inside true r (-1) false 1 1) :
    r.X ≤ r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact153 {r : Register} (b0 : Inside true r (-1) false 1 0) :
    r.M < 3 + r.X ∨ 3 * (2 * r.T) + r.Y ≤ r.M := by
  normalize_fact b0 2 2

private theorem fact154 {r : Register} (b0 : Frame true r (-1) false 1) :
    r.g % 2 = 1 := by
  normalize_fact b0.regular.evenNumParity

private theorem fact155 {r : Register} (b0 : Frame true r (-1) false 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact156 {r : Register} (b0 : Inside true r (-1) false 1 3) :
    r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d - r.n) ≤ 2 * r.T - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact157 {r : Register} (b0 : Frame true r (-1) false 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact158 {r : Register} (b0 : Inside true r (-1) false 1 2) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact159 {r : Register} (b0 : Frame true r (-1) false 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact160 {r : Register} (b0 : Frame true r (-1) false 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact161 {r : Register} (b0 : Inside true r (-1) false 2 0) :
    r.M ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact162 {r : Register} (b0 : Frame true r (-1) false 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact163 {r : Register} (b0 : Inside true r (-1) false 2 0) :
    r.M < 4 + r.X ∨ 4 * (2 * r.T) + r.Y ≤ r.M := by
  normalize_fact b0 2 1

private theorem fact164 {r : Register} (b0 : Inside true r (-1) false 2 1) :
    r.M ≤ r.X + r.T := by
  normalize_fact b0 2 0

private theorem fact165 {r : Register} (b0 : Inside true r (-1) false 2 1) :
    r.X ≤ r.T + r.n + (r.M - r.T) := by
  normalize_fact b0 3 0

private theorem fact166 {r : Register} (b0 : Inside true r (-1) false 2 3) :
    -4 ≤ r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact167 {r : Register} (b0 : Inside true r (-1) false 2 3) :
    r.M - r.T + (r.M - r.T + -1) ≤ r.X + 4 := by
  normalize_fact b0 2 0

private theorem fact168 {r : Register} (b0 : Frame true r (-1) false 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact169 {r : Register} (b0 : Frame true r (-1) false 2) :
    r.M % 2 = 1 := by
  normalize_fact b0.regular.scaleParity

private theorem fact170 {r : Register} (b0 : Inside true r (-1) false 2 0) :
    r.M < 3 + r.X ∨ 3 * (2 * r.T) + r.Y ≤ r.M := by
  normalize_fact b0 2 2

private theorem fact171 {r : Register} (b0 : Inside true r (-1) false 2 1) :
    -4 ≤ r.Y - (r.M - 1) + 2 * r.n := by
  normalize_fact b0 0 0

private theorem fact172 {r : Register} (b0 : Frame true r (-1) false 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact173 {r : Register} (b0 : Frame true r (-1) false 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact174 {r : Register} (b0 : Inside true r (-1) false 2 3) :
    r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d - r.n) ≤ 2 * r.T - r.M + 4 := by
  normalize_fact b0 1 0

private theorem fact175 {r : Register} (b0 : Inside true r (-1) false 2 2) :
    r.X ≤ r.T + r.n + (r.M - r.T + 1 + (r.T - r.M)) := by
  normalize_fact b0 3 0

private theorem fact176 {r : Register} (b0 : Frame true r (-1) true 0) :
    1 ≤ 2 * r.n - r.g := by
  normalize_fact b0.regular.evenY

private theorem fact177 {r : Register} (b0 : Frame true r (-1) true 0) :
    1 ≤ r.n := by
  normalize_fact b0.regular.num

private theorem fact178 {r : Register} (b0 : Frame true r (-1) true 0) :
    2 ≤ 2 * r.g - 2 * r.n := by
  normalize_fact b0.regular.oddY

private theorem fact179 {r : Register} (b0 : level true r (-1) true≤ -3) :
    3 + (r.d + r.n) ≤ 2 * (r.T + r.T - r.M + 1) + (r.d + r.n + (r.n - r.d)) -
      (2 * (r.X - (r.M - r.T + (r.M - r.T + -1))) + (r.d + r.n)) := by
  normalize_fact b0

private theorem fact180 {r : Register} (b0 : Inside true r (-1) true 0 0) :
    -4 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(4 * (2 * r.T)) := by
  normalize_fact b0 2 1

private theorem fact181 {r : Register} (b0 : Inside true r (-1) true 0 1) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact182 {r : Register} (b0 : Inside true r (-1) true 0 1) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact183 {r : Register} (b0 : Inside true r (-1) true 0 1) :
    r.X - (r.M - r.T) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact184 {r : Register} (b0 : level true r (-1) true≤(-2)) :
    2 + (r.d + r.n) ≤ 2 * (r.T + r.T - r.M + 1) + (r.d + r.n + (r.n - r.d)) -
      (2 * (r.X - (r.M - r.T + (r.M - r.T + -1))) + (r.d + r.n)) := by
  normalize_fact b0

private theorem fact185 {r : Register} (b0 : Inside true r (-1) true 0 0) :
    -3 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(3 * (2 * r.T)) := by
  normalize_fact b0 2 2

private theorem fact186 {r : Register} (b0 : level true r (-1) true≤(-1)) :
    1 + (r.d + r.n) ≤ 2 * (r.T + r.T - r.M + 1) + (r.d + r.n + (r.n - r.d)) -
      (2 * (r.X - (r.M - r.T + (r.M - r.T + -1))) + (r.d + r.n)) := by
  normalize_fact b0

private theorem fact187 {r : Register} (b0 : (-1)≤level true r (-1) true) :
    2 * (r.T + r.T - r.M + 1) + (r.d + r.n + (r.n - r.d)) ≤ r.d + r.n + 1 +
      (2 * (r.X - (r.M - r.T + (r.M - r.T + -1))) + (r.d + r.n)) := by
  normalize_fact b0

private theorem fact188 {r : Register} (b0 : level true r (-1) true≤0) :
    r.d + r.n ≤ 2 * (r.T + r.T - r.M + 1) + (r.d + r.n + (r.n - r.d)) -
      (2 * (r.X - (r.M - r.T + (r.M - r.T + -1))) + (r.d + r.n)) := by
  normalize_fact b0

private theorem fact189 {r : Register} (b0 : Inside true r (-1) true 0 0) :
    -2 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(2 * (2 * r.T)) := by
  normalize_fact b0 2 3

private theorem fact190 {r : Register} (b0 : level true r (-1) true≤1) :
    r.d + r.n ≤ 1 +
      (2 * (r.T + r.T - r.M + 1) + (r.d + r.n + (r.n - r.d)) - (2 * (r.X - (r.M - r.T + (r.M - r.T + -1))) + (r.d + r.n)))
      := by
  normalize_fact b0

private theorem fact191 {r : Register} (b0 : 1≤level true r (-1) true) :
    1 ≤ r.d + r.n -
      (2 * (r.T + r.T - r.M + 1) + (r.d + r.n + (r.n - r.d)) - (2 * (r.X - (r.M - r.T + (r.M - r.T + -1))) + (r.d + r.n)))
      := by
  normalize_fact b0

private theorem fact192 {r : Register} (b0 : Frame true r (-1) true 0) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact193 {r : Register} (b0 : 2*(width true r)≤signed true r (-1) true) :
    2 * (2 * r.T - r.M) ≤
      -(2 * (2 + (2 * r.T - r.M) + (-r.d - r.n) - (r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + -r.n) + r.n))
      := by
  normalize_fact b0

private theorem fact194 {r : Register} (b0 : Inside true r (-1) true 0 3) :
    r.Y ≤ 2 * r.T - r.M + 4 + (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) := by
  normalize_fact b0 1 0

private theorem fact195 {r : Register} (b0 : Inside true r (-1) true 0 3) :
    -4 ≤ r.X - (r.M - r.T + (r.M - r.T + -1)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact196 {r : Register} (b0 : Frame true r (-1) true 0) :
    3 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact197 {r : Register} (b0 : Frame true r (-1) true 0) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact198 {r : Register} (b0 : Frame true r (-1) true 0) :
    3 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact199 {r : Register} (b0 : Inside true r (-1) true 0 0) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact200 {r : Register} (b0 : Inside true r (-1) true 0 2) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact201 {r : Register} (b0 : (-2)≤level true r (-1) true) :
    2 * (r.T + r.T - r.M + 1) + (r.d + r.n + (r.n - r.d)) ≤ r.d + r.n + 2 +
      (2 * (r.X - (r.M - r.T + (r.M - r.T + -1))) + (r.d + r.n)) := by
  normalize_fact b0

private theorem fact202 {r : Register} (b0 : Inside true r (-1) true 0 2) :
    -4 ≤ r.Y - 2 * r.T + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact203 {r : Register} (b0 : 0≤level true r (-1) true) :
    2 * (r.T + r.T - r.M + 1) + (r.d + r.n + (r.n - r.d)) ≤ r.d + r.n +
      (2 * (r.X - (r.M - r.T + (r.M - r.T + -1))) + (r.d + r.n)) := by
  normalize_fact b0

private theorem fact204 {r : Register} (b0 : Inside true r (-1) true 0 3) :
    r.X - (r.M - r.T + (r.M - r.T + -1)) + r.n ≤ r.T + r.T - r.M + 4 := by
  normalize_fact b0 3 0

private theorem fact205 {r : Register} (b0 : Inside true r (-1) true 0 2) :
    0 ≤ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact206 {r : Register} (b0 : Frame true r (-1) true 1) :
    r.f % 2 = 1 := by
  normalize_fact b0.regular.evenDenParity

private theorem fact207 {r : Register} (b0 : Frame true r (-1) true 1) :
    2 * r.d ≤ 3 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.1

private theorem fact208 {r : Register} (b0 : Frame true r (-1) true 1) :
    2 * (2 * r.n - r.g) ≤ 2 * r.d - r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact209 {r : Register} (b0 : Frame true r (-1) true 1) :
    (r.d + r.n) % 2 = 1 := by
  normalize_fact b0.regular.oddParity

private theorem fact210 {r : Register} (b0 : Frame true r (-1) true 1) :
    2 * r.f ≤ 3 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.1

private theorem fact211 {r : Register} (b0 : Frame true r (-1) true 1) :
    2 * (2 * r.g - 2 * r.n) ≤ 2 * r.f - 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact212 {r : Register} (b0 : Inside true r (-1) true 1 0) :
    -4 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(4 * (2 * r.T)) := by
  normalize_fact b0 2 1

private theorem fact213 {r : Register} (b0 : Inside true r (-1) true 1 1) :
    -4 ≤ r.Y - (r.M - 1) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact214 {r : Register} (b0 : Inside true r (-1) true 1 1) :
    0 ≤ r.X - (r.M - r.T) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact215 {r : Register} (b0 : Inside true r (-1) true 1 1) :
    r.X - (r.M - r.T) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact216 {r : Register} (b0 : Inside true r (-1) true 1 0) :
    -4 ≤ r.Y - r.M + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact217 {r : Register} (b0 : Inside true r (-1) true 1 0) :
    -3 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(3 * (2 * r.T)) := by
  normalize_fact b0 2 2

private theorem fact218 {r : Register} (b0 : Inside true r (-1) true 1 0) :
    -2 < r.X - r.M + (r.d + -r.n) ∨ r.Y - r.M + 2 * r.d ≤ -(2 * (2 * r.T)) := by
  normalize_fact b0 2 3

private theorem fact219 {r : Register} (b0 : Frame true r (-1) true 1) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact220 {r : Register} (b0 : 2≤level true r (-1) true) :
    2 ≤ r.d + r.n -
      (2 * (r.T + r.T - r.M + 1) + (r.d + r.n + (r.n - r.d)) - (2 * (r.X - (r.M - r.T + (r.M - r.T + -1))) + (r.d + r.n)))
      := by
  normalize_fact b0

private theorem fact221 {r : Register} (b0 : Inside true r (-1) true 1 3) :
    r.Y ≤ 2 * r.T - r.M + 4 + (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) := by
  normalize_fact b0 1 0

private theorem fact222 {r : Register} (b0 : Frame true r (-1) true 1) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact223 {r : Register} (b0 : Inside true r (-1) true 1 0) :
    -4 ≤ r.X - r.M + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact224 {r : Register} (b0 : Inside true r (-1) true 1 2) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + r.n ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact225 {r : Register} (b0 : Inside true r (-1) true 1 2) :
    0 ≤ r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) := by
  normalize_fact b0 2 0

private theorem fact226 {r : Register} (b0 : Frame true r (-1) true 2) :
    2 ≤ 2 * r.d - r.f - (2 * r.n - r.g) := by
  normalize_fact b0.regular.evenDiff

private theorem fact227 {r : Register} (b0 : Frame true r (-1) true 2) :
    2 ≤ 2 * r.f - 2 * r.d - (2 * r.g - 2 * r.n) := by
  normalize_fact b0.regular.oddDiff

private theorem fact228 {r : Register} (b0 : Inside true r (-1) true 2 0) :
    -4 ≤ r.X - r.M + r.n := by
  normalize_fact b0 2 0

private theorem fact229 {r : Register} (b0 : Frame true r (-1) true 2) :
    3 * (r.d + r.n) + (r.d - r.n) ≤ 2 * (r.M - r.T) := by
  normalize_fact b0.regular.evenSize

private theorem fact230 {r : Register} (b0 : Inside true r (-1) true 2 0) :
    -4 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(4 * (2 * r.T)) := by
  normalize_fact b0 2 1

private theorem fact231 {r : Register} (b0 : Inside true r (-1) true 2 1) :
    0 ≤ r.X - (r.M - r.T) + r.n := by
  normalize_fact b0 2 0

private theorem fact232 {r : Register} (b0 : Inside true r (-1) true 2 3) :
    -4 ≤ r.Y - (r.M - 1 + (-1 + (r.M + r.M - 2 * r.T))) + (r.d - r.n) := by
  normalize_fact b0 0 0

private theorem fact233 {r : Register} (b0 : Inside true r (-1) true 2 3) :
    -4 ≤ r.X - (r.M - r.T + (r.M - r.T + -1)) + r.n := by
  normalize_fact b0 2 0

private theorem fact234 {r : Register} (b0 : Inside true r (-1) true 2 3) :
    r.X - (r.M - r.T + (r.M - r.T + -1)) + (r.d + -r.n) ≤ r.T + r.T - r.M + 4 := by
  normalize_fact b0 3 0

private theorem fact235 {r : Register} (b0 : Inside true r (-1) true 2 0) :
    -3 < r.X - r.M + r.n ∨ r.Y - r.M + (-r.d - r.n) ≤ -(3 * (2 * r.T)) := by
  normalize_fact b0 2 2

private theorem fact236 {r : Register} (b0 : Frame true r (-1) true 2) :
    4 * (r.d + r.n) + 2 * (r.d - r.n) ≤ 2 * (2 * r.T - r.M) := by
  normalize_fact b0.regular.oddSize

private theorem fact237 {r : Register} (b0 : Inside true r (-1) true 2 1) :
    r.Y ≤ r.M + 4 + (r.M - 1) := by
  normalize_fact b0 1 0

private theorem fact238 {r : Register} (b0 : Inside true r (-1) true 2 1) :
    r.X - (r.M - r.T) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

private theorem fact239 {r : Register} (b0 : Frame true r (-1) true 2) :
    2 * r.d ≤ 2 * (2 * r.n - r.g) + r.f := by
  normalize_fact b0.regular.evenSector.2

private theorem fact240 {r : Register} (b0 : Frame true r (-1) true 2) :
    2 * r.f ≤ 2 * (2 * r.g - 2 * r.n) + 2 * r.d := by
  normalize_fact b0.regular.oddSector.2

private theorem fact241 {r : Register} (b0 : Inside true r (-1) true 2 2) :
    r.X - (r.M - r.T + 1 + (r.T - r.M)) + (r.d + -r.n) ≤ r.T := by
  normalize_fact b0 3 0

end

private theorem directEvenLowFace0 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (b0 : level true r 1 false≤ -3) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact2 b0; have f3 := fact3 s
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directEvenLowFace1 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (b0 : level true r 1 false≤(-2)) : False := by
  have f0 := fact0 h; have f1 := fact1 h; have f2 := fact4 b0; have f3 := fact3 s
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directEvenLowFace2 {r : Register}
    (b0 : level true r 1 false≤(-1))
    (b2 : (-1)≤level true r 1 false) : False := by
  have f0 := fact5 b0; have f1 := fact6 b2; clear * - f0 f1
  all_goals omega

private theorem directEvenLowFace3 {r : Register}
    (h : Frame true r 1 false 0)
    (s : Inside true r 1 false 0 0)
    (b0 : level true r 1 false≤0) : False := by
  have f0 := fact0 h; have f1 := fact7 h; have f2 := fact8 h; have f3 := fact9 b0
  have f4 := fact3 s; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem directEvenLowFace4 {r : Register}
    (b0 : level true r 1 false≤1)
    (b2 : 1≤level true r 1 false) : False := by
  have f0 := fact10 b0; have f1 := fact11 b2; clear * - f0 f1
  all_goals omega

private theorem directEvenLowFace5 {r : Register}
    (h : Frame true r 1 false 0)
    (p : Inside true r 1 false 0 1)
    (b0 : 2*(width true r)≤signed true r 1 false) : False := by
  have f0 := fact12 h; have f1 := fact13 h; have f2 := fact7 h; have f3 := fact8 h
  have f4 := fact14 b0; have f5 := fact15 p; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directEvenLowFace6 {r : Register}
    (h : Frame true r 1 false 0)
    (g : Inside true r 1 false 0 3)
    (b0 : 2*(width true r)≤signed true r 1 false) : False := by
  have f0 := fact12 h; have f1 := fact13 h; have f2 := fact7 h; have f3 := fact8 h
  have f4 := fact14 b0; have f5 := fact16 g; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directEvenLow {r : Register} (h : Frame true r 1 false 0) :
    let P := fun i => (shape true r 1 i).contains r false 0
    P 0 → (P 1 ∨ P 2) → P 3 → signed true r 1 false<(level true r 1 false)*(width true r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width true r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width true r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact directEvenLowFace0 h s b0
    · intro b0 _ _; exact directEvenLowFace1 h s b0
    · intro b0 _ b2; exact directEvenLowFace2 b0 b2
    · intro b0 _ _; exact directEvenLowFace3 h s b0
    · intro b0 _ b2; exact directEvenLowFace4 b0 b2
    · intro b0 _; exact directEvenLowFace5 h p b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact directEvenLowFace0 h s b0
    · intro b0 _ _; exact directEvenLowFace1 h s b0
    · intro b0 _ b2; exact directEvenLowFace2 b0 b2
    · intro b0 _ _; exact directEvenLowFace3 h s b0
    · intro b0 _ b2; exact directEvenLowFace4 b0 b2
    · intro b0 _; exact directEvenLowFace6 h g b0

private theorem directEvenMiddleFace0 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (b0 : level true r 1 false≤ -3) : False := by
  have f0 := fact17 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact20 h
  have f4 := fact21 h; have f5 := fact2 b0; have f6 := fact22 s; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenMiddleFace1 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (b0 : level true r 1 false≤(-2)) : False := by
  have f0 := fact17 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact23 h
  have f4 := fact20 h; have f5 := fact21 h; have f6 := fact4 b0; have f7 := fact22 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace2 {r : Register}
    (b0 : level true r 1 false≤(-1))
    (b2 : (-1)≤level true r 1 false) : False := by
  have f0 := fact5 b0; have f1 := fact6 b2; clear * - f0 f1
  all_goals omega

private theorem directEvenMiddleFace3 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 1)
    (b0 : level true r 1 false≤0) : False := by
  have f0 := fact17 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact23 h
  have f4 := fact20 h; have f5 := fact21 h; have f6 := fact9 b0; have f7 := fact24 s
  have f8 := fact25 p; have f9 := fact26 p; have f10 := fact27 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem directEvenMiddleFace4 {r : Register}
    (b0 : level true r 1 false≤1)
    (b2 : 1≤level true r 1 false) : False := by
  have f0 := fact10 b0; have f1 := fact11 b2; clear * - f0 f1
  all_goals omega

private theorem directEvenMiddleFace5 {r : Register}
    (h : Frame true r 1 false 1)
    (p : Inside true r 1 false 1 1)
    (b0 : 2*(width true r)≤signed true r 1 false) : False := by
  have f0 := fact17 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact23 h
  have f4 := fact20 h; have f5 := fact21 h; have f6 := fact14 b0; have f7 := fact28 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace6 {r : Register}
    (h : Frame true r 1 false 1)
    (s : Inside true r 1 false 1 0)
    (p : Inside true r 1 false 1 2) : False := by
  have f0 := fact17 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact29 h
  have f4 := fact20 h; have f5 := fact21 h; have f6 := fact22 s; have f7 := fact30 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddleFace7 {r : Register}
    (h : Frame true r 1 false 1)
    (g : Inside true r 1 false 1 3)
    (b0 : 2*(width true r)≤signed true r 1 false) : False := by
  have f0 := fact17 h; have f1 := fact18 h; have f2 := fact19 h; have f3 := fact23 h
  have f4 := fact20 h; have f5 := fact21 h; have f6 := fact14 b0; have f7 := fact31 g
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directEvenMiddle {r : Register} (h : Frame true r 1 false 1) :
    let P := fun i => (shape true r 1 i).contains r false 1
    P 0 → (P 1 ∨ P 2) → P 3 → signed true r 1 false<(level true r 1 false)*(width true r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width true r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width true r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact directEvenMiddleFace0 h s b0
    · intro b0 _ _; exact directEvenMiddleFace1 h s b0
    · intro b0 _ b2; exact directEvenMiddleFace2 b0 b2
    · intro b0 _ _; exact directEvenMiddleFace3 h s p b0
    · intro b0 _ b2; exact directEvenMiddleFace4 b0 b2
    · intro b0 _; exact directEvenMiddleFace5 h p b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact directEvenMiddleFace0 h s b0
    · intro b0 _ _; exact directEvenMiddleFace1 h s b0
    · intro b0 _ b2; exact directEvenMiddleFace2 b0 b2
    · intro _ _ _; exact directEvenMiddleFace6 h s p
    · intro b0 _ b2; exact directEvenMiddleFace4 b0 b2
    · intro b0 _; exact directEvenMiddleFace7 h g b0

private theorem directEvenHighFace0 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (b0 : level true r 1 false≤ -3) : False := by
  have f0 := fact32 h; have f1 := fact33 h; have f2 := fact2 b0; have f3 := fact34 s
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directEvenHighFace1 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (b0 : level true r 1 false≤(-2)) : False := by
  have f0 := fact32 h; have f1 := fact33 h; have f2 := fact4 b0; have f3 := fact34 s
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directEvenHighFace2 {r : Register}
    (b0 : level true r 1 false≤(-1))
    (b2 : (-1)≤level true r 1 false) : False := by
  have f0 := fact5 b0; have f1 := fact6 b2; clear * - f0 f1
  all_goals omega

private theorem directEvenHighFace3 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (p : Inside true r 1 false 2 1)
    (b0 : level true r 1 false≤0) : False := by
  have f0 := fact35 h; have f1 := fact32 h; have f2 := fact33 h; have f3 := fact9 b0
  have f4 := fact36 s; have f5 := fact37 p; have f6 := fact38 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace4 {r : Register}
    (b0 : level true r 1 false≤1)
    (b2 : 1≤level true r 1 false) : False := by
  have f0 := fact10 b0; have f1 := fact11 b2; clear * - f0 f1
  all_goals omega

private theorem directEvenHighFace5 {r : Register}
    (h : Frame true r 1 false 2)
    (p : Inside true r 1 false 2 1)
    (b0 : 2*(width true r)≤signed true r 1 false) : False := by
  have f0 := fact32 h; have f1 := fact33 h; have f2 := fact14 b0; have f3 := fact39 p
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directEvenHighFace6 {r : Register}
    (h : Frame true r 1 false 2)
    (s : Inside true r 1 false 2 0)
    (p : Inside true r 1 false 2 2) : False := by
  have f0 := fact32 h; have f1 := fact40 h; have f2 := fact41 h; have f3 := fact33 h
  have f4 := fact42 h; have f5 := fact34 s; have f6 := fact43 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directEvenHighFace7 {r : Register}
    (h : Frame true r 1 false 2)
    (g : Inside true r 1 false 2 3)
    (b0 : 2*(width true r)≤signed true r 1 false) : False := by
  have f0 := fact32 h; have f1 := fact33 h; have f2 := fact14 b0; have f3 := fact44 g
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directEvenHigh {r : Register} (h : Frame true r 1 false 2) :
    let P := fun i => (shape true r 1 i).contains r false 2
    P 0 → (P 1 ∨ P 2) → P 3 → signed true r 1 false<(level true r 1 false)*(width true r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width true r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width true r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact directEvenHighFace0 h s b0
    · intro b0 _ _; exact directEvenHighFace1 h s b0
    · intro b0 _ b2; exact directEvenHighFace2 b0 b2
    · intro b0 _ _; exact directEvenHighFace3 h s p b0
    · intro b0 _ b2; exact directEvenHighFace4 b0 b2
    · intro b0 _; exact directEvenHighFace5 h p b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact directEvenHighFace0 h s b0
    · intro b0 _ _; exact directEvenHighFace1 h s b0
    · intro b0 _ b2; exact directEvenHighFace2 b0 b2
    · intro _ _ _; exact directEvenHighFace6 h s p
    · intro b0 _ b2; exact directEvenHighFace4 b0 b2
    · intro b0 _; exact directEvenHighFace7 h g b0

private theorem directOddLowFace0 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (b0 : level true r 1 true≤ -3) : False := by
  have f0 := fact45 h; have f1 := fact46 h; have f2 := fact47 b0; have f3 := fact48 s
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directOddLowFace1 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Inside true r 1 true 0 3)
    (b0 : level true r 1 true≤(-2)) : False := by
  have f0 := fact49 h; have f1 := fact45 h; have f2 := fact46 h; have f3 := fact50 b0
  have f4 := fact51 s; have f5 := fact52 p; have f6 := fact53 g; have f7 := fact54 g
  have f8 := fact55 g; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directOddLowFace2 {r : Register}
    (b0 : level true r 1 true≤(-1))
    (b2 : (-1)≤level true r 1 true) : False := by
  have f0 := fact56 b0; have f1 := fact57 b2; clear * - f0 f1
  all_goals omega

private theorem directOddLowFace3 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Inside true r 1 true 0 3)
    (b0 : level true r 1 true≤0) : False := by
  have f0 := fact49 h; have f1 := fact45 h; have f2 := fact46 h; have f3 := fact58 b0
  have f4 := fact59 s; have f5 := fact52 p; have f6 := fact53 g; have f7 := fact54 g
  have f8 := fact55 g; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem directOddLowFace4 {r : Register}
    (b0 : level true r 1 true≤1)
    (b2 : 1≤level true r 1 true) : False := by
  have f0 := fact60 b0; have f1 := fact61 b2; clear * - f0 f1
  all_goals omega

private theorem directOddLowFace5 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 1)
    (g : Inside true r 1 true 0 3)
    (b0 : 2*(width true r)≤signed true r 1 true) : False := by
  have f0 := fact49 h; have f1 := fact45 h; have f2 := fact46 h; have f3 := fact62 h
  have f4 := fact63 b0; have f5 := fact64 s; have f6 := fact65 s; have f7 := fact66 s
  have f8 := fact67 p; have f9 := fact68 p; have f10 := fact52 p; have f11 := fact53 g
  have f12 := fact54 g; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12
  all_goals omega

private theorem directOddLowFace6 {r : Register}
    (h : Frame true r 1 true 0)
    (s : Inside true r 1 true 0 0)
    (p : Inside true r 1 true 0 2) : False := by
  have f0 := fact69 h; have f1 := fact49 h; have f2 := fact45 h; have f3 := fact70 h
  have f4 := fact46 h; have f5 := fact48 s; have f6 := fact71 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace7 {r : Register}
    (h : Frame true r 1 true 0)
    (p : Inside true r 1 true 0 2)
    (g : Inside true r 1 true 0 3)
    (b2 : 0≤level true r 1 true) : False := by
  have f0 := fact49 h; have f1 := fact45 h; have f2 := fact46 h; have f3 := fact72 b2
  have f4 := fact73 p; have f5 := fact71 p; have f6 := fact74 g; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddLowFace8 {r : Register}
    (h : Frame true r 1 true 0)
    (p : Inside true r 1 true 0 2)
    (g : Inside true r 1 true 0 3)
    (b1 : 2≤level true r 1 true) : False := by
  have f0 := fact49 h; have f1 := fact45 h; have f2 := fact46 h; have f3 := fact75 b1
  have f4 := fact71 p; have f5 := fact54 g; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem directOddLow {r : Register} (h : Frame true r 1 true 0) :
    let P := fun i => (shape true r 1 i).contains r true 0
    P 0 → (P 1 ∨ P 2) → P 3 → signed true r 1 true<(level true r 1 true)*(width true r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width true r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width true r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact directOddLowFace0 h s b0
    · intro b0 _ _; exact directOddLowFace1 h s p g b0
    · intro b0 _ b2; exact directOddLowFace2 b0 b2
    · intro b0 _ _; exact directOddLowFace3 h s p g b0
    · intro b0 _ b2; exact directOddLowFace4 b0 b2
    · intro b0 _; exact directOddLowFace5 h s p g b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact directOddLowFace0 h s b0
    · intro _ _ _; exact directOddLowFace6 h s p
    · intro b0 _ b2; exact directOddLowFace2 b0 b2
    · intro _ _ b2; exact directOddLowFace7 h p g b2
    · intro b0 _ b2; exact directOddLowFace4 b0 b2
    · intro _ b1; exact directOddLowFace8 h p g b1

private theorem directOddMiddleFace0 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (b0 : level true r 1 true≤ -3) : False := by
  have f0 := fact76 h; have f1 := fact77 h; have f2 := fact78 h; have f3 := fact79 h
  have f4 := fact80 h; have f5 := fact81 h; have f6 := fact47 b0; have f7 := fact82 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddleFace1 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (b0 : level true r 1 true≤(-2)) : False := by
  have f0 := fact76 h; have f1 := fact77 h; have f2 := fact78 h; have f3 := fact79 h
  have f4 := fact80 h; have f5 := fact81 h; have f6 := fact50 b0; have f7 := fact83 s
  have f8 := fact84 p; have f9 := fact85 p; have f10 := fact86 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem directOddMiddleFace2 {r : Register}
    (b0 : level true r 1 true≤(-1))
    (b2 : (-1)≤level true r 1 true) : False := by
  have f0 := fact56 b0; have f1 := fact57 b2; clear * - f0 f1
  all_goals omega

private theorem directOddMiddleFace3 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (b0 : level true r 1 true≤0) : False := by
  have f0 := fact76 h; have f1 := fact77 h; have f2 := fact78 h; have f3 := fact79 h
  have f4 := fact80 h; have f5 := fact81 h; have f6 := fact58 b0; have f7 := fact87 s
  have f8 := fact84 p; have f9 := fact86 p; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem directOddMiddleFace4 {r : Register}
    (b0 : level true r 1 true≤1)
    (b2 : 1≤level true r 1 true) : False := by
  have f0 := fact60 b0; have f1 := fact61 b2; clear * - f0 f1
  all_goals omega

private theorem directOddMiddleFace5 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 1)
    (g : Inside true r 1 true 1 3)
    (b0 : 2*(width true r)≤signed true r 1 true) : False := by
  have bd0 := h.regular.evenSector.1
  have bd1 := h.regular.evenSize
  have bd2 := h.regular.oddSector.1
  have bd3 := h.regular.oddSize
  have bd4 := h.regular.scaleParity
  have bd5 := gap h 3 1 0 (-1)
  have bd6 := b0
  have bd7 := s 3 4
  have bd8 := s 3 5
  have bd9 := p 1 4
  have bd10 := p 2 0
  have bd11 := p 3 0
  have bd12 := g 3 0
  clear * - bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  norm_num [level,signed,width,testPoint,doubleX,pixel,right,shape,block,corner,directions,
    AltParentSharedFrame.shape,AltParentSharedFrame.block,orientation,Shape.probe,Shape.line,Probe.line,Line.fact,
    bias,displacement,oldOdd,oldEven,inSector,Fin.ext_iff,Prod.smul_mk,FLatticePaper.Farey.mulI] at bd0 bd1 bd2 bd3 bd4 bd5 bd6 bd7 bd8 bd9 bd10 bd11 bd12
  all_goals
    rcases (show r.n ≤ -1 ∨ r.n = 0 ∨ r.n = 1 ∨ r.n = 2 ∨ 3 ≤ r.n by omega) with hn|hn|hn|hn|hn <;>
    rcases (show r.g ≤ -1 ∨ r.g = 0 ∨ r.g = 1 ∨ r.g = 2 ∨ 3 ≤ r.g by omega) with hg|hg|hg|hg|hg <;>
    omega

private theorem directOddMiddleFace6 {r : Register}
    (h : Frame true r 1 true 1)
    (s : Inside true r 1 true 1 0)
    (p : Inside true r 1 true 1 2) : False := by
  have f0 := fact76 h; have f1 := fact77 h; have f2 := fact78 h; have f3 := fact88 h
  have f4 := fact80 h; have f5 := fact81 h; have f6 := fact82 s; have f7 := fact89 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem directOddMiddle {r : Register} (h : Frame true r 1 true 1) :
    let P := fun i => (shape true r 1 i).contains r true 1
    P 0 → (P 1 ∨ P 2) → P 3 → signed true r 1 true<(level true r 1 true)*(width true r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width true r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width true r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact directOddMiddleFace0 h s b0
    · intro b0 _ _; exact directOddMiddleFace1 h s p b0
    · intro b0 _ b2; exact directOddMiddleFace2 b0 b2
    · intro b0 _ _; exact directOddMiddleFace3 h s p b0
    · intro b0 _ b2; exact directOddMiddleFace4 b0 b2
    · intro b0 _; exact directOddMiddleFace5 h s p g b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact directOddMiddleFace0 h s b0
    · intro _ _ _; exact directOddMiddleFace6 h s p
    · intro b0 _ b2; exact directOddMiddleFace2 b0 b2
    · intro _ _ _; exact directOddMiddleFace6 h s p
    · intro b0 _ b2; exact directOddMiddleFace4 b0 b2
    · intro _ _; exact directOddMiddleFace6 h s p

private theorem directOddHighFace0 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (b0 : level true r 1 true≤ -3) : False := by
  have f0 := fact90 h; have f1 := fact91 h; have f2 := fact47 b0; have f3 := fact92 s
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directOddHighFace1 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (b0 : level true r 1 true≤(-2)) : False := by
  have f0 := fact90 h; have f1 := fact91 h; have f2 := fact50 b0; have f3 := fact92 s
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem directOddHighFace2 {r : Register}
    (b0 : level true r 1 true≤(-1))
    (b2 : (-1)≤level true r 1 true) : False := by
  have f0 := fact56 b0; have f1 := fact57 b2; clear * - f0 f1
  all_goals omega

private theorem directOddHighFace3 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Inside true r 1 true 2 3)
    (b0 : level true r 1 true≤0)
    (b2 : 0≤level true r 1 true) : False := by
  have f0 := fact90 h; have f1 := fact91 h; have f2 := fact93 h; have f3 := fact58 b0
  have f4 := fact72 b2; have f5 := fact94 s; have f6 := fact95 p; have f7 := fact96 g
  have f8 := fact97 g; have f9 := fact98 g; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
  all_goals omega

private theorem directOddHighFace4 {r : Register}
    (b0 : level true r 1 true≤1)
    (b2 : 1≤level true r 1 true) : False := by
  have f0 := fact60 b0; have f1 := fact61 b2; clear * - f0 f1
  all_goals omega

private theorem directOddHighFace5 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 1)
    (g : Inside true r 1 true 2 3)
    (b0 : 2*(width true r)≤signed true r 1 true)
    (b1 : 2≤level true r 1 true) : False := by
  have f0 := fact99 h; have f1 := fact90 h; have f2 := fact100 h; have f3 := fact101 h
  have f4 := fact102 h; have f5 := fact91 h; have f6 := fact103 h; have f7 := fact104 h
  have f8 := fact105 h; have f9 := fact93 h; have f10 := fact106 h; have f11 := fact107 h
  have f12 := fact108 h; have f13 := fact63 b0; have f14 := fact75 b1; have f15 := fact109 s
  have f16 := fact110 s; have f17 := fact111 s; have f18 := fact112 s; have f19 := fact113 p
  have f20 := fact95 p; have f21 := fact114 p; have f22 := fact115 p; have f23 := fact116 p
  have f24 := fact117 p; have f25 := fact96 g; have f26 := fact97 g; have f27 := fact118 g
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23
    f24 f25 f26 f27
  all_goals omega

private theorem directOddHighFace6 {r : Register}
    (h : Frame true r 1 true 2)
    (s : Inside true r 1 true 2 0)
    (p : Inside true r 1 true 2 2) : False := by
  have f0 := fact90 h; have f1 := fact100 h; have f2 := fact101 h; have f3 := fact91 h
  have f4 := fact103 h; have f5 := fact92 s; have f6 := fact119 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem directOddHigh {r : Register} (h : Frame true r 1 true 2) :
    let P := fun i => (shape true r 1 i).contains r true 2
    P 0 → (P 1 ∨ P 2) → P 3 → signed true r 1 true<(level true r 1 true)*(width true r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width true r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width true r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact directOddHighFace0 h s b0
    · intro b0 _ _; exact directOddHighFace1 h s b0
    · intro b0 _ b2; exact directOddHighFace2 b0 b2
    · intro b0 _ b2; exact directOddHighFace3 h s p g b0 b2
    · intro b0 _ b2; exact directOddHighFace4 b0 b2
    · intro b0 b1; exact directOddHighFace5 h s p g b0 b1
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact directOddHighFace0 h s b0
    · intro b0 _ _; exact directOddHighFace1 h s b0
    · intro b0 _ b2; exact directOddHighFace2 b0 b2
    · intro _ _ _; exact directOddHighFace6 h s p
    · intro b0 _ b2; exact directOddHighFace4 b0 b2
    · intro _ _; exact directOddHighFace6 h s p

private theorem reverseEvenLowFace0 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (b0 : level true r (-1) false≤ -3) : False := by
  have f0 := fact120 h; have f1 := fact121 h; have f2 := fact122 b0; have f3 := fact123 s
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem reverseEvenLowFace1 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (b0 : level true r (-1) false≤(-2)) : False := by
  have f0 := fact120 h; have f1 := fact124 h; have f2 := fact125 h; have f3 := fact126 b0
  have f4 := fact123 s; clear * - f0 f1 f2 f3 f4
  all_goals omega

private theorem reverseEvenLowFace2 {r : Register}
    (b0 : level true r (-1) false≤(-1))
    (b2 : (-1)≤level true r (-1) false) : False := by
  have f0 := fact127 b0; have f1 := fact128 b2; clear * - f0 f1
  all_goals omega

private theorem reverseEvenLowFace3 {r : Register}
    (h : Frame true r (-1) false 0)
    (s : Inside true r (-1) false 0 0)
    (b0 : level true r (-1) false≤0) : False := by
  have f0 := fact120 h; have f1 := fact129 h; have f2 := fact124 h; have f3 := fact125 h
  have f4 := fact130 b0; have f5 := fact123 s; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseEvenLowFace4 {r : Register}
    (b0 : level true r (-1) false≤1)
    (b2 : 1≤level true r (-1) false) : False := by
  have f0 := fact131 b0; have f1 := fact132 b2; clear * - f0 f1
  all_goals omega

private theorem reverseEvenLowFace5 {r : Register}
    (h : Frame true r (-1) false 0)
    (g : Inside true r (-1) false 0 3)
    (b0 : 2*(width true r)≤signed true r (-1) false) : False := by
  have f0 := fact133 h; have f1 := fact134 h; have f2 := fact125 h; have f3 := fact135 b0
  have f4 := fact136 g; have f5 := fact137 g; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseEvenLowFace6 {r : Register}
    (h : Frame true r (-1) false 0)
    (p : Inside true r (-1) false 0 2)
    (g : Inside true r (-1) false 0 3)
    (b2 : 0≤level true r (-1) false) : False := by
  have f0 := fact138 h; have f1 := fact133 h; have f2 := fact125 h; have f3 := fact139 b2
  have f4 := fact140 p; have f5 := fact141 p; have f6 := fact137 g; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenLow {r : Register} (h : Frame true r (-1) false 0) :
    let P := fun i => (shape true r (-1) i).contains r false 0
    P 0 → (P 1 ∨ P 2) → P 3 → signed true r (-1) false<(level true r (-1) false)*(width true r) :=
      by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width true r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width true r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact reverseEvenLowFace0 h s b0
    · intro b0 _ _; exact reverseEvenLowFace1 h s b0
    · intro b0 _ b2; exact reverseEvenLowFace2 b0 b2
    · intro b0 _ _; exact reverseEvenLowFace3 h s b0
    · intro b0 _ b2; exact reverseEvenLowFace4 b0 b2
    · intro b0 _; exact reverseEvenLowFace5 h g b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact reverseEvenLowFace0 h s b0
    · intro b0 _ _; exact reverseEvenLowFace1 h s b0
    · intro b0 _ b2; exact reverseEvenLowFace2 b0 b2
    · intro _ _ b2; exact reverseEvenLowFace6 h p g b2
    · intro b0 _ b2; exact reverseEvenLowFace4 b0 b2
    · intro b0 _; exact reverseEvenLowFace5 h g b0

private theorem reverseEvenMiddleFace0 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (b0 : level true r (-1) false≤ -3) : False := by
  have f0 := fact142 h; have f1 := fact143 h; have f2 := fact144 h; have f3 := fact145 h
  have f4 := fact146 h; have f5 := fact147 h; have f6 := fact122 b0; have f7 := fact148 s
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace1 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (b0 : level true r (-1) false≤(-2)) : False := by
  have f0 := fact142 h; have f1 := fact143 h; have f2 := fact144 h; have f3 := fact145 h
  have f4 := fact146 h; have f5 := fact147 h; have f6 := fact126 b0; have f7 := fact149 s
  have f8 := fact150 p; have f9 := fact151 p; have f10 := fact152 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem reverseEvenMiddleFace2 {r : Register}
    (b0 : level true r (-1) false≤(-1))
    (b2 : (-1)≤level true r (-1) false) : False := by
  have f0 := fact127 b0; have f1 := fact128 b2; clear * - f0 f1
  all_goals omega

private theorem reverseEvenMiddleFace3 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 1)
    (b0 : level true r (-1) false≤0) : False := by
  have f0 := fact142 h; have f1 := fact143 h; have f2 := fact144 h; have f3 := fact145 h
  have f4 := fact146 h; have f5 := fact147 h; have f6 := fact130 b0; have f7 := fact153 s
  have f8 := fact150 p; have f9 := fact151 p; have f10 := fact152 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem reverseEvenMiddleFace4 {r : Register}
    (b0 : level true r (-1) false≤1)
    (b2 : 1≤level true r (-1) false) : False := by
  have f0 := fact131 b0; have f1 := fact132 b2; clear * - f0 f1
  all_goals omega

private theorem reverseEvenMiddleFace5 {r : Register}
    (h : Frame true r (-1) false 1)
    (g : Inside true r (-1) false 1 3)
    (b0 : 2*(width true r)≤signed true r (-1) false) : False := by
  have f0 := fact154 h; have f1 := fact143 h; have f2 := fact144 h; have f3 := fact146 h
  have f4 := fact147 h; have f5 := fact155 h; have f6 := fact135 b0; have f7 := fact156 g
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddleFace6 {r : Register}
    (h : Frame true r (-1) false 1)
    (s : Inside true r (-1) false 1 0)
    (p : Inside true r (-1) false 1 2) : False := by
  have f0 := fact142 h; have f1 := fact143 h; have f2 := fact144 h; have f3 := fact157 h
  have f4 := fact146 h; have f5 := fact147 h; have f6 := fact148 s; have f7 := fact158 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseEvenMiddle {r : Register} (h : Frame true r (-1) false 1) :
    let P := fun i => (shape true r (-1) i).contains r false 1
    P 0 → (P 1 ∨ P 2) → P 3 → signed true r (-1) false<(level true r (-1) false)*(width true r) :=
      by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width true r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width true r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact reverseEvenMiddleFace0 h s b0
    · intro b0 _ _; exact reverseEvenMiddleFace1 h s p b0
    · intro b0 _ b2; exact reverseEvenMiddleFace2 b0 b2
    · intro b0 _ _; exact reverseEvenMiddleFace3 h s p b0
    · intro b0 _ b2; exact reverseEvenMiddleFace4 b0 b2
    · intro b0 _; exact reverseEvenMiddleFace5 h g b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact reverseEvenMiddleFace0 h s b0
    · intro _ _ _; exact reverseEvenMiddleFace6 h s p
    · intro b0 _ b2; exact reverseEvenMiddleFace2 b0 b2
    · intro _ _ _; exact reverseEvenMiddleFace6 h s p
    · intro b0 _ b2; exact reverseEvenMiddleFace4 b0 b2
    · intro _ _; exact reverseEvenMiddleFace6 h s p

private theorem reverseEvenHighFace0 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (b0 : level true r (-1) false≤ -3) : False := by
  have f0 := fact159 h; have f1 := fact160 h; have f2 := fact122 b0; have f3 := fact161 s
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem reverseEvenHighFace1 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (g : Inside true r (-1) false 2 3)
    (b0 : level true r (-1) false≤(-2)) : False := by
  have f0 := fact159 h; have f1 := fact162 h; have f2 := fact160 h; have f3 := fact126 b0
  have f4 := fact163 s; have f5 := fact164 p; have f6 := fact165 p; have f7 := fact166 g
  have f8 := fact167 g; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseEvenHighFace2 {r : Register}
    (b0 : level true r (-1) false≤(-1))
    (b2 : (-1)≤level true r (-1) false) : False := by
  have f0 := fact127 b0; have f1 := fact128 b2; clear * - f0 f1
  all_goals omega

private theorem reverseEvenHighFace3 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 1)
    (b0 : level true r (-1) false≤0)
    (b2 : 0≤level true r (-1) false) : False := by
  have f0 := fact159 h; have f1 := fact162 h; have f2 := fact160 h; have f3 := fact168 h
  have f4 := fact169 h; have f5 := fact130 b0; have f6 := fact139 b2; have f7 := fact170 s
  have f8 := fact171 p; have f9 := fact164 p; have f10 := fact165 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem reverseEvenHighFace4 {r : Register}
    (b0 : level true r (-1) false≤1)
    (b2 : 1≤level true r (-1) false) : False := by
  have f0 := fact131 b0; have f1 := fact132 b2; clear * - f0 f1
  all_goals omega

private theorem reverseEvenHighFace5 {r : Register}
    (h : Frame true r (-1) false 2)
    (g : Inside true r (-1) false 2 3)
    (b0 : 2*(width true r)≤signed true r (-1) false) : False := by
  have f0 := fact159 h; have f1 := fact172 h; have f2 := fact160 h; have f3 := fact173 h
  have f4 := fact168 h; have f5 := fact135 b0; have f6 := fact174 g; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHighFace6 {r : Register}
    (h : Frame true r (-1) false 2)
    (s : Inside true r (-1) false 2 0)
    (p : Inside true r (-1) false 2 2) : False := by
  have f0 := fact159 h; have f1 := fact172 h; have f2 := fact162 h; have f3 := fact160 h
  have f4 := fact173 h; have f5 := fact161 s; have f6 := fact175 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseEvenHigh {r : Register} (h : Frame true r (-1) false 2) :
    let P := fun i => (shape true r (-1) i).contains r false 2
    P 0 → (P 1 ∨ P 2) → P 3 → signed true r (-1) false<(level true r (-1) false)*(width true r) :=
      by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width true r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width true r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact reverseEvenHighFace0 h s b0
    · intro b0 _ _; exact reverseEvenHighFace1 h s p g b0
    · intro b0 _ b2; exact reverseEvenHighFace2 b0 b2
    · intro b0 _ b2; exact reverseEvenHighFace3 h s p b0 b2
    · intro b0 _ b2; exact reverseEvenHighFace4 b0 b2
    · intro b0 _; exact reverseEvenHighFace5 h g b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact reverseEvenHighFace0 h s b0
    · intro _ _ _; exact reverseEvenHighFace6 h s p
    · intro b0 _ b2; exact reverseEvenHighFace2 b0 b2
    · intro _ _ _; exact reverseEvenHighFace6 h s p
    · intro b0 _ b2; exact reverseEvenHighFace4 b0 b2
    · intro _ _; exact reverseEvenHighFace6 h s p

private theorem reverseOddLowFace0 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (b0 : level true r (-1) true≤ -3) : False := by
  have f0 := fact176 h; have f1 := fact177 h; have f2 := fact178 h; have f3 := fact179 b0
  have f4 := fact180 s; have f5 := fact181 p; have f6 := fact182 p; have f7 := fact183 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddLowFace1 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (b0 : level true r (-1) true≤(-2)) : False := by
  have f0 := fact176 h; have f1 := fact177 h; have f2 := fact178 h; have f3 := fact184 b0
  have f4 := fact185 s; have f5 := fact181 p; have f6 := fact182 p; have f7 := fact183 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddLowFace2 {r : Register}
    (b0 : level true r (-1) true≤(-1))
    (b2 : (-1)≤level true r (-1) true) : False := by
  have f0 := fact186 b0; have f1 := fact187 b2; clear * - f0 f1
  all_goals omega

private theorem reverseOddLowFace3 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 1)
    (b0 : level true r (-1) true≤0) : False := by
  have f0 := fact176 h; have f1 := fact177 h; have f2 := fact178 h; have f3 := fact188 b0
  have f4 := fact189 s; have f5 := fact181 p; have f6 := fact182 p; have f7 := fact183 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddLowFace4 {r : Register}
    (b0 : level true r (-1) true≤1)
    (b2 : 1≤level true r (-1) true) : False := by
  have f0 := fact190 b0; have f1 := fact191 b2; clear * - f0 f1
  all_goals omega

private theorem reverseOddLowFace5 {r : Register}
    (h : Frame true r (-1) true 0)
    (p : Inside true r (-1) true 0 1)
    (g : Inside true r (-1) true 0 3)
    (b0 : 2*(width true r)≤signed true r (-1) true) : False := by
  have f0 := fact176 h; have f1 := fact192 h; have f2 := fact178 h; have f3 := fact193 b0
  have f4 := fact183 p; have f5 := fact194 g; have f6 := fact195 g; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace6 {r : Register}
    (h : Frame true r (-1) true 0)
    (s : Inside true r (-1) true 0 0)
    (p : Inside true r (-1) true 0 2) : False := by
  have f0 := fact196 h; have f1 := fact197 h; have f2 := fact176 h; have f3 := fact198 h
  have f4 := fact178 h; have f5 := fact199 s; have f6 := fact200 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace7 {r : Register}
    (h : Frame true r (-1) true 0)
    (p : Inside true r (-1) true 0 2)
    (g : Inside true r (-1) true 0 3)
    (b2 : (-2)≤level true r (-1) true) : False := by
  have f0 := fact197 h; have f1 := fact176 h; have f2 := fact178 h; have f3 := fact201 b2
  have f4 := fact202 p; have f5 := fact200 p; have f6 := fact194 g; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddLowFace8 {r : Register}
    (h : Frame true r (-1) true 0)
    (p : Inside true r (-1) true 0 2)
    (g : Inside true r (-1) true 0 3)
    (b2 : 0≤level true r (-1) true) : False := by
  have f0 := fact197 h; have f1 := fact176 h; have f2 := fact178 h; have f3 := fact203 b2
  have f4 := fact200 p; have f5 := fact204 g; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseOddLowFace9 {r : Register}
    (h : Frame true r (-1) true 0)
    (p : Inside true r (-1) true 0 2)
    (g : Inside true r (-1) true 0 3)
    (b0 : 2*(width true r)≤signed true r (-1) true) : False := by
  have f0 := fact176 h; have f1 := fact192 h; have f2 := fact178 h; have f3 := fact193 b0
  have f4 := fact205 p; have f5 := fact200 p; have f6 := fact194 g; have f7 := fact195 g
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddLow {r : Register} (h : Frame true r (-1) true 0) :
    let P := fun i => (shape true r (-1) i).contains r true 0
    P 0 → (P 1 ∨ P 2) → P 3 → signed true r (-1) true<(level true r (-1) true)*(width true r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width true r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width true r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact reverseOddLowFace0 h s p b0
    · intro b0 _ _; exact reverseOddLowFace1 h s p b0
    · intro b0 _ b2; exact reverseOddLowFace2 b0 b2
    · intro b0 _ _; exact reverseOddLowFace3 h s p b0
    · intro b0 _ b2; exact reverseOddLowFace4 b0 b2
    · intro b0 _; exact reverseOddLowFace5 h p g b0
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro _; exact reverseOddLowFace6 h s p
    · intro _ _ b2; exact reverseOddLowFace7 h p g b2
    · intro b0 _ b2; exact reverseOddLowFace2 b0 b2
    · intro _ _ b2; exact reverseOddLowFace8 h p g b2
    · intro b0 _ b2; exact reverseOddLowFace4 b0 b2
    · intro b0 _; exact reverseOddLowFace9 h p g b0

private theorem reverseOddMiddleFace0 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (b0 : level true r (-1) true≤ -3) : False := by
  have f0 := fact206 h; have f1 := fact207 h; have f2 := fact208 h; have f3 := fact209 h
  have f4 := fact210 h; have f5 := fact211 h; have f6 := fact179 b0; have f7 := fact212 s
  have f8 := fact213 p; have f9 := fact214 p; have f10 := fact215 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
  all_goals omega

private theorem reverseOddMiddleFace1 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (b0 : level true r (-1) true≤(-2))
    (b2 : (-2)≤level true r (-1) true) : False := by
  have f0 := fact206 h; have f1 := fact207 h; have f2 := fact208 h; have f3 := fact209 h
  have f4 := fact210 h; have f5 := fact211 h; have f6 := fact184 b0; have f7 := fact201 b2
  have f8 := fact216 s; have f9 := fact217 s; have f10 := fact214 p; have f11 := fact215 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem reverseOddMiddleFace2 {r : Register}
    (b0 : level true r (-1) true≤(-1))
    (b2 : (-1)≤level true r (-1) true) : False := by
  have f0 := fact186 b0; have f1 := fact187 b2; clear * - f0 f1
  all_goals omega

private theorem reverseOddMiddleFace3 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 1)
    (b0 : level true r (-1) true≤0)
    (b2 : 0≤level true r (-1) true) : False := by
  have f0 := fact206 h; have f1 := fact207 h; have f2 := fact208 h; have f3 := fact209 h
  have f4 := fact210 h; have f5 := fact211 h; have f6 := fact188 b0; have f7 := fact203 b2
  have f8 := fact218 s; have f9 := fact213 p; have f10 := fact214 p; have f11 := fact215 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  all_goals omega

private theorem reverseOddMiddleFace4 {r : Register}
    (b0 : level true r (-1) true≤1)
    (b2 : 1≤level true r (-1) true) : False := by
  have f0 := fact190 b0; have f1 := fact191 b2; clear * - f0 f1
  all_goals omega

private theorem reverseOddMiddleFace5 {r : Register}
    (h : Frame true r (-1) true 1)
    (p : Inside true r (-1) true 1 1)
    (g : Inside true r (-1) true 1 3)
    (b0 : 2*(width true r)≤signed true r (-1) true)
    (b1 : 2≤level true r (-1) true) : False := by
  have f0 := fact207 h; have f1 := fact210 h; have f2 := fact219 h; have f3 := fact193 b0
  have f4 := fact220 b1; have f5 := fact215 p; have f6 := fact221 g; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddMiddleFace6 {r : Register}
    (h : Frame true r (-1) true 1)
    (s : Inside true r (-1) true 1 0)
    (p : Inside true r (-1) true 1 2) : False := by
  have f0 := fact206 h; have f1 := fact207 h; have f2 := fact208 h; have f3 := fact222 h
  have f4 := fact210 h; have f5 := fact211 h; have f6 := fact223 s; have f7 := fact224 p
  clear * - f0 f1 f2 f3 f4 f5 f6 f7
  all_goals omega

private theorem reverseOddMiddleFace7 {r : Register}
    (h : Frame true r (-1) true 1)
    (p : Inside true r (-1) true 1 2)
    (g : Inside true r (-1) true 1 3)
    (b0 : 2*(width true r)≤signed true r (-1) true)
    (b1 : 2≤level true r (-1) true) : False := by
  have f0 := fact207 h; have f1 := fact222 h; have f2 := fact209 h; have f3 := fact210 h
  have f4 := fact193 b0; have f5 := fact220 b1; have f6 := fact225 p; have f7 := fact224 p
  have f8 := fact221 g; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseOddMiddle {r : Register} (h : Frame true r (-1) true 1) :
    let P := fun i => (shape true r (-1) i).contains r true 1
    P 0 → (P 1 ∨ P 2) → P 3 → signed true r (-1) true<(level true r (-1) true)*(width true r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width true r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width true r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact reverseOddMiddleFace0 h s p b0
    · intro b0 _ b2; exact reverseOddMiddleFace1 h s p b0 b2
    · intro b0 _ b2; exact reverseOddMiddleFace2 b0 b2
    · intro b0 _ b2; exact reverseOddMiddleFace3 h s p b0 b2
    · intro b0 _ b2; exact reverseOddMiddleFace4 b0 b2
    · intro b0 b1; exact reverseOddMiddleFace5 h p g b0 b1
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro _; exact reverseOddMiddleFace6 h s p
    · intro _ _ _; exact reverseOddMiddleFace6 h s p
    · intro b0 _ b2; exact reverseOddMiddleFace2 b0 b2
    · intro _ _ _; exact reverseOddMiddleFace6 h s p
    · intro b0 _ b2; exact reverseOddMiddleFace4 b0 b2
    · intro b0 b1; exact reverseOddMiddleFace7 h p g b0 b1

private theorem reverseOddHighFace0 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (b0 : level true r (-1) true≤ -3) : False := by
  have f0 := fact226 h; have f1 := fact227 h; have f2 := fact179 b0; have f3 := fact228 s
  clear * - f0 f1 f2 f3
  all_goals omega

private theorem reverseOddHighFace1 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Inside true r (-1) true 2 3)
    (b0 : level true r (-1) true≤(-2)) : False := by
  have f0 := fact226 h; have f1 := fact229 h; have f2 := fact227 h; have f3 := fact184 b0
  have f4 := fact230 s; have f5 := fact231 p; have f6 := fact232 g; have f7 := fact233 g
  have f8 := fact234 g; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseOddHighFace2 {r : Register}
    (b0 : level true r (-1) true≤(-1))
    (b2 : (-1)≤level true r (-1) true) : False := by
  have f0 := fact186 b0; have f1 := fact187 b2; clear * - f0 f1
  all_goals omega

private theorem reverseOddHighFace3 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 1)
    (g : Inside true r (-1) true 2 3)
    (b0 : level true r (-1) true≤0) : False := by
  have f0 := fact226 h; have f1 := fact229 h; have f2 := fact227 h; have f3 := fact188 b0
  have f4 := fact235 s; have f5 := fact231 p; have f6 := fact232 g; have f7 := fact233 g
  have f8 := fact234 g; clear * - f0 f1 f2 f3 f4 f5 f6 f7 f8
  all_goals omega

private theorem reverseOddHighFace4 {r : Register}
    (b0 : level true r (-1) true≤1)
    (b2 : 1≤level true r (-1) true) : False := by
  have f0 := fact190 b0; have f1 := fact191 b2; clear * - f0 f1
  all_goals omega

private theorem reverseOddHighFace5 {r : Register}
    (h : Frame true r (-1) true 2)
    (p : Inside true r (-1) true 2 1)
    (b0 : 2*(width true r)≤signed true r (-1) true)
    (b1 : 2≤level true r (-1) true) : False := by
  have f0 := fact226 h; have f1 := fact227 h; have f2 := fact236 h; have f3 := fact193 b0
  have f4 := fact220 b1; have f5 := fact237 p; have f6 := fact238 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace6 {r : Register}
    (h : Frame true r (-1) true 2)
    (s : Inside true r (-1) true 2 0)
    (p : Inside true r (-1) true 2 2) : False := by
  have f0 := fact226 h; have f1 := fact239 h; have f2 := fact229 h; have f3 := fact227 h
  have f4 := fact240 h; have f5 := fact228 s; have f6 := fact241 p; clear * - f0 f1 f2 f3 f4 f5 f6
  all_goals omega

private theorem reverseOddHighFace7 {r : Register}
    (h : Frame true r (-1) true 2)
    (p : Inside true r (-1) true 2 2)
    (g : Inside true r (-1) true 2 3)
    (b1 : 2≤level true r (-1) true) : False := by
  have f0 := fact226 h; have f1 := fact229 h; have f2 := fact227 h; have f3 := fact220 b1
  have f4 := fact241 p; have f5 := fact234 g; clear * - f0 f1 f2 f3 f4 f5
  all_goals omega

private theorem reverseOddHigh {r : Register} (h : Frame true r (-1) true 2) :
    let P := fun i => (shape true r (-1) i).contains r true 2
    P 0 → (P 1 ∨ P 2) → P 3 → signed true r (-1) true<(level true r (-1) true)*(width true r) := by
  intro _ s halves g
  have valid := AltParentMinusBounds.valid h (by decide)
  have s := Shape.inside_bounds _ _ _ _ (valid 0) s
  have g := Shape.inside_bounds _ _ _ _ (valid 3) g
  have pos : 0≤width true r := by
    have a := h.regular.oddSize
    have b := h.regular.num
    have c := h.regular.den
    change 4*(r.d+r.n)+2*(r.d-r.n)≤2*width true r at a
    omega
  rcases halves with p|p
  · have p := Shape.inside_bounds _ _ _ _ (valid 1) p
    apply of_levels pos
    · intro b0; exact reverseOddHighFace0 h s b0
    · intro b0 _ _; exact reverseOddHighFace1 h s p g b0
    · intro b0 _ b2; exact reverseOddHighFace2 b0 b2
    · intro b0 _ _; exact reverseOddHighFace3 h s p g b0
    · intro b0 _ b2; exact reverseOddHighFace4 b0 b2
    · intro b0 b1; exact reverseOddHighFace5 h p b0 b1
  · have p := Shape.inside_bounds _ _ _ _ (valid 2) p
    apply of_levels pos
    · intro b0; exact reverseOddHighFace0 h s b0
    · intro _ _ _; exact reverseOddHighFace6 h s p
    · intro b0 _ b2; exact reverseOddHighFace2 b0 b2
    · intro _ _ _; exact reverseOddHighFace6 h s p
    · intro b0 _ b2; exact reverseOddHighFace4 b0 b2
    · intro _ b1; exact reverseOddHighFace7 h p g b1

/-- The parity-dependent cutoff for either forward or reversed vertical marks. -/
theorem bound (r : Register) (e : ℤ) (par : Bool) (sec : Fin 3) (h : Frame true r e par sec)
    (sg : e=1 ∨ e= -1) :
    let P := fun i => (shape true r e i).contains r par sec
    P 0 → (P 1 ∨ P 2) → P 3 → signed true r e par<level true r e par*width true r := by
  rcases sg with rfl|rfl <;> cases par <;> fin_cases sec
  exacts [directEvenLow h, directEvenMiddle h, directEvenHigh h, directOddLow h, directOddMiddle h, directOddHigh h, reverseEvenLow h, reverseEvenMiddle h, reverseEvenHigh h, reverseOddLow h, reverseOddMiddle h, reverseOddHigh h]

end FLatticePaper.Tiles.AltParentMinusOneGrade
