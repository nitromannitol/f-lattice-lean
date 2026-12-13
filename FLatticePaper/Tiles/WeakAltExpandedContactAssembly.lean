import FLatticePaper.Tiles.WeakAltExpandedMasks
import FLatticePaper.Tiles.WeakAltExpandedContact
import FLatticePaper.Tiles.WeakAltExpandedRunInduction
import FLatticePaper.Tiles.WeakAltSmallParent
import FLatticePaper.Tiles.WeakAltPartialPair

/-! Actual expanded Q-copy cross contacts and their run of values. -/

namespace FLatticePaper.Tiles.WeakAltExpandedContactAssembly

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.SiteInduction FLatticePaper.Tiles.SiteStrings
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointInduction
open FLatticePaper.Tiles.JointFamilyPaper FLatticePaper.Tiles.SurgicalWeak
open FLatticePaper.Tiles.WeakAltExpandedGrade FLatticePaper.Tiles.WeakAltExpandedMasks
open FLatticePaper.Tiles.WeakAltExpandedContact FLatticePaper.Tiles.WeakAltPartialPair
open FLatticePaper.Tiles.WeakAltPartialPairBridge

/-- The expanded first partial Q-mask in the physical even-child frame. -/
def firstPhysical (w u : Word) : Set Site :=
  {x | x - copyOffset w 0 ∈ expandedFirstMask w u}

/-- The globally reflected expanded mask of kept Q-copy `2`. -/
def oppositePhysical (w u : Word) : Set Site :=
  {x | AltGlueEven.De w - x ∈ firstPhysical w u}

/-- The actual full Q-copy in the same physical frame. -/
def fullPhysical (Q : PartialOdometer) (w : Word) (i : ℕ) : Set Site :=
  {x | x - copyOffset w i ∈ Q.dom}

/-- The global reflection of the first mask is the parent-centred opposite mask at copy `2`. -/
theorem oppositePhysical_iff (w u : Word) (x : Site) :
    x ∈ oppositePhysical w u ↔ centre w - (x - copyOffset w 2) ∈ expandedFirstMask w u := by
  have hoff := WeakAltTrueReflectedCross.reflected_first_offset w
  have he : (AltGlueEven.De w - x) - copyOffset w 0 =
      centre w - (x - copyOffset w 2) := by rw [hoff]; abel
  change (AltGlueEven.De w - x) - copyOffset w 0 ∈ expandedFirstMask w u ↔ _
  rw [he]

/-- A cross contact has two expanded left marks, their exact grade sum, and an odd parent of denominator two. -/
theorem cross_vertical_reduction (f : Word → JSlice) (v u : Word)
    (hw : ¬ Standard.IsBase (v ++ [Digit.three]))
    (hg : GoodBelow paperJointData f (v ++ [Digit.three]).length)
    (hu : (regsAt (v ++ [Digit.three])).2 = some u) (x : Site)
    (hfirst : x ∈ firstPhysical (v ++ [Digit.three]) u)
    (hopp : x ∈ oppositePhysical (v ++ [Digit.three]) u)
    (hfull0 : x ∈ fullPhysical (f u).tEven (v ++ [Digit.three]) 0)
    (hfull2 : x ∈ fullPhysical (f u).tEven (v ++ [Digit.three]) 2) :
    let w := v ++ [Digit.three]
    ∃ y z : Site,
      y ∈ leftMarks u ∧ z ∈ leftMarks u ∧
      y + z = (if phase w = 1 then centre w - relativeOffset w else centre w + relativeOffset w) ∧
      (parentsAt w).odd.den = 2 ∧
      x = (if phase w = 1 then copyOffset w 0 + (centre w - y) else copyOffset w 0 + y) := by
  let w := v ++ [Digit.three]
  let a := copyOffset w 0
  let b := copyOffset w 2
  let C := centre w
  let δ := relativeOffset w
  let r := x - a
  let s := C - (x - b)
  have hδ : b - a = δ := copyOffset_diff w
  have hr : r ∈ expandedFirstMask w u := hfirst
  have hs : s ∈ expandedFirstMask w u := (oppositePhysical_iff w u x).1 hopp
  have hrQ : r ∈ (f u).tEven.dom := hfull0
  have hbQ : x - b ∈ (f u).tEven.dom := hfull2
  have hturn := actual_parent_halfTurn f w u hg hu
  have hparent := (WeakStepAssembly.regsAt_parents w).2 u hu
  have hlu := regsAt_lt w u (Or.inr hu)
  have hdom : (f u).tEven.dom = Standard.evenTile u := by
    rw [(WeakStepAssembly.slice_domains paperJointData f u (hg u hlu).1).2, paper_S]
    rfl
  have hInH (z : Site) (hz : z ∈ (f u).tEven.dom) : InH (parentsAt w).even z := by
    rw [hdom, SubEvenCopy.mem_evenTile_iff] at hz
    change InH (StandardClause.fracEven u) z at hz
    rwa [← hparent] at hz
  rcases hr with hrH | hrV
  · have he : r - δ = x - b := by dsimp [r]; rw [← hδ]; abel
    have hQ : InH (parentsAt w).even (r - δ) := by rw [he]; exact hInH _ hbQ
    exact False.elim (horizontal_window_excluded w u hw hu r hrH hQ)
  rcases hs with hsH | hsV
  · have hQ' : C - r ∈ (f u).tEven.dom := (hturn r).1 hrQ
    have he : s - δ = C - r := by dsimp [s, r]; rw [← hδ]; abel
    have hQ : InH (parentsAt w).even (s - δ) := by rw [he]; exact hInH _ hQ'
    exact False.elim (horizontal_window_excluded w u hw hu s hsH hQ)
  have finish (y z : Site) (hy : y ∈ leftMarks u) (hz : z ∈ leftMarks u)
      (hSum : y + z = if phase w = 1 then C - δ else C + δ)
      (hx : x = if phase w = 1 then a + (C - y) else a + y) :
      ∃ y z : Site, y ∈ leftMarks u ∧ z ∈ leftMarks u ∧
        y + z = (if phase w = 1 then centre w - relativeOffset w else centre w + relativeOffset w) ∧
        (parentsAt w).odd.den = 2 ∧
        x = (if phase w = 1 then copyOffset w 0 + (centre w - y) else copyOffset w 0 + y) := by
    have hsy := left_marks_grade w u hu y hy
    have hsz := left_marks_grade w u hu z hz
    have hsum : sCo (parentsAt w).even y + sCo (parentsAt w).even z =
        sCo (parentsAt w).even (texV1Odd (parentsAt w).odd) + 2 * (parentsAt w).even.num - 4 := by
      rw [← AltShiftGeom.sCo_add, hSum]
      exact vertical_sum_grade w hw
    have hp2 := expanded_contact_small_parent w hw _ _ hsy hsz hsum
    exact ⟨y, z, hy, hz, hSum, hp2, hx⟩
  by_cases hphase : phase w = 1
  · simp only [if_pos hphase] at hrV hsV
    have hy : C - r ∈ leftMarks u := (left_marks_reflection w u hu r).2 hrV
    have hz : C - s ∈ leftMarks u := (left_marks_reflection w u hu s).2 hsV
    have hsum : (C - r) + (C - s) = C - δ := by dsimp [r, s]; rw [← hδ]; abel
    apply finish (C - r) (C - s) hy hz
    · simpa [hphase] using hsum
    · simp only [if_pos hphase]
      dsimp [r]
      abel
  · simp only [if_neg hphase] at hrV hsV
    have hsum : r + s = C + δ := by dsimp [r, s]; rw [← hδ]; abel
    apply finish r s hrV hsV
    · simpa [hphase] using hsum
    · simp only [if_neg hphase]
      dsimp [r]
      abel

/-- The even-first denominator-two child and its even-register source. -/
def evenChild (r : ℕ) : Word := Digit.two :: List.replicate (r + 1) Digit.three

def evenSource (r : ℕ) : Word := Digit.two :: List.replicate r Digit.three

/-- The odd-first denominator-two child and its even-register source. -/
def oddChild (r : ℕ) : Word := Digit.one :: List.replicate (r + 1) Digit.three

def oddSource (r : ℕ) : Word := Digit.one :: List.replicate r Digit.three

/-- Exact scalar and placement data for the even-first small-parent family. -/
theorem even_frame (r : ℕ) :
    StandardClause.fracEven (evenSource r) = ⟨2 * (r : ℤ) + 3, 4 * (r : ℤ) + 5⟩ ∧
    phase (evenChild r) = 0 ∧ copyOffset (evenChild r) 0 = 0 ∧
    centre (evenChild r) + relativeOffset (evenChild r) =
      (1 - 2 * (r : ℤ), 6 * (r : ℤ) + 15) := by
  have hphase : phase (evenChild r) = 0 := by
    simpa [evenChild] using WeakAltSmallParentRegisters.phase_two_three (r + 1)
  have hD := (ClosedPathAlt.altEven_ef (evenChild r) (by omega)).1
  refine ⟨?_, hphase, ?_, ?_⟩
  · ext <;> simp [evenSource, StandardClause.fracEven, WeakAltSmallParentRegisters.parents_two_three,
      Parents.current, Parents.combine] <;> ring
  · simp [copyOffset, AltCorrectedNodeEven.evenCopyIdx, hD]
  · have hph : phase (evenChild r) ≠ 1 := by omega
    simp only [relativeOffset, if_neg hph]
    ext <;> simp [centre, evenChild,
      WeakAltSmallParentRegisters.parents_two_three, texV1Odd, texV1Even, texV2] <;> ring

/-- Exact scalar and placement data for the odd-first small-parent family. -/
theorem odd_frame (r : ℕ) :
    StandardClause.fracEven (oddSource r) = ⟨2 * (r : ℤ) + 3, 4 * (r : ℤ) + 7⟩ ∧
    phase (oddChild r) = 1 ∧ copyOffset (oddChild r) 0 = (4, 2) ∧
    centre (oddChild r) = (2 * (r : ℤ) + 4, 8 * (r : ℤ) + 12) ∧
    centre (oddChild r) - relativeOffset (oddChild r) =
      (3 - 2 * (r : ℤ), 6 * (r : ℤ) + 5) := by
  have hphase : phase (oddChild r) = 1 := by
    simpa [oddChild] using WeakAltSmallParentRegisters.phase_one_three (r + 1)
  have hD := (ClosedPathAlt.altEven_of (oddChild r) hphase).1
  refine ⟨?_, hphase, ?_, ?_, ?_⟩
  · ext <;> simp [oddSource, StandardClause.fracEven, WeakAltSmallParentRegisters.parents_one_three,
      Parents.current, Parents.combine] <;> ring
  · simp only [copyOffset, AltCorrectedNodeEven.evenCopyIdx, hD, List.getD_cons_zero]
    simp [oddChild, WeakAltSmallParentRegisters.parents_one_three, texV1Odd]
  · ext <;> simp [centre, oddChild, WeakAltSmallParentRegisters.parents_one_three,
      texV1Even, texV2] <;> ring
  · simp only [relativeOffset, if_pos hphase]
    ext <;> simp [centre, oddChild,
      WeakAltSmallParentRegisters.parents_one_three, texV1Odd, texV1Even, texV2] <;> ring

/-- Two even-first expanded left marks with the required sum lie on the even physical run. -/
theorem even_left_pair_run (r : ℕ) (y z : Site)
    (hy : y ∈ leftMarks (evenSource r)) (hz : z ∈ leftMarks (evenSource r))
    (hsum : y + z = centre (evenChild r) + relativeOffset (evenChild r)) :
    ∃ j : ℤ, 0 ≤ j ∧ j ≤ 2 * (r : ℤ) - 1 ∧ y = (-j, 9 + 3 * j) := by
  obtain ⟨hfrac, -, -, hcentre⟩ := even_frame r
  obtain ⟨p, hp, rfl⟩ := hy
  obtain ⟨q, hq, rfl⟩ := hz
  have hswap : Standard.swapW (evenSource r) = Digit.three :: List.replicate r Digit.two := by
    simp [Standard.swapW, evenSource, Digit.swapTwoThree]
  have hword : hWordOf (Standard.swapW (evenSource r)) false =
      (List.replicate (2 * (r + 1)) qp).flatten ++ [Letter.p] := by
    rw [hswap, (three_twos_words r).2]
  rw [hword] at hp hq
  rw [hcentre] at hsum
  have hsumx := congrArg Prod.fst hsum
  have hsumy := congrArg Prod.snd hsum
  simp [hfrac] at hsumx hsumy
  have hpair : p + q = (3 * (2 * (r : ℤ) + 3) - 8, 2 * (r : ℤ) + 3) := by
    ext <;> simp [Prod.fst_add, Prod.snd_add] <;> omega
  have hn : 2 * (r : ℤ) + 3 = ((2 * (r + 1) : ℕ) : ℤ) + 1 := by push_cast; ring
  obtain ⟨j, hj0, hjmax, hjpos⟩ := even_first_contact_run (2 * (r + 1)) (by omega)
    (2 * (r : ℤ) + 3) hn p q hp hq hpair
  refine ⟨j, hj0, by omega, ?_⟩
  have hcoord :
      ((StandardClause.fracEven (evenSource r)).num + 1 - (StandardClause.fracEven (evenSource r)).den + p.2,
        (StandardClause.fracEven (evenSource r)).num + (StandardClause.fracEven (evenSource r)).den - p.1) =
      (2 - (2 * (r : ℤ) + 3) + p.2, 3 * (2 * (r : ℤ) + 3) - 1 - p.1) := by
    rw [hfrac]
    ext <;> simp <;> ring
  rw [hcoord]
  exact hjpos

/-- The short child `23` has no expanded cross contact of the two vertical masks. -/
theorem even_short_no_left_pair (y z : Site)
    (hy : y ∈ leftMarks (evenSource 0)) (hz : z ∈ leftMarks (evenSource 0))
    (hsum : y + z = centre (evenChild 0) + relativeOffset (evenChild 0)) : False := by
  obtain ⟨j, hj0, hjmax, -⟩ := even_left_pair_run 0 y z hy hz hsum
  omega

/-- Two odd-first expanded left marks with the required sum lie on the odd physical run. -/
theorem odd_left_pair_run (r : ℕ) (y z : Site)
    (hy : y ∈ leftMarks (oddSource r)) (hz : z ∈ leftMarks (oddSource r))
    (hsum : y + z = centre (oddChild r) - relativeOffset (oddChild r)) :
    ∃ j : ℤ, 0 ≤ j ∧ j ≤ 2 * (r : ℤ) + 1 ∧
      copyOffset (oddChild r) 0 + (centre (oddChild r) - y) =
        (4 * (r : ℤ) + 7 - j, 2 * (r : ℤ) + 10 + 3 * j) := by
  obtain ⟨hfrac, -, hoff, hc, hcentre⟩ := odd_frame r
  obtain ⟨p, hp, rfl⟩ := hy
  obtain ⟨q, hq, rfl⟩ := hz
  have hswap : Standard.swapW (oddSource r) = Digit.one :: List.replicate r Digit.two := by
    simp [Standard.swapW, oddSource, Digit.swapTwoThree]
  have hword : hWordOf (Standard.swapW (oddSource r)) false =
      [Letter.q, Letter.q, Letter.p] ++ (List.replicate (2 * (r + 1)) qp).flatten := by
    rw [hswap, (one_twos_words r).2]
  rw [hword] at hp hq
  rw [hcentre] at hsum
  have hsumx := congrArg Prod.fst hsum
  have hsumy := congrArg Prod.snd hsum
  simp [hfrac] at hsumx hsumy
  have hpair : p + q = (3 * (2 * (r : ℤ) + 3) + 6, 2 * (r : ℤ) + 3 + 6) := by
    ext <;> simp [Prod.fst_add, Prod.snd_add] <;> omega
  have hn : 2 * (r : ℤ) + 3 = ((2 * (r + 1) : ℕ) : ℤ) + 1 := by push_cast; ring
  obtain ⟨j, hj0, hjmax, hjpos⟩ := odd_first_contact_run (2 * (r + 1))
    (2 * (r : ℤ) + 3) (4 * (r : ℤ) + 7) hn p q hp hq hpair
  refine ⟨j, hj0, by omega, ?_⟩
  have hjx := congrArg Prod.fst hjpos
  have hjy := congrArg Prod.snd hjpos
  dsimp at hjx hjy
  rw [hoff, hc, hfrac]
  ext <;> simp <;> omega

/-- Every actual expanded `(0,2)` contact lies on the physical value run. -/
theorem cross_contact_run (f : Word → JSlice) (v u : Word)
    (hw : ¬ Standard.IsBase (v ++ [Digit.three]))
    (hg : GoodBelow paperJointData f (v ++ [Digit.three]).length)
    (hu : (regsAt (v ++ [Digit.three])).2 = some u) (x : Site)
    (hfirst : x ∈ firstPhysical (v ++ [Digit.three]) u)
    (hopp : x ∈ oppositePhysical (v ++ [Digit.three]) u)
    (hfull0 : x ∈ fullPhysical (f u).tEven (v ++ [Digit.three]) 0)
    (hfull2 : x ∈ fullPhysical (f u).tEven (v ++ [Digit.three]) 2) :
    ∃ (odd : Bool) (m j : ℕ),
      v ++ [Digit.three] = WeakAltExpandedRunInduction.word odd (m + 1) ∧
      u = WeakAltExpandedRunInduction.word odd m ∧
      j ≤ 2 * m + 1 ∧ x = WeakAltExpandedRunInduction.runPoint odd m j := by
  let w := v ++ [Digit.three]
  obtain ⟨y, z, hy, hz, hsum, hp2, hx⟩ :=
    cross_vertical_reduction f v u hw hg hu x hfirst hopp hfull0 hfull2
  obtain ⟨k, hk | hk⟩ := WeakAltSmallParent.word_of_odd_den_two w hp2
  · cases k with
    | zero =>
      have hl : w.getLast? = some Digit.three := by simp [w]
      rw [hk] at hl
      simp at hl
    | succ r =>
      have hw' : w = oddChild r := by simpa [oddChild] using hk
      have hreg := WeakAltSmallParentRegisters.even_register_one_three r
      change (regsAt (oddChild r)).2 = some (oddSource r) at hreg
      change (regsAt w).2 = some u at hu
      rw [← hw', hu] at hreg
      have hu' : u = oddSource r := Option.some.inj hreg
      have hphase := (odd_frame r).2.1
      rw [hu'] at hy hz
      change y + z = (if phase w = 1 then centre w - relativeOffset w else centre w + relativeOffset w) at hsum
      change x = (if phase w = 1 then copyOffset w 0 + (centre w - y) else copyOffset w 0 + y) at hx
      rw [hw'] at hsum hx
      simp [hphase] at hsum hx
      obtain ⟨t, ht0, htmax, htpos⟩ := odd_left_pair_run r y z hy hz hsum
      let j : ℕ := t.toNat
      have hjcast : (j : ℤ) = t := Int.toNat_of_nonneg ht0
      have hjmax : j ≤ 2 * r + 1 := by omega
      refine ⟨true, r, j, ?_, ?_, hjmax, ?_⟩
      · simpa [w, oddChild, WeakAltExpandedRunInduction.word] using hw'
      · simpa [oddSource, WeakAltExpandedRunInduction.word] using hu'
      · calc
          x = copyOffset (oddChild r) 0 + (centre (oddChild r) - y) := hx
          _ = (4 * (r : ℤ) + 7 - t, 2 * (r : ℤ) + 10 + 3 * t) := htpos
          _ = WeakAltExpandedRunInduction.runPoint true r j := by
            simp [WeakAltExpandedRunInduction.runPoint, WeakAltExpandedRunInduction.runBase,
              WeakAltExpandedRunInduction.B, Prod.mk_add_mk, Prod.smul_mk, hjcast]
            constructor <;> ring
  · cases k with
    | zero =>
      have hl : w.getLast? = some Digit.three := by simp [w]
      rw [hk] at hl
      simp at hl
    | succ r =>
      have hw' : w = evenChild r := by simpa [evenChild] using hk
      have hreg := WeakAltSmallParentRegisters.even_register_two_three r
      change (regsAt (evenChild r)).2 = some (evenSource r) at hreg
      change (regsAt w).2 = some u at hu
      rw [← hw', hu] at hreg
      have hu' : u = evenSource r := Option.some.inj hreg
      have hphase := (even_frame r).2.1
      rw [hu'] at hy hz
      change y + z = (if phase w = 1 then centre w - relativeOffset w else centre w + relativeOffset w) at hsum
      change x = (if phase w = 1 then copyOffset w 0 + (centre w - y) else copyOffset w 0 + y) at hx
      rw [hw'] at hsum hx
      simp [hphase] at hsum hx
      cases r with
      | zero => exact False.elim (even_short_no_left_pair y z hy hz hsum)
      | succ m =>
        obtain ⟨t, ht0, htmax, htpos⟩ := even_left_pair_run (m + 1) y z hy hz hsum
        let j : ℕ := t.toNat
        have hjcast : (j : ℤ) = t := Int.toNat_of_nonneg ht0
        have hjmax : j ≤ 2 * m + 1 := by omega
        have hoff : copyOffset (evenChild (m + 1)) 0 = 0 := (even_frame (m + 1)).2.2.1
        have hxy : x = y := by simpa [hoff] using hx
        refine ⟨false, m, j, ?_, ?_, hjmax, ?_⟩
        · simpa [w, evenChild, WeakAltExpandedRunInduction.word, Nat.add_assoc] using hw'
        · simpa [evenSource, WeakAltExpandedRunInduction.word] using hu'
        · calc
            x = y := hxy
            _ = (-t, 9 + 3 * t) := htpos
            _ = WeakAltExpandedRunInduction.runPoint false m j := by
              simp [WeakAltExpandedRunInduction.runPoint, WeakAltExpandedRunInduction.runBase,
                WeakAltExpandedRunInduction.B, Prod.mk_add_mk, Prod.smul_mk, hjcast]
              ring

/-- The actual expanded cross contact at `23` is empty. -/
theorem cross_contact_23_empty (f : Word → JSlice)
    (hg : GoodBelow paperJointData f (evenChild 0).length) (x : Site)
    (hfirst : x ∈ firstPhysical (evenChild 0) (evenSource 0))
    (hopp : x ∈ oppositePhysical (evenChild 0) (evenSource 0))
    (hfull0 : x ∈ fullPhysical (f (evenSource 0)).tEven (evenChild 0) 0)
    (hfull2 : x ∈ fullPhysical (f (evenSource 0)).tEven (evenChild 0) 2) : False := by
  have hw : ¬ Standard.IsBase (evenChild 0) := by
    intro h
    rcases h with h | h | h
    · simp [evenChild] at h
    · have he := h Digit.two (by simp [evenChild]); cases he
    · have he := h Digit.three (by simp [evenChild]); cases he
  have hreg : (regsAt (evenChild 0)).2 = some (evenSource 0) := by
    simpa [evenChild, evenSource] using WeakAltSmallParentRegisters.even_register_two_three 0
  have hreduction := cross_vertical_reduction f [Digit.two] (evenSource 0)
    (by exact hw) (by simpa [evenChild] using hg)
    (by simpa [evenChild] using hreg) x
    (by simpa [evenChild] using hfirst) (by simpa [evenChild] using hopp)
    (by simpa [evenChild] using hfull0) (by simpa [evenChild] using hfull2)
  obtain ⟨y, z, hy, hz, hsum, -, -⟩ := hreduction
  have hsum' : y + z = centre (evenChild 0) + relativeOffset (evenChild 0) := by
    have hph : phase ([Digit.two] ++ [Digit.three]) ≠ 1 := by
      have hh := (even_frame 0).2.1
      change phase ([Digit.two] ++ [Digit.three]) = 0 at hh
      omega
    simp only [if_neg hph] at hsum
    simpa [evenChild] using hsum
  exact even_short_no_left_pair y z hy hz hsum'

/-- The same externally supplied half-turn constants give agreement at any actual expanded cross contact. -/
theorem cross_contact_values (f : Word → JSlice) (v u1 u2 : Word)
    (hw : ¬ Standard.IsBase (v ++ [Digit.three]))
    (hg : GoodBelow paperJointData f (v ++ [Digit.three]).length)
    (hreg : regsAt (v ++ [Digit.three]) = (some u1, some u2)) (κ : ℕ → ℤ)
    (hturn : WeakAltReflectedUse.KeptHalfTurn (v ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ)
    (x : Site)
    (hfirst : x ∈ firstPhysical (v ++ [Digit.three]) u2)
    (hopp : x ∈ oppositePhysical (v ++ [Digit.three]) u2)
    (hfull0 : x ∈ fullPhysical (f u2).tEven (v ++ [Digit.three]) 0)
    (hfull2 : x ∈ fullPhysical (f u2).tEven (v ++ [Digit.three]) 2) :
    WeakAltReflectedUse.keptField (v ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ 0 x =
      WeakAltReflectedUse.keptField (v ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ 2 x := by
  have hu : (regsAt (v ++ [Digit.three])).2 = some u2 := by rw [hreg]
  obtain ⟨odd, m, j, hw', hu', hj, hx⟩ :=
    cross_contact_run f v u2 hw hg hu x hfirst hopp hfull0 hfull2
  have hr1 : (regsAt (v ++ [Digit.three])).1 = some u1 := by rw [hreg]
  have hr0 : (regsAt (v ++ [Digit.three])).1 = some [] := by
    rw [hw']
    exact WeakAltExpandedRunInduction.word_first_register odd (m + 1)
  have hu1 : u1 = [] := Option.some.inj (hr1.symm.trans hr0)
  have hg' : GoodBelow paperJointData f (WeakAltExpandedRunInduction.word odd (m + 1)).length := by
    rw [← hw']
    exact hg
  have ht' : WeakAltReflectedUse.KeptHalfTurn (WeakAltExpandedRunInduction.word odd (m + 1))
      (f []).tOdd (f (WeakAltExpandedRunInduction.word odd m)).tEven κ := by
    simpa [← hw', ← hu', ← hu1] using hturn
  have heq := WeakAltExpandedRunInduction.actual_run_agreement f odd m hg' κ ht' j hj
  simpa [← hw', ← hu', ← hu1, ← hx] using heq

/-- One canonical closed-path witness supplies all expanded Q0/Q2 contact values. -/
theorem paper_cross_contact_values (f : Word → JSlice) (v u1 u2 : Word)
    (hw : ¬ Standard.IsBase (v ++ [Digit.three]))
    (hg : GoodBelow paperJointData f (v ++ [Digit.three]).length)
    (hreg : regsAt (v ++ [Digit.three]) = (some u1, some u2)) :
    ∃ κ : ℕ → ℤ,
      WeakAltCentralContacts.EvenAgreement (v ++ [Digit.three]) u1 u2 (f u1).tOdd (f u2).tEven κ ∧
      κ 1 - κ 0 = AltShiftValues.shiftQConstant (v ++ [Digit.three]) -
        dotS (ClosedPathAlt.affS (v ++ [Digit.three]))
          (ClosedPathAlt.shiftQ (v ++ [Digit.three]) +
            WeakAltCoherentHalfTurn.placedOffset (v ++ [Digit.three]) 0) ∧
      κ 3 - κ 2 = AltShiftValues.shiftQConstant (v ++ [Digit.three]) -
        dotS (ClosedPathAlt.affS (v ++ [Digit.three]))
          (ClosedPathAlt.shiftQ (v ++ [Digit.three]) +
            WeakAltCoherentHalfTurn.placedOffset (v ++ [Digit.three]) 2) ∧
      WeakAltReflectedUse.PhaseCentralAgreement (v ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ ∧
      WeakAltReflectedUse.KeptHalfTurn (v ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ ∧
      ∀ x, x ∈ firstPhysical (v ++ [Digit.three]) u2 →
        x ∈ oppositePhysical (v ++ [Digit.three]) u2 →
        x ∈ fullPhysical (f u2).tEven (v ++ [Digit.three]) 0 →
        x ∈ fullPhysical (f u2).tEven (v ++ [Digit.three]) 2 →
        WeakAltReflectedUse.keptField (v ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ 0 x =
          WeakAltReflectedUse.keptField (v ++ [Digit.three]) (f u1).tOdd (f u2).tEven κ 2 x := by
  obtain ⟨κ, hA, h01, h23, hc, ht⟩ :=
    WeakAltReflectedUse.paper_lastThree_exact_kept_halfTurn f v u1 u2 hg hw hreg
  refine ⟨κ, hA, h01, h23, hc, ht, ?_⟩
  exact fun x h0 h2 hd0 hd2 => cross_contact_values f v u1 u2 hw hg hreg κ ht x h0 h2 hd0 hd2

end FLatticePaper.Tiles.WeakAltExpandedContactAssembly
