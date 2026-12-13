import FLatticePaper.Tiles.WeakAltExpandedValues
import FLatticePaper.Tiles.WeakAltExpandedValuePlacements
import FLatticePaper.Tiles.WeakAltSmallParentRegisters
import FLatticePaper.Tiles.WeakAltTrueReflectedCross

/-! Recursive even-parent placements on the two expanded contact runs. -/

namespace FLatticePaper.Tiles.WeakAltExpandedRunInduction

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open FLatticePaper.Tiles.JointFamily FLatticePaper.Tiles.JointInduction
open FLatticePaper.Tiles.JointFamilyPaper FLatticePaper.Tiles.SurgicalWeak
open FLatticePaper.Tiles.WeakAltExpandedValues
open FLatticePaper.Tiles.LSidesOddV (PlacedEqA placedEqA_trans)

/-- The fixed vertical period of the odd register `1/2`. -/
def B : Site := (-1, 3)

/-- Its affine factor. -/
def a : Site := (1, -2)

/-- Offset of the first kept Q-copy in the physical child frame. -/
def chart (odd : Bool) : Site := if odd then (4, 2) else 0

/-- The source word at level `m`; its child has `m+1` or `m+2` trailing threes. -/
def word (odd : Bool) (m : ℕ) : Word :=
  (if odd then Digit.one else Digit.two) :: List.replicate (if odd then m else m + 1) Digit.three

/-- The first point of the physical contact run at level `m`. -/
def runBase (odd : Bool) (m : ℕ) : Site :=
  if odd then (4 * (m : ℤ) + 7, 2 * (m : ℤ) + 10) else (0, 9)

/-- The contact run is traversed in the direction of the odd-parent period. -/
def runPoint (odd : Bool) (m j : ℕ) : Site := runBase odd m + j • B

/-- Offset of the full `P2` placement in the current even-register frame. -/
def p2Offset (odd : Bool) (m : ℕ) : Site :=
  if odd then (2 * (m : ℤ) + 1, 8 * (m : ℤ) + 5)
  else (-2 * (m : ℤ) - 2, 6 * (m : ℤ) + 8)

/-- Affine factor of that `P2` placement. -/
def p2Affine (odd : Bool) (m : ℕ) : Site :=
  if odd then (2 * (m : ℤ) + 1, -(4 * (m : ℤ) + 3))
  else (2 * (m : ℤ) + 3, -(4 * (m : ℤ) + 5))

/-- The common local point in the final two P-copies. -/
def localPoint (odd : Bool) : Site := if odd then (2, 3) else (2, 1)

/-- The constant in the physical increment. -/
def runConstant (odd : Bool) : ℤ := if odd then -6 else -5

/-- The last two points are the same local P-site in the new `P2` and `P3` copies. -/
theorem last_two_positions (odd : Bool) (m : ℕ) :
    runPoint odd m (2 * m) = chart odd + p2Offset odd m + localPoint odd ∧
    runPoint odd m (2 * m + 1) = chart odd + (p2Offset odd m + B) + localPoint odd := by
  cases odd <;> refine ⟨?_, ?_⟩ <;> ext <;>
    simp [runPoint, runBase, chart, p2Offset, localPoint, B,
      Prod.mk_add_mk, Prod.smul_mk] <;> ring

/-- The old run embeds into the next one by the Q-plus offset. -/
theorem old_run_position (odd : Bool) (m j : ℕ) :
    runPoint odd (m + 1) j = chart odd + runPoint odd m j := by
  cases odd <;> ext <;> simp [runPoint, runBase, chart, B, Prod.smul_mk] <;> ring

/-- The previous terminal P3 and the new P2 are adjacent P placements. -/
theorem transition_offsets (odd : Bool) (m : ℕ) :
    p2Offset odd (m + 1) = (p2Offset odd m + B + chart odd) + B ∧
    p2Affine odd (m + 1) = (p2Affine odd m + a) + a ∧
    runPoint odd (m + 1) (2 * m + 1) =
      chart odd + (p2Offset odd m + B + chart odd) + localPoint odd := by
  cases odd <;> refine ⟨?_, ?_, ?_⟩ <;> ext <;>
    simp [p2Offset, p2Affine, runPoint, runBase, chart, B, a, localPoint,
      Prod.mk_add_mk, Prod.smul_mk] <;> ring

/-- The affine translation from the old run contributes no increment. -/
theorem chart_orthogonal (odd : Bool) : dotS a (chart odd) = 0 := by
  cases odd <;> norm_num [chart, a, dotS]

/-- Both the new-pair and transition-pair placements have the same scalar increment. -/
theorem placement_constants (odd : Bool) (m : ℕ) :
    dotS (p2Affine odd m) B - dotS a (chart odd + p2Offset odd m) - h0 B = runConstant odd ∧
    dotS (p2Affine odd m + a) B -
      dotS a (chart odd + (p2Offset odd m + B + chart odd)) - h0 B = runConstant odd := by
  cases odd <;> constructor <;>
    norm_num [p2Affine, p2Offset, B, a, chart, runConstant, dotS,
      h0, centeredQuarterTurnCorrection, chooseTwo, Prod.mk_add_mk] <;> ring

/-- The numerical tables of the actual three standard-even recursive placements. -/
theorem placement_tables (odd : Bool) (m : ℕ) :
    vP2 (word odd m) = B ∧ aP2 (word odd m) = a ∧
    q0Off (word odd m) .p1DMinus = p2Offset odd m ∧
    q0Aff (word odd m) .p1DMinus = p2Affine odd m ∧
    q0Off (word odd m) .q1Plus = chart odd := by
  cases odd <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext <;>
    simp [word, WeakAltSmallParentRegisters.parents_two_three,
      WeakAltSmallParentRegisters.parents_one_three, WeakAltSmallParentRegisters.phase_two_three,
      WeakAltSmallParentRegisters.phase_one_three, W1Odd, vP1, vP2, vQ1, vQ2, aP2,
      q0Off, q0Aff, SurgicalDict.offsetQ0, pairAffine, offsetA, texV1Odd, texV1Even, texV2,
      p2Offset, p2Affine, B, a, chart, Nat.cast_add, Nat.cast_one] <;> ring

/-- Every source word in the chain extends by a final `three`. -/
theorem word_succ (odd : Bool) (m : ℕ) :
    word odd (m + 1) = word odd m ++ [Digit.three] := by
  cases odd <;> simp [word, List.replicate_succ', Nat.add_assoc]

/-- The first source register remains the root throughout either chain. -/
theorem word_first_register (odd : Bool) (m : ℕ) :
    (regsAt (word odd m)).1 = some [] := by
  induction m with
  | zero => cases odd <;> simp [word, regsAt, regRun, regStep]
  | succ m ih =>
    rw [word_succ, WeakStepPaper.regsAt_snoc]
    simpa [regStep] using ih

/-- The even source register is the preceding child after each appended `three`. -/
theorem word_registers_succ (odd : Bool) (m : ℕ) :
    regsAt (word odd (m + 1)) = (some [], some (word odd m)) := by
  rw [word_succ, WeakStepPaper.regsAt_snoc]
  exact Prod.ext (by simpa [regStep] using word_first_register odd m) rfl

/-- The initial even register is the root in the odd-first case and `[two]` in the even-first case. -/
def previous (odd : Bool) : ℕ → Word
  | 0 => if odd then [] else [Digit.two]
  | m + 1 => word odd m

/-- The exact actual register words for all levels in either phase. -/
theorem word_registers (odd : Bool) (m : ℕ) :
    regsAt (word odd m) = (some [], some (previous odd m)) := by
  cases m with
  | zero => cases odd <;> simp [word, previous, regsAt, regRun, regStep]
  | succ m => simpa [previous] using word_registers_succ odd m

/-- Neither source family is a base word. -/
theorem word_nonbase (odd : Bool) (m : ℕ) : ¬ Standard.IsBase (word odd m) := by
  cases odd
  · intro h
    rcases h with h | h | h
    · simp [word] at h
    · have he := h Digit.two (by simp [word])
      cases he
    · have he := h Digit.three (by simp [word])
      cases he
  · intro h
    rcases h with h | h | h
    · simp [word] at h
    · have he := h Digit.one (by simp [word])
      cases he
    · have he := h Digit.one (by simp [word])
      cases he

/-- The source words do not end in the correcting digit. -/
theorem word_last_ne_two (odd : Bool) (m : ℕ) :
    (word odd m).getLast? ≠ some Digit.two := by
  cases m with
  | zero => cases odd <;> simp [word]
  | succ m =>
    rw [word_succ]
    simp

/-- The three placements are taken from the actual even child in the same family. -/
theorem actual_fields (f : Word → JSlice) (n : ℕ) (hg : GoodBelow paperJointData f n)
    (odd : Bool) (m : ℕ) (hm : (word odd m).length < n) :
    PlacedEqA (f (word odd m)).tEven (f []).tOdd (p2Offset odd m) (p2Affine odd m) ∧
    PlacedEqA (f (word odd m)).tEven (f []).tOdd (p2Offset odd m + B) (p2Affine odd m + a) ∧
    PlacedEqA (f (word odd m)).tEven (f (previous odd m)).tEven (chart odd) 0 := by
  obtain ⟨hp2, hp3, hq⟩ := actual_even_parent_fields f n hg (word odd m) [] (previous odd m)
    hm (word_nonbase odd m) (word_last_ne_two odd m) (word_registers odd m)
  obtain ⟨hB, ha, ho, hf, hqoff⟩ := placement_tables odd m
  rw [ho, hf] at hp2
  rw [ho, hf, hB, ha] at hp3
  rw [hqoff] at hq
  exact ⟨hp2, hp3, hq⟩

/-- The embedded previous P3 and the current P2 are adjacent actual placements. -/
theorem actual_transition_fields (f : Word → JSlice) (n : ℕ) (hg : GoodBelow paperJointData f n)
    (odd : Bool) (m : ℕ) (hm : (word odd (m + 1)).length < n) :
    PlacedEqA (f (word odd (m + 1))).tEven (f []).tOdd
      (p2Offset odd m + B + chart odd) (p2Affine odd m + a) ∧
    PlacedEqA (f (word odd (m + 1))).tEven (f []).tOdd
      ((p2Offset odd m + B + chart odd) + B) ((p2Affine odd m + a) + a) := by
  have hml : (word odd m).length < n := by
    rw [word_succ] at hm
    simp only [List.length_append, List.length_cons, List.length_nil] at hm
    omega
  obtain ⟨-, hp3, -⟩ := actual_fields f n hg odd m hml
  obtain ⟨hp2', -, hq⟩ := actual_fields f n hg odd (m + 1) hm
  change PlacedEqA (f (word odd (m + 1))).tEven (f (word odd m)).tEven (chart odd) 0 at hq
  have hprev := placedEqA_trans hq hp3
  have hnew := transition_offsets odd m
  constructor
  · simpa using hprev
  · rw [hnew.1, hnew.2.1] at hp2'
    exact hp2'

/-- The root odd parent has each of the two required local sites. -/
theorem root_local_sites (f : Word → JSlice) (n : ℕ) (hg : GoodBelow paperJointData f n)
    (hn : 0 < n) (odd : Bool) : localPoint odd ∈ (f []).tOdd.dom := by
  have hdom : (f ([] : Word)).tOdd.dom = Standard.oddTile [] := by
    rw [(WeakStepAssembly.slice_domains paperJointData f [] (hg [] hn).1).1, paper_S]
    rfl
  rw [hdom]
  cases odd <;>
    norm_num [localPoint, Standard.oddTile, Standard.childTiles, Standard.nstairN, Standard.mem_shift,
      Standard.nstairF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.mk_sub_mk]

/-- Moving the physical frame does not alter the comparison of two adjacent actual placements. -/
theorem shifted_placed_increment (P Q : PartialOdometer) (frame off aff : Site)
    (hperiod : ∀ z, z ∈ P.dom → z + B ∈ P.dom →
      P.val (z + B) - P.val z = dotS a z - h0 B)
    (hmeet : ∃ z, z ∈ P.dom ∧ z + B ∈ P.dom)
    (h1 : PlacedEqA Q P off aff)
    (h2 : PlacedEqA Q P (off + B) (aff + a)) :
    ∀ z ∈ P.dom,
      Q.val (off + z + B) - Q.val (off + z) =
        dotS a (frame + off + z) +
          (dotS aff B - dotS a (frame + off) - h0 B) := by
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  let g : Site → ℤ := fun x => Q.val (x - frame)
  have hF1 : ∀ z ∈ P.dom, g (frame + off + z) =
      P.val z + dotS aff (frame + off + z) + (c1 - dotS aff frame) := by
    intro z hz
    have he : frame + off + z - frame = z + off := by abel
    rw [show g (frame + off + z) = Q.val (frame + off + z - frame) from rfl, he, (hc1 z hz).2]
    simp only [dotS, Prod.fst_add, Prod.snd_add]
    ring
  have hF2 : ∀ z ∈ P.dom, g (frame + off + B + z) =
      P.val z + dotS (aff + a) (frame + off + B + z) +
        (c2 - dotS (aff + a) frame) := by
    intro z hz
    have he : frame + off + B + z - frame = z + (off + B) := by abel
    rw [show g (frame + off + B + z) = Q.val (frame + off + B + z - frame) from rfl,
      he, (hc2 z hz).2]
    simp only [dotS, Prod.fst_add, Prod.snd_add]
    ring
  have h := adjacent_placed_fields_difference P g (frame + off) aff B a
    (c1 - dotS aff frame) (c2 - dotS (aff + a) frame) (-h0 B)
    hperiod hmeet hF1 hF2
  intro z hz
  have hh := h z hz
  dsimp [g] at hh
  have e1 : frame + off + z + B - frame = off + z + B := by abel
  have e2 : frame + off + z - frame = off + z := by abel
  rw [e1, e2] at hh
  simpa [sub_eq_add_neg] using hh

/-- The actual even-register value at a point in the physical child frame. -/
def runValue (f : Word → JSlice) (odd : Bool) (m j : ℕ) : ℤ :=
  (f (word odd m)).tEven.val (runPoint odd m j - chart odd)

/-- The physical run point belongs to the actual even-register domain. -/
def runDomain (f : Word → JSlice) (odd : Bool) (m j : ℕ) : Prop :=
  runPoint odd m j - chart odd ∈ (f (word odd m)).tEven.dom

/-- Consecutive indices differ by the odd-parent period. -/
theorem runPoint_succ (odd : Bool) (m j : ℕ) :
    runPoint odd m (j + 1) = runPoint odd m j + B := by
  simp [runPoint, Nat.cast_add, add_mul, add_assoc]

/-- The final two run points are in the actual P2/P3 placements and have the required increment. -/
theorem actual_last_increment (f : Word → JSlice) (n : ℕ) (hg : GoodBelow paperJointData f n)
    (odd : Bool) (m : ℕ) (hm : (word odd m).length < n) :
    runDomain f odd m (2 * m) ∧ runDomain f odd m (2 * m + 1) ∧
    runValue f odd m (2 * m + 1) - runValue f odd m (2 * m) =
      dotS a (runPoint odd m (2 * m)) + runConstant odd := by
  have hn : 0 < n := by
    have hlen : 0 < (word odd m).length := by cases odd <;> simp [word]
    omega
  have hl := root_local_sites f n hg hn odd
  obtain ⟨hmeet, hper⟩ := initial_odd_half_period f n hg hn
  have hper' : ∀ z, z ∈ (f []).tOdd.dom → z + B ∈ (f []).tOdd.dom →
      (f []).tOdd.val (z + B) - (f []).tOdd.val z = dotS a z - h0 B := by
    simpa [B, a] using hper
  have hmeet' : ∃ z, z ∈ (f []).tOdd.dom ∧ z + B ∈ (f []).tOdd.dom := by
    simpa [B] using hmeet
  obtain ⟨hp2, hp3, -⟩ := actual_fields f n hg odd m hm
  have hinc := shifted_placed_increment (f []).tOdd (f (word odd m)).tEven
    (chart odd) (p2Offset odd m) (p2Affine odd m) hper' hmeet' hp2 hp3 (localPoint odd) hl
  have hp := last_two_positions odd m
  have e0 : runPoint odd m (2 * m) - chart odd = p2Offset odd m + localPoint odd := by
    rw [hp.1]
    abel
  have e1 : runPoint odd m (2 * m + 1) - chart odd = p2Offset odd m + localPoint odd + B := by
    rw [hp.2]
    abel
  have hconstant := (placement_constants odd m).1
  rw [← hp.1, hconstant] at hinc
  have hmem0 : runDomain f odd m (2 * m) := by
    obtain ⟨_, hc⟩ := hp2
    have h := (hc (localPoint odd) hl).1
    simpa [runDomain, e0, add_comm] using h
  have hmem1 : runDomain f odd m (2 * m + 1) := by
    obtain ⟨_, hc⟩ := hp3
    have h := (hc (localPoint odd) hl).1
    change runPoint odd m (2 * m + 1) - chart odd ∈ _
    rw [e1]
    simpa [add_comm, add_left_comm, add_assoc] using h
  refine ⟨hmem0, hmem1, ?_⟩
  simpa [runValue, e0, e1] using hinc

/-- The old terminal P3 and the new P2 have the same required joining increment. -/
theorem actual_transition_increment (f : Word → JSlice) (n : ℕ) (hg : GoodBelow paperJointData f n)
    (odd : Bool) (m : ℕ) (hm : (word odd (m + 1)).length < n) :
    runValue f odd (m + 1) (2 * m + 2) - runValue f odd (m + 1) (2 * m + 1) =
      dotS a (runPoint odd (m + 1) (2 * m + 1)) + runConstant odd := by
  have hn : 0 < n := by
    have hlen : 0 < (word odd (m + 1)).length := by cases odd <;> simp [word]
    omega
  have hl := root_local_sites f n hg hn odd
  obtain ⟨hmeet, hper⟩ := initial_odd_half_period f n hg hn
  have hper' : ∀ z, z ∈ (f []).tOdd.dom → z + B ∈ (f []).tOdd.dom →
      (f []).tOdd.val (z + B) - (f []).tOdd.val z = dotS a z - h0 B := by
    simpa [B, a] using hper
  have hmeet' : ∃ z, z ∈ (f []).tOdd.dom ∧ z + B ∈ (f []).tOdd.dom := by
    simpa [B] using hmeet
  obtain ⟨hp3, hp2⟩ := actual_transition_fields f n hg odd m hm
  let off := p2Offset odd m + B + chart odd
  let aff := p2Affine odd m + a
  have hinc := shifted_placed_increment (f []).tOdd (f (word odd (m + 1))).tEven
    (chart odd) off aff hper' hmeet' hp3 hp2 (localPoint odd) hl
  have hstart : runPoint odd (m + 1) (2 * m + 1) = chart odd + off + localPoint odd :=
    (transition_offsets odd m).2.2
  have hnext : runPoint odd (m + 1) (2 * m + 2) =
      runPoint odd (m + 1) (2 * m + 1) + B := by
    simpa [Nat.add_assoc] using runPoint_succ odd (m + 1) (2 * m + 1)
  have e0 : runPoint odd (m + 1) (2 * m + 1) - chart odd = off + localPoint odd := by
    rw [hstart]
    abel
  have e1 : runPoint odd (m + 1) (2 * m + 2) - chart odd = off + localPoint odd + B := by
    rw [hnext, hstart]
    abel
  have hc : dotS aff B - dotS a (chart odd + off) - h0 B = runConstant odd :=
    (placement_constants odd m).2
  rw [← hstart, hc] at hinc
  simpa [runValue, e0, e1] using hinc

/-- The actual Q-plus placement transports every site and value of the old run with one constant. -/
theorem actual_old_run_embedding (f : Word → JSlice) (n : ℕ) (hg : GoodBelow paperJointData f n)
    (odd : Bool) (m : ℕ) (hm : (word odd (m + 1)).length < n) :
    ∃ c : ℤ, ∀ j, runDomain f odd m j →
      runDomain f odd (m + 1) j ∧
        runValue f odd (m + 1) j = runValue f odd m j + c := by
  obtain ⟨-, -, hq⟩ := actual_fields f n hg odd (m + 1) hm
  change PlacedEqA (f (word odd (m + 1))).tEven (f (word odd m)).tEven (chart odd) 0 at hq
  obtain ⟨c, hc⟩ := hq
  refine ⟨c, fun j hj => ?_⟩
  have hpos : runPoint odd (m + 1) j - chart odd =
      (runPoint odd m j - chart odd) + chart odd := by
    rw [old_run_position]
    abel
  have hm' := hc (runPoint odd m j - chart odd) hj
  constructor
  · simpa [runDomain, hpos] using hm'.1
  · simpa [runValue, hpos, dotS] using hm'.2

/-- Translating an old run into the new chart preserves the affine increment. -/
theorem old_run_grade (odd : Bool) (m j : ℕ) :
    dotS a (runPoint odd (m + 1) j) = dotS a (runPoint odd m j) := by
  rw [old_run_position]
  cases odd <;> simp [a, chart, dotS, Prod.fst_add, Prod.snd_add]; all_goals ring

/-- Every point and every consecutive value difference on the two actual recursive runs. -/
theorem actual_run_induction (f : Word → JSlice) (n : ℕ) (hg : GoodBelow paperJointData f n)
    (odd : Bool) (m : ℕ) (hm : (word odd m).length < n) :
    (∀ j ≤ 2 * m + 1, runDomain f odd m j) ∧
    (∀ j < 2 * m + 1, runValue f odd m (j + 1) - runValue f odd m j =
      dotS a (runPoint odd m j) + runConstant odd) := by
  revert hm
  induction m with
  | zero =>
    intro hm
    have hlast := actual_last_increment f n hg odd 0 hm
    constructor
    · intro j hj
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hj' with rfl | rfl
      · simpa using hlast.1
      · simpa using hlast.2.1
    · intro j hj
      have hj' : j = 0 := by omega
      subst j
      simpa using hlast.2.2
  | succ m ih =>
    intro hm
    have hm' : (word odd m).length < n := by
      rw [word_succ] at hm
      simp only [List.length_append, List.length_cons, List.length_nil] at hm
      omega
    obtain ⟨hdom, hstep⟩ := ih hm'
    obtain ⟨c, hemb⟩ := actual_old_run_embedding f n hg odd m hm
    have hlast := actual_last_increment f n hg odd (m + 1) hm
    have hjoin := actual_transition_increment f n hg odd m hm
    constructor
    · intro j hj
      by_cases hjold : j ≤ 2 * m + 1
      · exact (hemb j (hdom j hjold)).1
      · have hjnew : j = 2 * (m + 1) ∨ j = 2 * (m + 1) + 1 := by omega
        rcases hjnew with rfl | rfl
        · exact hlast.1
        · exact hlast.2.1
    · intro j hj
      by_cases hjold : j < 2 * m + 1
      · have h0 := (hemb j (hdom j (by omega))).2
        have h1 := (hemb (j + 1) (hdom (j + 1) (by omega))).2
        have hs := hstep j hjold
        rw [h1, h0, old_run_grade]
        linarith [hs]
      · have hjnew : j = 2 * m + 1 ∨ j = 2 * (m + 1) := by omega
        rcases hjnew with rfl | rfl
        · simpa [Nat.add_assoc] using hjoin
        · simpa using hlast.2.2

/-- The even-first increment on the physical run at words `two` followed by threes. -/
theorem even_first_run_increment (f : Word → JSlice) (n : ℕ) (hg : GoodBelow paperJointData f n)
    (m j : ℕ) (hm : (Digit.two :: List.replicate (m + 1) Digit.three).length < n)
    (hj : j < 2 * m + 1) :
    (f (Digit.two :: List.replicate (m + 1) Digit.three)).tEven.val
        (-((j + 1 : ℕ) : ℤ), 9 + 3 * ((j + 1 : ℕ) : ℤ)) -
      (f (Digit.two :: List.replicate (m + 1) Digit.three)).tEven.val
        (-(j : ℤ), 9 + 3 * (j : ℤ)) =
      dotS (1, -2) (-(j : ℤ), 9 + 3 * (j : ℤ)) - 5 := by
  have h := (actual_run_induction f n hg false m (by simpa [word] using hm)).2 j hj
  simp [runValue, runPoint, runBase, chart, runConstant, a, B, word,
    Prod.mk_add_mk, Prod.smul_mk] at h
  convert h using 1 <;> congr 2 <;> ext <;> simp <;> ring

/-- The odd-first increment uses the physical run and the actual Q-register chart. -/
theorem odd_first_run_increment (f : Word → JSlice) (n : ℕ) (hg : GoodBelow paperJointData f n)
    (m j : ℕ) (hm : (Digit.one :: List.replicate m Digit.three).length < n)
    (hj : j < 2 * m + 1) :
    (f (Digit.one :: List.replicate m Digit.three)).tEven.val
        (4 * (m : ℤ) + 3 - ((j + 1 : ℕ) : ℤ), 2 * (m : ℤ) + 8 + 3 * ((j + 1 : ℕ) : ℤ)) -
      (f (Digit.one :: List.replicate m Digit.three)).tEven.val
        (4 * (m : ℤ) + 3 - (j : ℤ), 2 * (m : ℤ) + 8 + 3 * (j : ℤ)) =
      dotS (1, -2) (4 * (m : ℤ) + 7 - (j : ℤ), 2 * (m : ℤ) + 10 + 3 * (j : ℤ)) - 6 := by
  have h := (actual_run_induction f n hg true m (by simpa [word] using hm)).2 j hj
  simp [runValue, runPoint, runBase, chart, runConstant, a, B, word,
    Prod.mk_add_mk, Prod.mk_sub_mk, Prod.smul_mk] at h
  convert h using 1 <;> congr 2 <;> ext <;> simp <;> ring

/-- The phase and the first odd-parent vector in each recursive source. -/
theorem word_phase_and_first_vector (odd : Bool) (m : ℕ) :
    phase (word odd m) = (if odd then 1 else 0) ∧ vP1 (word odd m) = (4, 2) := by
  cases odd <;>
    simp [word, phase, List.count_replicate, vP1, texV1Odd,
      WeakAltSmallParentRegisters.parents_two_three, WeakAltSmallParentRegisters.parents_one_three]

/-- The first kept Q-copy uses the physical chart of the run. -/
theorem first_kept_offset (odd : Bool) (m : ℕ) :
    WeakAltReflectedUse.keptOffset (word odd (m + 1)) 0 = chart odd := by
  have h := WeakAltTrueReflectedCross.first_original_offset (word odd (m + 1))
  have hp := word_phase_and_first_vector odd (m + 1)
  have hvec : texV1Odd (parentsAt (word odd (m + 1))).odd = (4, 2) := hp.2
  cases odd <;>
    simpa [WeakAltReflectedUse.keptOffset, AltCorrectedNodeEven.evenCopyIdx, chart,
      hp.1, hvec] using h

/-- The first kept field is the actual even-register field in that chart. -/
theorem first_kept_field (odd : Bool) (m : ℕ) (P Q : PartialOdometer) (κ : ℕ → ℤ) (z : Site) :
    WeakAltReflectedUse.keptField (word odd (m + 1)) P Q κ 0 z =
      Q.val (z - chart odd) + κ 0 := by
  cases odd
  · have hph : phase (word false (m + 1)) ≠ 1 := by
      have hp := (word_phase_and_first_vector false (m + 1)).1
      simp only [Bool.false_eq_true, if_false] at hp
      omega
    obtain ⟨hD, -, hAf, -⟩ := ClosedPathAlt.altEven_ef (word false (m + 1)) hph
    simp [WeakAltReflectedUse.keptField, WeakAltCoherentHalfTurn.placedField,
      AltCorrectedNodeEven.evenCopyIdx, ClosedPathAlt.placedAltEven, hD, hAf,
      chart, ClosedPathSum.dot2]
  · have hph : phase (word true (m + 1)) = 1 := by
      simpa using (word_phase_and_first_vector true (m + 1)).1
    obtain ⟨hD, -, hAf, -⟩ := ClosedPathAlt.altEven_of (word true (m + 1)) hph
    have hp : texV1Odd (parentsAt (word true (m + 1))).odd = (4, 2) :=
      (word_phase_and_first_vector true (m + 1)).2
    simp [WeakAltReflectedUse.keptField, WeakAltCoherentHalfTurn.placedField,
      AltCorrectedNodeEven.evenCopyIdx, ClosedPathAlt.placedAltEven, hD, hAf, hp,
      chart, ClosedPathSum.dot2]

/-- The global centre reverses the run and the half-turn slope balances its increment. -/
theorem run_centre_and_balance (odd : Bool) (m : ℕ) :
    AltGlueEven.De (word odd (m + 1)) = runBase odd m + runBase odd m + (2 * m + 1) • B ∧
    dotS (altE (word odd (m + 1)) + a) B -
      dotS a (AltGlueEven.De (word odd (m + 1))) - 2 * runConstant odd = 0 := by
  cases odd <;> constructor
  all_goals simp [AltGlueEven.De, AltPieces.centreEven, W1Odd, phase, List.count_replicate, word,
      WeakAltSmallParentRegisters.parents_two_three, WeakAltSmallParentRegisters.parents_one_three,
      altE, aP2, aQ2, offsetA, a, B, runBase, runConstant, dotS, Prod.mk_add_mk,
      Prod.smul_mk, Prod.ext_iff]
  all_goals try constructor
  all_goals ring

/-- The actual values on the full Q0/Q2 run agree under the common global half-turn. -/
theorem actual_run_agreement (f : Word → JSlice) (odd : Bool) (m : ℕ)
    (hg : GoodBelow paperJointData f (word odd (m + 1)).length) (κ : ℕ → ℤ)
    (ht : WeakAltReflectedUse.KeptHalfTurn (word odd (m + 1)) (f []).tOdd (f (word odd m)).tEven κ) :
    ∀ j ≤ 2 * m + 1,
      WeakAltReflectedUse.keptField (word odd (m + 1)) (f []).tOdd (f (word odd m)).tEven κ 0
          (runPoint odd m j) =
        WeakAltReflectedUse.keptField (word odd (m + 1)) (f []).tOdd (f (word odd m)).tEven κ 2
          (runPoint odd m j) := by
  let w := word odd (m + 1)
  let P := (f []).tOdd
  let Q := (f (word odd m)).tEven
  let F : Site → ℤ := WeakAltReflectedUse.keptField w P Q κ 0
  let G : Site → ℤ := WeakAltReflectedUse.keptField w P Q κ 2
  have hlen : (word odd m).length < w.length := by
    dsimp [w]
    rw [word_succ]
    simp
  obtain ⟨hdom, hinc⟩ := actual_run_induction f w.length hg odd m hlen
  have hfield (z : Site) : F z = Q.val (z - chart odd) + κ 0 :=
    first_kept_field odd m P Q κ z
  have hoff : WeakAltReflectedUse.keptOffset w 0 = chart odd := first_kept_offset odd m
  have hturn : ∀ j ≤ 2 * m + 1,
      2 * (G (AltGlueEven.De w - runPoint odd m j) - F (runPoint odd m j)) =
        dotS (altE w) (AltGlueEven.De w) - 2 * dotS (altE w) (runPoint odd m j) := by
    intro j hj
    have hjdom := hdom j hj
    have h := ht 0 (by decide) (runPoint odd m j) (by
      change runPoint odd m j - WeakAltReflectedUse.keptOffset w 0 ∈ Q.dom
      rw [hoff]
      exact hjdom)
    simpa [F, G, WeakAltReflectedUse.keptTurnIndex] using h.2
  have hstep : ∀ j < 2 * m + 1,
      F (runBase odd m + (j + 1) • B) - F (runBase odd m + j • B) =
        dotS a (runBase odd m + j • B) + runConstant odd := by
    intro j hj
    have he := hinc j hj
    change runValue f odd m (j + 1) - runValue f odd m j =
      dotS a (runPoint odd m j) + runConstant odd at he
    simp only [hfield]
    dsimp [runValue, runPoint] at he ⊢
    linarith
  have hbalance := run_centre_and_balance odd m
  have ht' : ∀ j ≤ 2 * m + 1,
      2 * (G (AltGlueEven.De w - (runBase odd m + j • B)) - F (runBase odd m + j • B)) =
        dotS (altE w) (AltGlueEven.De w) - 2 * dotS (altE w) (runBase odd m + j • B) := by
    simpa [runPoint] using hturn
  have hresult := reflected_run_agree F G (runBase odd m) B (AltGlueEven.De w) a (altE w)
    (runConstant odd) (2 * m + 1) hbalance.1 hbalance.2 hstep ht'
  simpa [F, G, w, P, Q, runPoint] using hresult

/-- The exact closed-path witness supplies agreement on the entire expanded contact run. -/
theorem paper_expanded_run_agreement (f : Word → JSlice) (odd : Bool) (m : ℕ)
    (hg : GoodBelow paperJointData f (word odd (m + 1)).length) :
    ∃ κ : ℕ → ℤ,
      WeakAltCentralContacts.EvenAgreement (word odd (m + 1)) [] (word odd m)
        (f []).tOdd (f (word odd m)).tEven κ ∧
      κ 1 - κ 0 = AltShiftValues.shiftQConstant (word odd (m + 1)) -
        dotS (ClosedPathAlt.affS (word odd (m + 1)))
          (ClosedPathAlt.shiftQ (word odd (m + 1)) +
            WeakAltCoherentHalfTurn.placedOffset (word odd (m + 1)) 0) ∧
      κ 3 - κ 2 = AltShiftValues.shiftQConstant (word odd (m + 1)) -
        dotS (ClosedPathAlt.affS (word odd (m + 1)))
          (ClosedPathAlt.shiftQ (word odd (m + 1)) +
            WeakAltCoherentHalfTurn.placedOffset (word odd (m + 1)) 2) ∧
      WeakAltReflectedUse.KeptHalfTurn (word odd (m + 1)) (f []).tOdd (f (word odd m)).tEven κ ∧
      ∀ j ≤ 2 * m + 1,
        WeakAltReflectedUse.keptField (word odd (m + 1)) (f []).tOdd (f (word odd m)).tEven κ 0
            (runPoint odd m j) =
          WeakAltReflectedUse.keptField (word odd (m + 1)) (f []).tOdd (f (word odd m)).tEven κ 2
            (runPoint odd m j) := by
  have hw : ¬ Standard.IsBase (word odd m ++ [Digit.three]) := by
    rw [← word_succ]
    exact word_nonbase odd (m + 1)
  have hreg : regsAt (word odd m ++ [Digit.three]) = (some [], some (word odd m)) := by
    rw [← word_succ]
    exact word_registers_succ odd m
  have hg' : GoodBelow paperJointData f (word odd m ++ [Digit.three]).length := by
    rw [← word_succ]
    exact hg
  obtain ⟨κ, hA, h01, h23, -, ht⟩ :=
    WeakAltReflectedUse.paper_lastThree_exact_kept_halfTurn f (word odd m) [] (word odd m) hg' hw hreg
  have ht' : WeakAltReflectedUse.KeptHalfTurn (word odd (m + 1))
      (f []).tOdd (f (word odd m)).tEven κ := by
    simpa [word_succ] using ht
  refine ⟨κ, ?_, ?_, ?_, ht', actual_run_agreement f odd m hg κ ht'⟩
  · simpa [word_succ] using hA
  · simpa [word_succ] using h01
  · simpa [word_succ] using h23

end FLatticePaper.Tiles.WeakAltExpandedRunInduction
