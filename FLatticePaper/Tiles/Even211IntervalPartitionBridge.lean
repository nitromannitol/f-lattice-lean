import FLatticePaper.Tiles.Even211RowReaderBridge
import FLatticePaper.Tiles.SolEven211ComplementGaps

/-! Endpoint reflection for complement partitions of closed integer intervals. -/
namespace FLatticePaper.Tiles.Even211IntervalPartitionBridge
open FLatticePaper FLatticePaper.Tiles
open ConnectedRowSegments Even211RowReaderBridge

/-- A purely interval-based point membership reader. -/
def readAt (ss : List Segment) (x y : ℤ) : Bool :=
  ss.any fun s => decide (y = s.row ∧ s.left ≤ x ∧ x ≤ s.right)

theorem readAt_iff (ss : List Segment) (x y : ℤ) :
    readAt ss x y = true ↔ (x,y) ∈ rowUnion ss := by
  simp only [readAt, List.any_eq_true, decide_eq_true_eq, mem_rowUnion_iff, mem_cells]

/-- Away from a left endpoint or right-plus-one endpoint the read does not change. -/
theorem readAt_stable (ss : List Segment) (x y : ℤ)
    (h : ∀ s ∈ ss, s.row = y → x ≠ s.left ∧ x ≠ s.right + 1) :
    readAt ss x y = readAt ss (x-1) y := by
  rw [Bool.eq_iff_iff, readAt_iff, readAt_iff, mem_rowUnion_iff, mem_rowUnion_iff]
  constructor <;> rintro ⟨s,hs,hc⟩ <;> refine ⟨s,hs,?_⟩
  all_goals rw [mem_cells] at hc ⊢
  all_goals have hh := h s hs hc.1.symm
  all_goals omega

/-- The two readings agree as complements at this position. -/
def agrees (gs os : List Segment) (x y : ℤ) : Bool :=
  readAt gs x y == !readAt os x y

def testAt (gs os : List Segment) (x y : ℤ) : Bool :=
  if -21 ≤ x ∧ x ≤ 27 then agrees gs os x y else true

/-- Test the initial position and only the actual interval transitions. -/
def rowEvents (gs os : List Segment) (y : ℤ) : Bool :=
  agrees gs os (-21) y && (gs ++ os).all fun s =>
    if s.row = y then testAt gs os s.left y && testAt gs os (s.right + 1) y else true

/-- The event certificate is sufficient for every integer position in its row. -/
theorem rowEvents_sound (gs os : List Segment) (y : ℤ)
    (hrow : rowEvents gs os y = true) (x : ℤ) (hlo : -21 ≤ x) (hhi : x ≤ 27) :
    agrees gs os x y = true := by
  simp only [rowEvents, Bool.and_eq_true] at hrow
  obtain ⟨hbase,hevents⟩ := hrow
  have hforall : ∀ n : ℕ, n ≤ 48 → agrees gs os ((n : ℤ) - 21) y = true := by
    intro n hn
    induction n with
    | zero => simpa using hbase
    | succ n ih =>
      have hi := ih (by omega)
      let p : ℤ := ((n + 1 : ℕ) : ℤ) - 21
      have hpbox : -21 ≤ p ∧ p ≤ 27 := by dsimp [p]; omega
      by_cases he : ∃ s ∈ gs ++ os, s.row = y ∧ (p = s.left ∨ p = s.right + 1)
      · obtain ⟨s,hs,hsy,he⟩ := he
        have ht := List.all_eq_true.mp hevents s hs
        simp only [if_pos hsy, Bool.and_eq_true] at ht
        rcases he with he | he
        · have ht' := ht.1
          rw [← he] at ht'
          simp only [testAt, if_pos hpbox] at ht'
          simpa only [p] using ht'
        · have ht' := ht.2
          rw [← he] at ht'
          simp only [testAt, if_pos hpbox] at ht'
          simpa only [p] using ht'
      · have hn (ss : List Segment) (hsub : ∀ s, s ∈ ss → s ∈ gs ++ os) :
            ∀ s ∈ ss, s.row = y → p ≠ s.left ∧ p ≠ s.right + 1 := by
          intro s hs hsy
          constructor <;> intro eq <;> apply he <;> exact ⟨s,hsub s hs,hsy, by simp [eq]⟩
        have hg := readAt_stable gs p y (hn gs (fun _ hs => List.mem_append_left _ hs))
        have ho := readAt_stable os p y (hn os (fun _ hs => List.mem_append_right _ hs))
        have hp : p - 1 = (n : ℤ) - 21 := by dsimp [p]; omega
        change agrees gs os p y = true
        simpa only [agrees, hg, ho, hp] using hi
  have hn : (x + 21).toNat ≤ 48 := by omega
  have h := hforall (x + 21).toNat hn
  have heq : (((x + 21).toNat : ℕ) : ℤ) - 21 = x := by omega
  simpa only [heq] using h

/-- Check the transition certificate for a block of padded-box rows. -/
def checkRows (gs os : List Segment) (start count : ℕ) : Bool :=
  (List.range count).all fun n => rowEvents gs os (((start + n : ℕ) : ℤ) - 1)

theorem checkRows_sound (gs os : List Segment) (start count : ℕ)
    (h : checkRows gs os start count = true) (x y : ℤ)
    (hy0 : (start : ℤ) ≤ y + 1) (hy1 : y + 1 < ((start + count : ℕ) : ℤ))
    (hx0 : -21 ≤ x) (hx1 : x ≤ 27) : agrees gs os x y = true := by
  let n : ℕ := (y + 1 - (start : ℤ)).toNat
  have hn : n < count := by dsimp [n]; simp only [Nat.cast_add] at hy1; omega
  have heq : ((start + n : ℕ) : ℤ) - 1 = y := by
    simp only [Nat.cast_add]
    dsimp [n]
    omega
  have hr := List.all_eq_true.mp h n (List.mem_range.mpr hn)
  change rowEvents gs os (((start + n : ℕ) : ℤ) - 1) = true at hr
  rw [heq] at hr
  exact rowEvents_sound gs os y hr x hx0 hx1

theorem agrees_spec (gs os : List Segment) (x y : ℤ)
    (h : agrees gs os x y = true) :
    ((x,y) ∈ rowUnion gs ↔ (x,y) ∉ rowUnion os) := by
  rw [← readAt_iff, ← readAt_iff]
  unfold agrees at h
  cases hg : readAt gs x y <;> cases ho : readAt os x y <;> simp_all

end FLatticePaper.Tiles.Even211IntervalPartitionBridge
