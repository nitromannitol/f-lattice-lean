import FLatticePaper.Tiles.SiteInduction

/-! Scalar bounds for horizontal cells in the denominator-two parent cases. -/

namespace FLatticePaper.Tiles.WeakAltSmallParentGeometry

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open SiteStrings SiteInduction

/-- A site of a horizontal letter placed at the given origin. -/
def CellAt (l : Letter) (enlarged : Bool) (c z : ℤ × ℤ) : Prop :=
  ∃ b ∈ baseSites l enlarged, z = (c.1 + b.1, c.2 + b.2)

/-- The initial `qqqp` block, with enlargement only after a `q`. -/
def EvenInitial (z : ℤ × ℤ) : Prop :=
  CellAt .q false (0, 0) z ∨ CellAt .q true (1, 1) z ∨
    CellAt .q true (2, 2) z ∨ CellAt .p false (4, 2) z

/-- The `j`-th subsequent `qqp` block. -/
def EvenBlock (j : ℤ) (z : ℤ × ℤ) : Prop :=
  CellAt .q false (4 * j + 1, 2 * j + 1) z ∨
    CellAt .q true (4 * j + 2, 2 * j + 2) z ∨
    CellAt .p false (4 * j + 4, 2 * j + 2) z

/-- The `j`-th `qqp` block in the odd-first phase. -/
def OddBlock (j : ℤ) (z : ℤ × ℤ) : Prop :=
  CellAt .q false (4 * j, 2 * j) z ∨
    CellAt .q true (4 * j + 1, 2 * j + 1) z ∨
    CellAt .p false (4 * j + 3, 2 * j + 1) z

/-- The final `qp` block in the odd-first phase. -/
def OddFinal (k : ℤ) (z : ℤ × ℤ) : Prop :=
  CellAt .q false (4 * k, 2 * k) z ∨
    CellAt .p false (4 * k + 2, 2 * k) z

/-- Every initial even-first cell has height at most four. -/
theorem even_initial_height (z : ℤ × ℤ) (hz : EvenInitial z) : z.2 ≤ 4 := by
  rcases hz with hz | hz | hz | hz
  · obtain ⟨b, hb, rfl⟩ := hz
    simp only [baseSites, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> norm_num
  · obtain ⟨b, hb, rfl⟩ := hz
    simp only [baseSites, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · obtain ⟨b, hb, rfl⟩ := hz
    simp only [baseSites, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · obtain ⟨b, hb, rfl⟩ := hz
    simp only [baseSites, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- In a subsequent even-first block only the site `(5,5)` can meet the grade threshold. -/
theorem even_block_low (n j : ℤ) (hn : 3 ≤ n) (hj : 1 ≤ j)
    (z : ℤ × ℤ) (hz : EvenBlock j z)
    (ht : n * z.1 - (2 * n - 1) * z.2 ≤ -5 * n + 5) : z = (5, 5) := by
  rcases hz with hz | hz | hz
  · obtain ⟨b, hb, rfl⟩ := hz
    simp only [baseSites, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> dsimp at * <;> exfalso <;> nlinarith
  · obtain ⟨b, hb, rfl⟩ := hz
    simp only [baseSites, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at *
    all_goals try { exfalso; nlinarith }
    have hj1 : j = 1 := by nlinarith
    subst j
    norm_num
  · obtain ⟨b, hb, rfl⟩ := hz
    simp only [baseSites, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at * <;> exfalso <;> nlinarith

/-- The even-first cell cover and the local height condition leave at most one site. -/
theorem even_cover_low (n : ℤ) (hn : 3 ≤ n) (z : ℤ × ℤ)
    (hcover : EvenInitial z ∨ ∃ j : ℤ, 1 ≤ j ∧ EvenBlock j z)
    (hy : 5 ≤ z.2) (ht : n * z.1 - (2 * n - 1) * z.2 ≤ -5 * n + 5) :
    z = (5, 5) := by
  rcases hcover with h | ⟨j, hj, h⟩
  · have h' := even_initial_height z h
    omega
  · exact even_block_low n j hn hj z h ht

/-- Every cell in an odd-first `qqp` block is above the grade threshold. -/
theorem odd_block_above (n j : ℤ) (hn : 3 ≤ n) (hj : 0 ≤ j)
    (hjmax : 2 * j ≤ n - 3) (z : ℤ × ℤ) (hz : OddBlock j z) :
    -5 * n < n * z.1 - (2 * n + 1) * z.2 := by
  have hnonneg : 0 ≤ j := hj
  clear hj
  rcases hz with hz | hz | hz
  · obtain ⟨b, hb, rfl⟩ := hz
    simp only [baseSites, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> dsimp at * <;> nlinarith [hnonneg]
  · obtain ⟨b, hb, rfl⟩ := hz
    simp only [baseSites, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at * <;> nlinarith [hnonneg]
  · obtain ⟨b, hb, rfl⟩ := hz
    simp only [baseSites, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at * <;> nlinarith [hnonneg]

/-- The final odd-first `qp` block is also above the grade threshold. -/
theorem odd_final_above (n k : ℤ) (hn : 3 ≤ n) (hnk : n = 2 * k + 1)
    (z : ℤ × ℤ) (hz : OddFinal k z) :
    -5 * n < n * z.1 - (2 * n + 1) * z.2 := by
  rcases hz with hz | hz
  · obtain ⟨b, hb, rfl⟩ := hz
    simp only [baseSites, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> dsimp at * <;> nlinarith
  · obtain ⟨b, hb, rfl⟩ := hz
    simp only [baseSites, List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at * <;> nlinarith

/-- The odd-first cell cover excludes the grade threshold. -/
theorem odd_cover_above (n k : ℤ) (hn : 3 ≤ n) (hnk : n = 2 * k + 1)
    (z : ℤ × ℤ)
    (hcover : (∃ j : ℤ, 0 ≤ j ∧ 2 * j ≤ n - 3 ∧ OddBlock j z) ∨ OddFinal k z) :
    -5 * n < n * z.1 - (2 * n + 1) * z.2 := by
  rcases hcover with ⟨j, hj, hjmax, h⟩ | h
  · exact odd_block_above n j hn hj hjmax z h
  · exact odd_final_above n k hn hnk z h

/-- The shifted even-first `H` inequality supplies the weaker grade threshold used above. -/
theorem even_shift_grade (q : Fraction) (n : ℤ) (hn : 3 ≤ n)
    (hnum : q.num = n) (hden : q.den = 2 * n - 1) (z : ℤ × ℤ)
    (hQ : InH q (z - (3, 5))) :
    n * z.1 - (2 * n - 1) * z.2 ≤ -5 * n + 5 := by
  have ha : n - 1 ≤ aOf q (decide (((z - (3, 5)).1 + (z - (3, 5)).2) % 2 = 0)) := by
    unfold aOf
    rw [hnum, hden]
    split_ifs
    · apply le_min <;> omega
    · omega
  have ht := hQ.2.1
  simp only [tCo, hnum, hden, Prod.fst_sub, Prod.snd_sub] at ht
  change n * (z.1 - 3) - (2 * n - 1) * (z.2 - 5) ≤
    (2 * n - 1) + n - aOf q (decide (((z - (3, 5)).1 + (z - (3, 5)).2) % 2 = 0)) at ht
  nlinarith

/-- The shifted odd-first `H` inequality supplies the grade threshold used above. -/
theorem odd_shift_grade (q : Fraction) (n : ℤ) (hn : 3 ≤ n)
    (hnum : q.num = n) (hden : q.den = 2 * n + 1) (z : ℤ × ℤ)
    (hQ : InH q (z - (-5, 1))) :
    n * z.1 - (2 * n + 1) * z.2 ≤ -5 * n := by
  have ha : n ≤ aOf q (decide (((z - (-5, 1)).1 + (z - (-5, 1)).2) % 2 = 0)) := by
    unfold aOf
    rw [hnum, hden]
    split_ifs
    · apply le_min <;> omega
    · omega
  have ht := hQ.2.1
  simp only [tCo, hnum, hden, Prod.fst_sub, Prod.snd_sub] at ht
  change n * (z.1 - (-5)) - (2 * n + 1) * (z.2 - 1) ≤
    (2 * n + 1) + n - aOf q (decide (((z - (-5, 1)).1 + (z - (-5, 1)).2) % 2 = 0)) at ht
  nlinarith

/-- With the explicit cell cover and height bound, even-first contact lies at `(5,5)`. -/
theorem even_contact_singleton (q : Fraction) (n : ℤ) (hn : 3 ≤ n)
    (hnum : q.num = n) (hden : q.den = 2 * n - 1) (z : ℤ × ℤ)
    (hcover : EvenInitial z ∨ ∃ j : ℤ, 1 ≤ j ∧ EvenBlock j z)
    (hy : 5 ≤ z.2) (hQ : InH q (z - (3, 5))) : z = (5, 5) :=
  even_cover_low n hn z hcover hy (even_shift_grade q n hn hnum hden z hQ)

/-- With the explicit cell cover, odd-first horizontal contact is impossible. -/
theorem odd_contact_empty (q : Fraction) (n k : ℤ) (hn : 3 ≤ n)
    (hnk : n = 2 * k + 1) (hnum : q.num = n) (hden : q.den = 2 * n + 1)
    (z : ℤ × ℤ)
    (hcover : (∃ j : ℤ, 0 ≤ j ∧ 2 * j ≤ n - 3 ∧ OddBlock j z) ∨ OddFinal k z)
    (hQ : InH q (z - (-5, 1))) : False := by
  have hlt := odd_cover_above n k hn hnk z hcover
  have hle := odd_shift_grade q n hn hnum hden z hQ
  omega

end FLatticePaper.Tiles.WeakAltSmallParentGeometry
