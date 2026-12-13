import FLatticePaper.Tiles.EvenPhaseZeroACJoinAll
import FLatticePaper.Tiles.SubOddCopy

/-! The actual phase-zero D–B cell join. -/
namespace FLatticePaper.Tiles.EvenPhaseZeroDBJoin
open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard StandardClause SiteInduction SiteHullEven SiteHullOdd CellFourEven CellFourTests
open SurgicalAlt SurgicalDict EvenSixStandardCore EvenFamilyEntryConnectivity EvenSixCoreConnectivityReduction

theorem two_den_le_t (f : Fraction) (hp : 0 < f.num ∧ f.num < f.den) : 2*f.den ≤ tOf f := by
  have hd : 0 ≤ f.den * (f.den - 2) := mul_nonneg (by omega) (by omega)
  have hn : 0 ≤ f.num * (2*f.den - f.num) := mul_nonneg (by omega) (by omega)
  unfold tOf
  nlinarith

/-- The second cell of any standard odd tile. -/
theorem odd_one_cell (u : Word) : gOne ∈ cellTileOf (oddTile u) := by
  let f := curO u
  have hp : 0 < f.num ∧ f.num < f.den := curO_pos_lt u
  have hodd : (f.num + f.den) % 2 = 1 := curO_odd u
  have hT := two_den_le_t f hp
  have hK : f.num ≤ max (f.den - 2*f.num) f.num := le_max_right _ _
  have hL : min (f.den-f.num) (3*f.num-f.den) ≤ f.den-f.num := min_le_left _ _
  have ht :
      (2*f.den-tOf f-cellK f (decide (((1:ℤ)+0)%2=0)) ≤ tCo f (1,0) ∧
       tCo f (1,0) ≤ cellK f (decide (((1:ℤ)+0)%2=0))) ∧
      (lOf f (decide (((1:ℤ)+0)%2=0)) ≤ sCo f (1,0) ∧
       sCo f (1,0) ≤ 2*tOf f-2*(f.den-f.num)-lOf f (decide (((1:ℤ)+0)%2=0))) := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · norm_num [cellK,tCo]
      linarith only [hT,hK,hp.1]
    · change f.num * 1 - f.den * 0 ≤ max (f.den - 2 * f.num) f.num
      simp only [mul_one,mul_zero,sub_zero]
      exact hK
    · change min (f.den - f.num) (3 * f.num - f.den) ≤
        (f.den + f.num) * 1 + (f.den - f.num) * 0
      simp only [mul_one,mul_zero,add_zero]
      exact hL.trans (by linarith only [hp.1])
    · norm_num [lOf,sCo]
      linarith only [hT,hL,hp.1]
  have hc := (cell_four_tests_iff f hodd hp.1 hp.2 (1,0)).mpr ht
  rw [SubCriteria.mem_cellTileOf_iff]
  simp only [gOne,cellCorners,Finset.insert_subset_iff,Finset.singleton_subset_iff,SubOddCopy.mem_oddTile_iff]
  simpa [f,gI,Prod.mk_add_mk] using hc

/-- The cell at the second even generator, one east and one south. -/
theorem even_second_cell (u : Word) :
    texV2 (curE u) + gOne - gI ∈ cellTileOf (evenTile u) := by
  let f := curE u
  have hp : 0 < f.num ∧ f.num < f.den := curE_pos_lt u
  have hev : (f.num + f.den) % 2 = 0 := curE_num_add_den_even u
  have hT := two_den_le_t f hp
  have hpar : (f.num-f.den+1 + (f.num+f.den-1)) % 2 = 0 := by omega
  let z : GInt := (f.num-f.den+1, f.num+f.den-1)
  have htc : tCo f z = f.den+f.num-tOf f := by simp [z,tCo,tOf]; ring
  have hsc : sCo f z = 2*f.num := by simp [z,sCo]; ring
  have ht :
      (2*f.den-tOf f-cellK f (decide ((z.1+z.2)%2=0)) ≤ tCo f z ∧
       tCo f z ≤ cellK f (decide ((z.1+z.2)%2=0))) ∧
      (lOf f (decide ((z.1+z.2)%2=0)) ≤ sCo f z ∧
       sCo f z ≤ tOf f-2*(f.den-f.num)-lOf f (decide ((z.1+z.2)%2=0))) := by
    have hz : (z.1+z.2)%2=0 := by simpa [z] using hpar
    simp only [hz,decide_true,cellK,lOf,ite_true,htc,hsc]
    constructor <;> constructor <;> nlinarith
  have hc := (cell_four_tests_even f hev hp.1 hp.2 z).mpr ht
  rw [SubCriteria.mem_cellTileOf_iff]
  simp only [cellCorners,Finset.insert_subset_iff,Finset.singleton_subset_iff,SubEvenCopy.mem_evenTile_iff]
  simpa [f,z,texV2,gOne,gI,Prod.mk_add_mk,Prod.mk_sub_mk] using hc

/-- The two relevant actual offsets at phase zero. -/
theorem phase_zero_db_offsets (w : Word) (hp : phase w = 0) :
    copyOffset w .p1Minus = evenDoublingShift w + texV2 (parentsAt w).even ∧
    evenDoublingShift w + copyOffset w .dsQ1Plus = evenDoublingShift w := by
  constructor
  · simp [copyOffset,evenDoublingShift,altQ0Coeff,coeffOff,altShifts,hp,texV1Odd,texV1Even,texV2]
    constructor <;> ring
  · simp [copyOffset,altQ0Coeff,coeffOff,hp]

/-- The actual D and B copies share a vertical edge for every nonbase phase-zero word. -/
theorem join_all (w : Word) (hw : ¬ IsBase w) (hp : phase w = 0) : Join (copyD w) (copyB w) := by
  have hno2 : ∃ x ∈ w, x ≠ Digit.two := by
    by_contra hn
    apply hw
    right; right
    intro x hx
    by_contra hne
    exact hn ⟨x,hx,hne⟩
  obtain ⟨v,_,hv,hvf⟩ := regEven_exists w hno2
  obtain ⟨u,hu⟩ := (parent_registers w hw).1
  have he : texV2 (parentsAt w).even + gOne - gI ∈ cellTileOf (stateAt w).tEven := by
    rw [hv,hvf]
    exact even_second_cell v
  have ho : gOne ∈ cellTileOf (stateAt w).tOdd := by
    rw [hu]
    exact odd_one_cell u
  obtain ⟨hB,hD⟩ := phase_zero_db_offsets w hp
  refine ⟨evenDoublingShift w + texV2 (parentsAt w).even + gOne - gI, ?_,
    evenDoublingShift w + texV2 (parentsAt w).even + gOne, ?_, Or.inr ?_⟩
  · change _ ∈ shift (cellTileOf (stateAt w).tEven) (evenDoublingShift w + copyOffset w .dsQ1Plus)
    rw [hD,mem_shift]
    convert he using 1
    abel
  · change _ ∈ shift (cellTileOf (stateAt w).tOdd) (copyOffset w .p1Minus)
    rw [hB,mem_shift]
    convert ho using 1
    abel
  · right; right; left
    abel
end FLatticePaper.Tiles.EvenPhaseZeroDBJoin
