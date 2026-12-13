import FLatticePaper.Tiles.CorrectedLQFam
import FLatticePaper.Tiles.LStepSepEven
import FLatticePaper.Tiles.StdHalfTurnCentre

/-! The short even correction heads at a two-prefix. -/

namespace FLatticePaper.Tiles.CorrectedLQShortHeads

open FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
open Standard JointFamily LCorrecProps CorrectedCellsBands

/-- A positive run of twos followed by threes. -/
def word (m k : ℕ) : Word := List.replicate (m + 1) Digit.two ++ List.replicate k Digit.three

theorem strip_word (m k : ℕ) :
    stripTrailing Digit.three (word m k) = List.replicate (m + 1) Digit.two := by
  simpa [word, List.replicate_succ', List.append_assoc] using
    JointRot.strip_of_defined Digit.three Digit.two (by decide) (List.replicate m Digit.two) k

theorem count_word (m k : ℕ) : trailingCount Digit.three (word m k) = k := by
  induction k with
  | zero => simp [word, trailingCount]
  | succ k ih =>
    have hw : word m (k + 1) = word m k ++ [Digit.three] := by
      simp [word, List.replicate_succ', List.append_assoc]
    rw [hw, JointRot.trailingCount_snoc]
    simpa using congrArg Nat.succ ih

theorem phase_word (m k : ℕ) : W1Odd (word m k) = false := by
  rw [word, JointRot.W1Odd_append_replicate _ _ _ (by decide)]
  simp [W1Odd, phase, List.count_replicate]

/-- The offset of either head in the short correction. -/
theorem head_offset (m k i : ℕ) (plus : Bool) :
    (JointRot.eHead cellData (fun v => domOdo (oddTile v))
      (fun v => domOdo (evenTile v)) (fun v => domOdo (altOddT v))
      (fun v => domOdo (altEvenT v)) (word m k) plus i).off =
      if plus then (-(i : ℤ), 2 + (i : ℤ) * (2 * (m : ℤ) + 3))
      else (2 + 2 * ((k : ℤ) + 1) * ((m : ℤ) + 1) - (2 * (m : ℤ) + 3) + (i : ℤ),
        1 + 2 * ((k : ℤ) + 1) * ((m : ℤ) + 1) + 2 + 2 * ((k : ℤ) + 1) * (2 * (m : ℤ) + 3) - 1 - (6 * (m : ℤ) + 5) - (2 + (i : ℤ) * (2 * (m : ℤ) + 3))) := by
  have hl : (List.replicate (m + 1) Digit.two).getLast? = some Digit.two := by
    rw [List.replicate_succ']
    simp
  simp only [JointRot.eHead, strip_word, count_word, JointRot.eK, phase_word, hl,
    evenLInitOff, q0Off, SurgicalDict.offsetQ0, Bool.false_eq_true, if_false]
  cases plus <;> apply Prod.ext <;>
    simp [evenKCoeff, altOff, SurgicalAlt.coeffOff,
      vP1, vP2, vQ1, vQ2, word, JointRot.parents_append_threes, BaseTileProps.parents_two,
      texV1Odd, texV1Even, texV2] <;> ring

/-- The head is invariant under its half-turn. -/
theorem half_turn_head (m : ℕ) (z : Site) (hz : z ∈ altOddT (LBaseHeads.twos m)) :
    ((2 * (m : ℤ) + 3, 6 * (m : ℤ) + 5) : Site) - z ∈ altOddT (LBaseHeads.twos m) := by
  rw [LBaseHeads.mem_head] at hz ⊢
  simp only [Prod.fst_sub, Prod.snd_sub] at *
  have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  rcases hz with ⟨_, h⟩
  rcases h with h | h | h | h | h | h <;> simp only [AltRotBase.boxP, AltRotBase.nearP] at * <;> omega

/-- The periods of the even tile. -/
theorem periods (m k : ℕ) :
    texV1Even (SiteInduction.curE (word m k)) =
      (1 + 2 * ((k : ℤ) + 1) * ((m : ℤ) + 2), 1 + 2 * ((k : ℤ) + 1) * ((m : ℤ) + 1)) ∧
    texV2 (SiteInduction.curE (word m k)) =
      (-2 * ((k : ℤ) + 1), 2 + 2 * ((k : ℤ) + 1) * (2 * (m : ℤ) + 3)) := by
  constructor <;> ext <;>
    simp [word, SiteInduction.curE, JointRot.parents_append_threes, BaseTileProps.parents_two,
      Parents.current, Parents.combine, texV1Even, texV2] <;> ring

/-- The local domain of a head is the alternate odd tile of the preceding run of twos. -/
theorem head_dom (m k i : ℕ) (plus : Bool) :
    (JointRot.eHead cellData (fun v => domOdo (oddTile v))
      (fun v => domOdo (evenTile v)) (fun v => domOdo (altOddT v))
      (fun v => domOdo (altEvenT v)) (word m k) plus i).odo.dom =
      altOddT (LBaseHeads.twos m) := by
  simp only [JointRot.eHead, strip_word]
  rw [show List.replicate (m + 1) Digit.two = LBaseHeads.twos m ++ [Digit.two] from List.replicate_succ']
  simp [WeakStepPaper.regsAt_snoc, SurgicalWeak.regStep, SurgicalWeak.regOdo, domOdo]

/-- Determinant bounds for a translated short head. -/
theorem determinant_bounds (d n i x y : ℤ) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hi : 0 ≤ i) (hi' : i ≤ 2*n-2)
    (hs₁ : -4 ≤ y-x) (hs₂ : y-x ≤ 4*d-2)
    (hl₁ : -4*d ≤ 2*d*y-(2*d-2)*x)
    (hl₂ : 2*d*y-(2*d-2)*x ≤ 8*d^2-4*d-2)
    (ht₁ : 0 ≤ (2*d-1)*x+y) (ht₂ : (2*d-1)*x+y ≤ 4*d^2+2*d-6)
    (hx₁ : -1 ≤ x) (hx₂ : x ≤ 2*d) :
    let u : Site := (1+2*n*d, 1+2*n*(d-1));
    let v : Site := (-2*n, 2+2*n*(2*d-1));
    let z : Site := (x-i, y+2+i*(2*d-1));
    (-2 : ℤ) ≤ cross u z ∧ cross u z ≤ cross u v-u.2 ∧
      2 ≤ cross z v ∧ cross z v ≤ cross u v := by
  dsimp only
  have hd0 : 0 ≤ d := by omega
  have hn0 : 0 ≤ n := by omega
  have hc : 0 ≤ 4*d^2-2 := by nlinarith
  have hnd : 0 ≤ n*d := mul_nonneg hn0 hd0
  have hdi : 0 ≤ d*i := mul_nonneg hd0 hi
  have hnc : 0 ≤ n*(4*d^2-2) := mul_nonneg hn0 hc
  have hic : 0 ≤ i*(4*d^2-2) := mul_nonneg hi hc
  have hnic : 0 ≤ n*(i*(4*d^2-2)) := mul_nonneg hn0 hic
  have hnl : 0 ≤ n*(2*d*y-(2*d-2)*x+4*d) :=
    mul_nonneg hn0 (by linarith)
  have hnu : 0 ≤ n*(8*d^2-4*d-2-(2*d*y-(2*d-2)*x)) :=
    mul_nonneg hn0 (by linarith)
  have hcb : 0 ≤ 2*d+(4*d^2-2)*n := by nlinarith
  have hci : 0 ≤ (2*n-2-i)*(2*d+(4*d^2-2)*n) :=
    mul_nonneg (by omega) hcb
  have hnt : 0 ≤ n*((2*d-1)*x+y) := mul_nonneg hn0 ht₁
  have htu : 0 ≤ n*(4*d^2+2*d-6-((2*d-1)*x+y)) :=
    mul_nonneg hn0 (by linarith)
  have hnn : 0 ≤ n*(n-1) := mul_nonneg hn0 (by omega)
  have hnnc : 0 ≤ (8*d^2-4)*(n*(n-1)) :=
    mul_nonneg (by nlinarith) hnn
  have hdn : 0 ≤ (4*d+4)*(n-1) := mul_nonneg (by nlinarith) (by omega)
  simp only [cross]
  constructor
  · nlinarith only [hs₁, hnl, hnic, hdi]
  constructor
  · nlinarith only [hci, hnu, hnd, hs₂]
  constructor
  · nlinarith only [hx₁, hnt, hi']
  · nlinarith only [hnnc, hdn, hx₂, htu, hi]

/-- The checkerboard parity agrees with the transverse coordinate of the base head. -/
theorem head_parity (d i x y : ℤ) :
    (x-i+(y+2+i*(2*d-1))) % 2 = ((2*d-1)*x+y) % 2 := by
  have h : x-i+(y+2+i*(2*d-1)) =
      ((2*d-1)*x+y) + 2*(1+(d-1)*(i-x)) := by ring
  rw [h, Int.add_emod, Int.mul_emod]
  simp

/-- On the odd checkerboard class the transverse lower bound is stronger. -/
theorem odd_transverse_bound (d n i x y : ℤ) (hn : 1 ≤ n)
    (hi : i ≤ 2*n-2) (hx : -1 ≤ x) (ht : 0 ≤ (2*d-1)*x+y)
    (hp : (x-i+(y+2+i*(2*d-1))) % 2 = 1) :
    2*n+2 ≤ cross ((x-i, y+2+i*(2*d-1)) : Site)
      ((-2*n, 2+2*n*(2*d-1)) : Site) := by
  rw [head_parity] at hp
  have ht' : 1 ≤ (2*d-1)*x+y := by omega
  have hnt : 0 ≤ n*((2*d-1)*x+y-1) :=
    mul_nonneg (by omega) (by omega)
  simp only [cross]
  nlinarith

/-- The short translated head satisfies the four even-tile band tests. -/
theorem band_of_bounds (d n i x y : ℤ) (hd : 2 ≤ d) (hn : 1 ≤ n)
    (h₁ : -2 ≤ cross ((1+2*n*d, 1+2*n*(d-1)) : Site) (x-i, y+2+i*(2*d-1)))
    (h₂ : cross ((1+2*n*d, 1+2*n*(d-1)) : Site) (x-i, y+2+i*(2*d-1)) ≤
      cross ((1+2*n*d, 1+2*n*(d-1)) : Site) (-2*n, 2+2*n*(2*d-1)) - (1+2*n*(d-1)))
    (h₃ : 2 ≤ cross ((x-i, y+2+i*(2*d-1)) : Site) (-2*n, 2+2*n*(2*d-1)))
    (h₄ : cross ((x-i, y+2+i*(2*d-1)) : Site) (-2*n, 2+2*n*(2*d-1)) ≤
      cross ((1+2*n*d, 1+2*n*(d-1)) : Site) (-2*n, 2+2*n*(2*d-1)))
    (ho : (x-i+(y+2+i*(2*d-1))) % 2 = 1 →
      2*n+2 ≤ cross ((x-i, y+2+i*(2*d-1)) : Site) (-2*n, 2+2*n*(2*d-1))) :
    Band (1+2*n*d, 1+2*n*(d-1)) (-2*n, 2+2*n*(2*d-1)) 0 0
      (x-i, y+2+i*(2*d-1)) := by
  have hp : 0 ≤ n*(d-2) := mul_nonneg (by omega) (by omega)
  have hp' : 0 ≤ n*(d-1) := mul_nonneg (by omega) (by omega)
  have ha : ¬ 3*(1+2*n*(d-1)) ≤ 1+2*n*d := by nlinarith
  have hb : 3*(2*n) ≤ 2+2*n*(2*d-1) := by nlinarith
  by_cases hpar : (x-i+(y+2+i*(2*d-1))) % 2 = 1
  · have ho' := ho hpar
    simp [Band, allowances, probe, oddSite, mulI, hpar, ha, hb, cross] at *
    constructor <;> [nlinarith; constructor <;> [nlinarith; constructor <;> nlinarith]]
  · simp [Band, allowances, probe, oddSite, mulI, hpar, ha, hb, cross] at *
    constructor <;> [nlinarith; constructor <;> [nlinarith; constructor <;> nlinarith]]

/-- Every short plus-head translate lies in the even tile. -/
theorem plus_translate_mem (m k i : ℕ) (hi : i < 2*k+1) (z : Site)
    (hz : z ∈ altOddT (LBaseHeads.twos m)) :
    z + ((-(i : ℤ), 2+(i : ℤ)*(2*(m : ℤ)+3)) : Site) ∈ evenTile (word m k) := by
  have hs := LBaseHeads.head_strip m z hz
  have hl := LPairBase.lam_alt_twos m z hz
  have ht := LDisjointBase.head_s_twos m z hz
  rw [LDisjointBase.bO_twos] at ht
  have hx : -1 ≤ z.1 ∧ z.1 ≤ 2*(m : ℤ)+4 := by
    have h := (LBaseHeads.mem_head m z).mp hz |>.2
    rcases h with h | h | h | h | h | h <;> omega
  have hi' : (i : ℤ) ≤ 2*((k : ℤ)+1)-2 := by
    have h : i ≤ 2*k := by omega
    have h' : (i : ℤ) ≤ 2*(k : ℤ) := by exact_mod_cast h
    omega
  have hbounds := determinant_bounds ((m : ℤ)+2) ((k : ℤ)+1) (i : ℤ) z.1 z.2
    (by omega) (by omega) (by positivity) hi'
    (by linarith [hs.1]) (by linarith [hs.2])
    (by simp only [cross] at hl; nlinarith [hl.1])
    (by simp only [cross] at hl; nlinarith [hl.2])
    (by simp only [cross] at ht; nlinarith [ht.1])
    (by simp only [cross] at ht; nlinarith [ht.2])
    (by omega) (by omega)
  have hodd := odd_transverse_bound ((m : ℤ)+2) ((k : ℤ)+1) (i : ℤ) z.1 z.2
    (by omega) hi' hx.1 (by simp only [cross] at ht; nlinarith [ht.1])
  have hb := band_of_bounds ((m : ℤ)+2) ((k : ℤ)+1) (i : ℤ) z.1 z.2
    (by omega) (by omega) hbounds.1 hbounds.2.1 hbounds.2.2.1 hbounds.2.2.2 hodd
  rw [CorrectedCellsBands.even_band]
  obtain ⟨hu, hv⟩ := periods m k
  have hu' : texV1Even (SiteInduction.curE (word m k)) =
      ((1+2*((k : ℤ)+1)*((m : ℤ)+2), 1+2*((k : ℤ)+1)*(((m : ℤ)+2)-1)) : Site) := by
    rw [hu]
    apply Prod.ext
    · rfl
    · dsimp only
      ring
  have hv' : texV2 (SiteInduction.curE (word m k)) =
      ((-2*((k : ℤ)+1), 2+2*((k : ℤ)+1)*(2*((m : ℤ)+2)-1)) : Site) := by
    rw [hv]
    apply Prod.ext
    · rfl
    · dsimp only
      ring
  rw [hu', hv']
  have he : z + ((-(i : ℤ), 2+(i : ℤ)*(2*(m : ℤ)+3)) : Site) =
      ((z.1-(i : ℤ), z.2+2+(i : ℤ)*(2*((m : ℤ)+2)-1)) : Site) := by
    ext <;> simp <;> ring
  rw [he]
  exact hb

/-- Both short head strings are contained in the even tile. -/
theorem head_cells_subset (m k i : ℕ) (hi : i < 2*k+1) (plus : Bool) :
    (JointRot.eHead cellData (fun v => domOdo (oddTile v))
      (fun v => domOdo (evenTile v)) (fun v => domOdo (altOddT v))
      (fun v => domOdo (altEvenT v)) (word m k) plus i).placed ⊆ evenTile (word m k) := by
  intro y hy
  let h := fun b => JointRot.eHead cellData (fun v => domOdo (oddTile v))
      (fun v => domOdo (evenTile v)) (fun v => domOdo (altOddT v))
      (fun v => domOdo (altEvenT v)) (word m k) b i
  have hz : y - (h plus).off ∈ altOddT (LBaseHeads.twos m) := by
    have hh := (EvenPlusBase.placed_iff (h plus) y).mp hy
    rw [head_dom] at hh
    exact hh
  cases plus with
  | true =>
    have hp := plus_translate_mem m k i hi (y-(h true).off) hz
    have he : (h true).off = ((-(i : ℤ), 2+(i : ℤ)*(2*(m : ℤ)+3)) : Site) := by
      simpa [h] using head_offset m k i true
    rw [← he] at hp
    simpa using hp
  | false =>
    let z := y-(h false).off
    let r := ((2*(m : ℤ)+3, 6*(m : ℤ)+5) : Site)-z
    have hr : r ∈ altOddT (LBaseHeads.twos m) := half_turn_head m z hz
    have hp := plus_translate_mem m k i hi r hr
    have ht := MarksIn.halfTurn_evenTile (word m k) _ hp
    have he : (h false).off =
        ((2 + 2 * ((k : ℤ) + 1) * ((m : ℤ) + 1) - (2 * (m : ℤ) + 3) + (i : ℤ),
        1 + 2 * ((k : ℤ) + 1) * ((m : ℤ) + 1) + 2 + 2 * ((k : ℤ) + 1) * (2 * (m : ℤ) + 3) - 1 - (6 * (m : ℤ) + 5) - (2 + (i : ℤ) * (2 * (m : ℤ) + 3))) : Site) := by
      simpa [h] using head_offset m k i false
    have hc : SiteStrings.halfTurn (evenTile (word m k))
        (r + ((-(i : ℤ), 2+(i : ℤ)*(2*(m : ℤ)+3)) : Site)) = y := by
      change SiteStrings.halfTurnCentre (evenTile (word m k)) - _ = _
      rw [StdHalfTurnCentre.stdCentre_even]
      change texV1Even (SiteInduction.curE (word m k)) + texV2 (SiteInduction.curE (word m k)) +
        ((1,-1) : Site) - _ = _
      rw [(periods m k).1, (periods m k).2]
      rw [show r = ((2*(m : ℤ)+3, 6*(m : ℤ)+5) : Site) - (y-(h false).off) from rfl, he]
      ext <;> simp <;> ring
    rwa [hc] at ht

end FLatticePaper.Tiles.CorrectedLQShortHeads
