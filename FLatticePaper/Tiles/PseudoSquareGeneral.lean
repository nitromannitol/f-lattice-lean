import FLatticePaper.Tiles.PseudoSquareExtension
import FLatticePaper.Tiles.ClosedWalkOdd
import FLatticePaper.Tiles.AlmostTilingAssembly
import FLatticePaper.Tiles.CellExtremes

/-! # Item (ii) of `lemma:common-extension-pseudo-square` for a general pseudo-square

`pseudoSquare_closed_walks`: for a site set `T` whose cells form a simple tile with the boundary word
`G(w_h) * G(w_v) * hat(rev G(w_h)) * hat(rev G(w_v))` at `0` (the boundary word of a `(w_h, w_v)`-pseudo-square,
`lemma:pseudo-square-boundary-word`), with admissible `G(w_h)` and `-i G(w_v)` (the conditions of
`lemma:almost_square_tiling`), lattice vectors `(v_1, v_2) = (v_{n/d,1}, v_{n/d,2})`, and `g` respecting `(w_h, w_v)` on `T`,
the translates of `g` by `i v_1 + j v_2` with affine factors `i a_{n/d,1} + j a_{n/d,2}` have offsets that are constant on the
unit steps and sum to zero around every closed walk of the overlap graph (E12). The statement also takes:

* that `w_h` and `w_v` are almost palindromes: the hypothesis of the Moreover of `lemma:stacked_zero_one_string`, which the
  proof applies and the statement of the lemma does not include;
* three named inputs that the text asserts in the proof of `lemma:almost_square_tiling` without a proof for a general tile:
  `NoFirstCrossing` (line 934), `NoFarAdjacency` (line 823), and the site-level corner facts `SiteContacts` (line 932, the
  unit gap to the diagonal neighbour, for every translate other than `T ± v_1` and `T ± v_2`). -/

namespace FLatticePaper.Tiles.PseudoSquareGeneral

open FLatticePaper FLatticePaper.Farey FLatticePaper.Construction FLatticePaper.Tiles
  FLatticePaper.Tiles.CommonExtFamily FLatticePaper.Tiles.CommonExtStandard FLatticePaper.Tiles.CommonExtWitness
open FLatticePaper.Tiles.SurgicalWeak (RespectsAnchored)
open FLatticePaper.Tiles.StandardClause (cellTileOf)
open FLatticePaper.Tiles.Standard (HasCornerCell)

/-- **The site-level corner facts** (line 932, for every translate): no site of `T` lies in a translate `T + k v_1 + k' v_2`
with `|k| ≥ 2` or `|k'| ≥ 2`, nor in a diagonal translate `T ± (v_1 + v_2)`, `T ± (v_1 - v_2)`. -/
def SiteContacts (T : Finset GInt) (v1 v2 : GInt) : Prop :=
  (∀ k k' : ℤ, (2 ≤ |k| ∨ 2 ≤ |k'|) → ∀ z ∈ T, z - (k * v1.1 + k' * v2.1, k * v1.2 + k' * v2.2) ∉ T) ∧
    (∀ z ∈ T, z - (v1 + v2) ∉ T ∧ z + (v1 + v2) ∉ T ∧ z - (v1 - v2) ∉ T ∧ z + (v1 - v2) ∉ T)

/-- The offsets at every lattice step, from the constants on the two interfaces and the corner facts. -/
theorem step_constants (T : Finset GInt) (g : GInt → ℤ) (V1 : GInt) (n d κv κh : ℤ)
    (hC : SiteContacts T V1 ((n - d, n + d) : GInt))
    (hv : ∀ z : GInt, z ∈ (↑T : Set GInt) → z - V1 ∈ (↑T : Set GInt) → g z - g (z - V1) = κv)
    (hh : ∀ z : GInt, z ∈ (↑T : Set GInt) → z - -((n - d, n + d) : GInt) ∈ (↑T : Set GInt) →
      g z - g (z - -((n - d, n + d) : GInt)) - (-n * z.1 + d * z.2) = κh) :
    ∃ κ : ℤ × ℤ → ℤ, ∀ (d' : ℤ × ℤ) (y : ℤ × ℤ), y ∈ (↑T : Set (ℤ × ℤ)) →
      y - vP V1 ((n - d, n + d) : GInt) d' ∈ (↑T : Set (ℤ × ℤ)) →
      g y - (g (y - vP V1 ((n - d, n + d) : GInt) d') + dotZ (aP (0, 0) (n, -d) d') y) = κ d' := by
  have hκ : ∀ (d' : ℤ × ℤ) (y : ℤ × ℤ), y ∈ (↑T : Set (ℤ × ℤ)) →
      y - vP (V1) (((n - d, n + d) : GInt)) d' ∈ (↑T : Set (ℤ × ℤ)) →
      g y - (g (y - vP (V1) (((n - d, n + d) : GInt)) d') +
        dotZ (aP (0, 0) (n, -d) d') y) =
        oddKappa κv κh n d d' := by
    intro d' y hy hyd
    rcases d' with ⟨d1, d2⟩
    by_cases h0 : (d1, d2) = (0, 0)
    · simp only [Prod.mk.injEq] at h0
      obtain ⟨rfl, rfl⟩ := h0
      have h00 : y - ((0 : ℤ), (0 : ℤ)) = y := by ext <;> simp
      simp [vP, aP, dotZ, oddKappa, h00]
    · have hd1 := fun z hz => (hC.2 z hz).1
      have hd2 := fun z hz => (hC.2 z hz).2.1
      have hd3 := fun z hz => (hC.2 z hz).2.2.1
      have hd4 := fun z hz => (hC.2 z hz).2.2.2
      have hc := unit_of_contact (P := T) (v1 := V1) (v2 := ((n - d, n + d) : GInt))
        (fun k k' hns z hz => hC.1 k k' hns z hz)
        (fun z hz => ⟨hd1 z hz, hd2 z hz, hd3 z hz, hd4 z hz⟩) h0 (Finset.mem_coe.1 hy)
        (Finset.mem_coe.1 hyd)
      rcases hc with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
      · simp only at e1 e2
        obtain ⟨rfl, rfl⟩ : d1 = 1 ∧ d2 = 0 := ⟨e1, e2⟩
        have e := hv y hy (by simpa [vP] using hyd)
        simp only [vP, aP, dotZ, oddKappa]
        simp
        linarith
      · simp only at e1 e2
        obtain ⟨rfl, rfl⟩ : d1 = -1 ∧ d2 = 0 := ⟨e1, e2⟩
        have hvn : vP (V1) (((n - d, n + d) : GInt)) (-1, 0) = -V1 := by
          ext <;> simp [vP]
        have haP : aP (0, 0) (n, -d) (-1, 0) = (0, 0) := by
          ext <;> simp [aP]
        rw [hvn] at hyd ⊢
        rw [haP]
        have e := hv (y - -V1) hyd
          (by rw [sub_neg_eq_add, add_sub_cancel_right]; exact hy)
        rw [sub_neg_eq_add, add_sub_cancel_right] at e
        have hk : oddKappa κv κh n d (-1, 0) = -κv := by
          simp [oddKappa]
        rw [hk]
        simp only [dotZ, zero_mul, add_zero, sub_neg_eq_add]
        linarith
      · simp only at e1 e2
        obtain ⟨rfl, rfl⟩ : d1 = 0 ∧ d2 = 1 := ⟨e1, e2⟩
        have hvP : vP (V1) (((n - d, n + d) : GInt)) (0, 1) = ((n - d, n + d) : GInt) := by
          ext <;> simp [vP]
        rw [hvP] at hyd
        have hzy : y - ((n - d, n + d) : GInt) - -((n - d, n + d) : GInt) = y := by
          rw [sub_neg_eq_add, sub_add_cancel]
        have e := hh (y - ((n - d, n + d) : GInt)) (by simpa using hyd) (by rw [hzy]; exact hy)
        rw [hzy] at e
        simp only [vP, aP, dotZ, oddKappa, Prod.fst_sub, Prod.snd_sub] at e ⊢
        simp
        linear_combination (-1 : ℤ) * e
      · simp only at e1 e2
        obtain ⟨rfl, rfl⟩ : d1 = 0 ∧ d2 = -1 := ⟨e1, e2⟩
        have hvP : vP (V1) (((n - d, n + d) : GInt)) (0, -1) = -((n - d, n + d) : GInt) := by
          ext <;> simp [vP]
        have haP : aP (0, 0) (n, -d) (0, -1) =
            (-n, d) := by
          ext <;> simp [aP]
        rw [hvP] at hyd ⊢
        rw [haP]
        have hk : oddKappa κv κh n d (0, -1) = κh := by
          simp [oddKappa]
        rw [hk]
        have e := hh y hy hyd
        simp only [dotZ]
        linear_combination e
  exact ⟨oddKappa κv κh n d, hκ⟩

/-! ### The points of the boundary walk lie in `T` -/

theorem scanl_head {α β : Type} (f : α → β → α) (a : α) (l : List β) : ∃ t, l.scanl f a = a :: t := by
  cases l with
  | nil => exact ⟨[], List.scanl_nil⟩
  | cons b bs => exact ⟨_, List.scanl_cons⟩

/-- Each letter of a word gives an edge of its walk. -/
theorem edge_mem_walk (c : GInt) (u : F2Word) (x : Unit4) (rest : F2Word) :
    (c + F2Word.sum u, c + F2Word.sum u + x.vec) ∈
      (F2Word.walk c (u ++ x :: rest)).zip (F2Word.walk c (u ++ x :: rest)).tail := by
  induction u generalizing c with
  | nil =>
    obtain ⟨t, ht⟩ := scanl_head (fun y (s : Unit4) => y + s.vec) (c + x.vec) rest
    simp only [List.nil_append, F2Word.walk, List.scanl_cons, ht, List.tail_cons, List.zip_cons_cons]
    simp [F2Word.sum]
  | cons y u ih =>
    have e := ih (c + y.vec)
    obtain ⟨t, ht⟩ := scanl_head (fun z (s : Unit4) => z + s.vec) (c + y.vec) (u ++ x :: rest)
    have hw : F2Word.walk c (y :: u ++ x :: rest) = c :: F2Word.walk (c + y.vec) (u ++ x :: rest) := by
      unfold F2Word.walk
      rw [List.cons_append, List.scanl_cons]
    have hw' : F2Word.walk (c + y.vec) (u ++ x :: rest) = (c + y.vec) :: t := ht
    rw [hw, List.tail_cons, hw', List.zip_cons_cons, ← hw']
    have hs : c + F2Word.sum (y :: u) = c + y.vec + F2Word.sum u := by
      simp [F2Word.sum, add_assoc]
    rw [hs]
    rw [hw'] at e ⊢
    exact List.mem_cons_of_mem _ e

/-- The two ends of an edge of the boundary walk are in `T`. -/
theorem edge_in (T : Finset GInt) (w : F2Word) (hB : IsBoundaryWordAt (cellTileOf T) (0, 0) w) (u : F2Word) (x : Unit4)
    (rest : F2Word) (hw : w = u ++ x :: rest) : F2Word.sum u ∈ T ∧ F2Word.sum u + x.vec ∈ T := by
  have hmem := edge_mem_walk (0, 0) u x rest
  rw [← hw] at hmem
  have hbe : ((0, 0) + F2Word.sum u, (0, 0) + F2Word.sum u + x.vec) ∈ (cellTileOf T).boundaryEdges := by
    rw [← hB.2.2.2]
    exact List.mem_toFinset.2 hmem
  obtain ⟨s, hs, h1, h2⟩ := CellExtremes.corners_of_boundaryEdge _ _ hbe
  have hsub := (Finset.mem_filter.1 hs).2
  have e1 := hsub h1
  have e2 := hsub h2
  simp only at e1 e2
  rw [show ((0 : ℤ), (0 : ℤ)) + F2Word.sum u = F2Word.sum u from zero_add _] at e1 e2
  exact ⟨e1, e2⟩

/-! ### Item (ii) -/

/-- **Item (ii) of `lemma:common-extension-pseudo-square` for a general pseudo-square** (E12): the translates of `g` by
`i v_1 + j v_2`, with the affine factors `i a_{n/d,1} + j a_{n/d,2}` (`a_{n/d,1} = 0`, `a_{n/d,2} = (n, -d)`), have offsets
that are constant on the unit steps of the overlap graph and sum to zero around each of its closed walks. -/
theorem pseudoSquare_closed_walks (T : Finset GInt) (wh wv : BinaryWord) (n d : ℤ)
    (hhead : wh.head? = some Letter.q) (hlast : wh.getLast? = some Letter.p)
    (hvh : wv.head? = some Letter.p) (hvl : wv.getLast? = some Letter.q)
    (hAPh : IsAlmostPalindrome wh) (hAPv : IsAlmostPalindrome wv)
    (hS : IsSimpleTile (cellTileOf T))
    (hB : IsBoundaryWordAt (cellTileOf T) (0, 0) (boundaryWordOf (gH wh) (gV wv)))
    (hA1 : Admissible (gH wh)) (hA2 : Admissible ((gV wv).map Unit4.mulNegI)) (hcc : HasCornerCell T)
    (hnd : 0 < n ∧ n < d)
    (hv1 : almostV₁ (gH wh) = (d, n) ∨ almostV₁ (gH wh) = (2 * d, 2 * n))
    (hv2 : almostV₂ (gV wv) = (n - d, n + d))
    (hF : NoFirstCrossing (cellTileOf T) (almostV₁ (gH wh)) (almostV₂ (gV wv)))
    (hG : NoFarAdjacency (cellTileOf T) (almostV₁ (gH wh)) (almostV₂ (gV wv)))
    (hC : SiteContacts T (almostV₁ (gH wh)) ((n - d, n + d) : GInt))
    (g : GInt → ℤ) (hR : RespectsAnchored T wh wv g) :
    ∃ κ : ℤ × ℤ → ℤ, ∀ (u : ℤ × ℤ)
      (wk : (overlapGraph (dom (↑T : Set (ℤ × ℤ)) (almostV₁ (gH wh)) ((n - d, n + d) : GInt))).Walk u u),
      walkSum (offFam κ (almostV₁ (gH wh)) ((n - d, n + d) : GInt) (0, 0) (n, -d)) wk = 0 := by
  -- the counts of the vertical word
  have h2 := PseudoSquareWords.almostV2_gV wv hvh hvl
  rw [hv2] at h2
  have e1 := congrArg Prod.fst h2
  have e2 := congrArg Prod.snd h2
  simp only at e1 e2
  have hq : ((wv.count Letter.q : ℕ) : ℤ) = n := by omega
  have hlenZ : ((wv.length : ℕ) : ℤ) = d := by omega
  -- the cells of `T` and of its translates by `v_1` and `-v_2` are disjoint (the almost tiling)
  obtain ⟨huniq, -⟩ := (almost_square_tiling hS hB hA1 hA2 hF hG).1
  have hV1 : almostV₁ (gH wh) ≠ 0 := by
    intro h0
    rcases hv1 with h | h <;> rw [h] at h0 <;> have := congrArg Prod.fst h0 <;> simp at this <;> omega
  have hdisjV : ∀ s, s ∈ cellTileOf T → s - almostV₁ (gH wh) ∈ cellTileOf T → False := by
    intro s hs hsv
    exact hV1 (huniq s 0 (zero_mem_lattice _ _) (almostV₁ (gH wh)) (OverlapStrings.v1_mem_latticeOf _ _)
      (by rw [sub_zero]; exact hs) hsv).symm
  have hmem : ((-(n - d), -(n + d)) : GInt) ∈ latticeOf (almostV₁ (gH wh)) (almostV₂ (gV wv)) :=
    ⟨0, -1, by rw [hv2]; ext <;> simp⟩
  have hdisjH : ∀ s, s ∈ cellTileOf T → s - (-(n - d), -(n + d)) ∈ cellTileOf T → False := by
    intro s hs hsv
    have h := huniq s 0 (zero_mem_lattice _ _) _ hmem (by rw [sub_zero]; exact hs) hsv
    have := congrArg Prod.snd h
    simp at this
    omega
  -- the constants on the two interfaces
  have e : -almostV₂ (gV wv) = ((-(n - d), -(n + d)) : GInt) := by rw [hv2]; rfl
  obtain ⟨κv, hv⟩ := PseudoSquareExtension.vertical_kappa_gen wh wv hhead hlast hvh hvl hAPv T g hR hcc hdisjV
    (PseudoSquareExtension.H2X_v T wh wv hB hA1 hA2 hcc hlast hvh hvl)
    (PseudoSquareExtension.H2Y_v T wh wv hB hA1 hA2 hcc hlast hvh hvl)
  obtain ⟨κh, hh⟩ := PseudoSquareExtension.horizontal_kappa_gen wh wv hhead hlast hvh hvl hAPh T g hR hcc n d hq hlenZ
    hdisjH (by rw [← e]; exact PseudoSquareExtension.H2X_h T wh wv hB hA1 hA2 hcc hlast)
    (by rw [← e]; exact PseudoSquareExtension.H2Y_h T wh wv hB hA1 hA2 hcc hlast)
  obtain ⟨κ, hκ⟩ := step_constants T g (almostV₁ (gH wh)) n d κv κh hC hv hh
  -- adjacent translates meet: four points of the boundary walk
  obtain ⟨w1', hw1⟩ : ∃ w1', gH wh = Unit4.one :: w1' := by
    obtain ⟨-, hh1, -⟩ := hA1
    cases hc : gH wh with
    | nil => rw [hc] at hh1; simp at hh1
    | cons x xs => rw [hc] at hh1; simp at hh1; exact ⟨xs, by rw [hh1]⟩
  obtain ⟨w2', hw2⟩ : ∃ w2', gV wv = Unit4.i :: w2' := by
    obtain ⟨-, hh2, -⟩ := hA2
    cases hc : gV wv with
    | nil => rw [hc] at hh2; simp at hh2
    | cons x xs =>
      rw [hc] at hh2
      simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hh2
      refine ⟨xs, ?_⟩
      cases x <;> first | rfl | (simp [Unit4.mulNegI, Unit4.mulI] at hh2)
  have hwB : boundaryWordOf (gH wh) (gV wv) =
      (gH wh ++ gV wv ++ (F2Word.rev (gH wh)).hat) ++ (F2Word.rev (gV wv)).hat := by
    simp [boundaryWordOf, List.append_assoc]
  obtain ⟨y0, r0, hr0⟩ : ∃ y0 r0, (F2Word.rev (gV wv)).hat = y0 :: r0 := by
    cases hc : (F2Word.rev (gV wv)).hat with
    | nil =>
      have := congrArg List.length hc
      simp [F2Word.hat, F2Word.rev, hw2] at this
    | cons y r => exact ⟨y, r, rfl⟩
  have hp0 := edge_in T _ hB [] Unit4.one (w1' ++ gV wv ++ (F2Word.rev (gH wh)).hat ++ (F2Word.rev (gV wv)).hat)
    (by simp [boundaryWordOf, hw1])
  have hp1 := edge_in T _ hB (gH wh) Unit4.i (w2' ++ (F2Word.rev (gH wh)).hat ++ (F2Word.rev (gV wv)).hat)
    (by simp [boundaryWordOf, hw2])
  have hp2 := edge_in T _ hB (gH wh ++ gV wv ++ (F2Word.rev (gH wh)).hat) y0 r0 (by rw [hwB, hr0])
  have h00 : ((0 : ℤ), (0 : ℤ)) ∈ (↑T : Set (ℤ × ℤ)) := by
    have := hp0.1
    simp only [F2Word.sum, List.map_nil, List.sum_nil] at this
    exact Finset.mem_coe.2 this
  have h10 : ((1 : ℤ), (0 : ℤ)) ∈ (↑T : Set (ℤ × ℤ)) := by simpa [F2Word.sum, Unit4.vec] using hp0.2
  have hv1T : almostV₁ (gH wh) ∈ (↑T : Set (ℤ × ℤ)) := by
    have := hp1.2
    unfold almostV₁ gI
    simpa [Unit4.vec] using this
  have hv2T : ((n - d, n + d) : GInt) + (1, 0) ∈ (↑T : Set (ℤ × ℤ)) := by
    have := hp2.1
    rw [f2sum_append, f2sum_append, sum_hat, sum_rev, PseudoSquareExtension.sum_eq_almostV2 (gV wv), hv2] at this
    have e3 : F2Word.sum (gH wh) + (((n - d, n + d) : GInt) + (1, 0)) + -F2Word.sum (gH wh) =
        ((n - d, n + d) : GInt) + (1, 0) := by abel
    rw [e3] at this
    exact Finset.mem_coe.2 this
  have hA1h := hA1h_of_witness (v2 := ((n - d, n + d) : GInt)) h00 hv1T
  have hA1v := hA1v_of_witness (v1 := almostV₁ (gH wh)) h10 hv2T
  have hA2' := fun x y (h : (overlapGraph (dom (↑T : Set (ℤ × ℤ)) (almostV₁ (gH wh)) ((n - d, n + d) : GInt))).Adj x y) =>
    adj_unit_of_contact (P := T) hC.1 hC.2 h
  refine ⟨κ, fun u wk => ?_⟩
  exact family_closed_walks_zero_paper (↑T : Set (ℤ × ℤ)) g n d (almostV₁ (gH wh)) ((n - d, n + d) : GInt) (0, 0)
    (n, -d) κ hκ hA1h hA1v hA2' rfl rfl hv1 u wk

end FLatticePaper.Tiles.PseudoSquareGeneral
