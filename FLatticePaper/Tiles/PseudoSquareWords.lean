import FLatticePaper.Tiles.BaseCasePseudoSquares
import FLatticePaper.Tiles.PseudoSquareAnchored
import FLatticePaper.Tiles.HBottom

/-! # The positions of the strings of a pseudo-square, for every word

For a horizontal word `w_h` that ends in `p` and a vertical word `w_v` that begins with `p` and ends in `q` (the conventions of
the strings, lines 1283 and 1351 of `paper/farey_recursion.tex`), the positions of the last tiles of the anchored
strings are determined by the vectors `(v_1, v_2) = (Σ G(w_h) + i, Σ G(w_v) - 1)` of `lemma:common-extension-pseudo-square`:

* `lastPos_hString`: the last tile of the forward horizontal string at `0` is at `v_1 - 1 - i`;
* `almostV2_gV`: `v_2 = (#_q w_v - |w_v|, #_q w_v + |w_v|)`;
* `lastPos_vRevString`: the last tile of the reversed vertical string at `0` is at `v_2 + 1 - 2i`. -/

namespace FLatticePaper.Tiles.PseudoSquareWords

open FLatticePaper.Tiles

/-! ### The last position of a placed string -/

theorem length_tileSeqAux (pr : Option Letter) (w : BinaryWord) : (tileSeqAux pr w).length = w.length := by
  induction w generalizing pr with
  | nil => rfl
  | cons l ls ih => rw [HBottom.tileSeqAux_cons, List.length_cons, ih, List.length_cons]

/-- The last position of tiles placed at the partial sums of their offsets. -/
theorem lastPos_zip_scanl {α : Type} (ts : List α) (offs : List GInt) (c : GInt) (h : ts.length = offs.length + 1) :
    ((ts.zip (offs.scanl (· + ·) c)).getLast?.map (·.2)).getD 0 = c + offs.sum := by
  induction offs generalizing ts c with
  | nil =>
    match ts, h with
    | [t], _ => simp
  | cons o os ih =>
    match ts, h with
    | t :: t' :: ts', h =>
      have h' : (t' :: ts').length = os.length + 1 := by simpa using h
      have e := ih (t' :: ts') (c + o) h'
      rw [List.scanl_cons, List.zip_cons_cons, List.getLast?_cons]
      have hne : ((t' :: ts').zip (os.scanl (· + ·) (c + o))) ≠ [] := by
        cases os <;> simp
      obtain ⟨y, hy⟩ := List.getLast?_isSome.2 hne |> Option.isSome_iff_exists.1
      rw [hy] at e ⊢
      simp only [Option.getD_some, Option.map_some] at e ⊢
      rw [e, List.sum_cons, add_assoc]

/-! ### The horizontal string -/

/-- The excess of a tile: the enlarged tile `T^d_{1/1}` carries `1 - i` that the next `p` gives back. -/
def excess : ZTile → GInt
  | .oneD => (1, -1)
  | _ => 0

/-- The last tile of the tile sequence of `l :: ls` after the letter `prev`. -/
def lastTile : Option Letter → Letter → BinaryWord → ZTile
  | prev, l, [] => HBottom.zTileOf prev l
  | _, l, m :: ms => lastTile (some l) m ms

theorem pairSum_step (prev : Option Letter) (l m : Letter) :
    pairSum (HBottom.zTileOf prev l) (HBottom.zTileOf (some l) m) =
      hOffset m + excess (HBottom.zTileOf (some l) m) - excess (HBottom.zTileOf prev l) := by
  rcases prev with _ | ⟨_ | _⟩ <;> cases l <;> cases m <;> decide

/-- The chain of `G` along the tile sequence is the sum of the horizontal offsets, up to the excess of the first and the
last tile. -/
theorem pairChain_tileSeqAux (prev : Option Letter) (l : Letter) (ls : BinaryWord) :
    pairChain (tileSeqAux prev (l :: ls)) =
      (ls.map hOffset).sum + excess (lastTile prev l ls) - excess (HBottom.zTileOf prev l) := by
  induction ls generalizing prev l with
  | nil => simp [tileSeqAux, pairChain, lastTile]
  | cons m ms ih =>
    rw [HBottom.tileSeqAux_cons, HBottom.tileSeqAux_cons, pairChain_cons_cons, ← HBottom.tileSeqAux_cons, ih,
      pairSum_step, lastTile, List.map_cons, List.sum_cons]
    abel

theorem lastTile_of_last_p (prev : Option Letter) (l : Letter) (ls : BinaryWord)
    (h : (l :: ls).getLast? = some Letter.p) : lastTile prev l ls = ZTile.zero := by
  induction ls generalizing prev l with
  | nil =>
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    rcases prev with _ | ⟨_ | _⟩ <;> rfl
  | cons m ms ih =>
    rw [lastTile]
    exact ih (some l) m (by rw [List.getLast?_cons_cons] at h; exact h)

/-- **The last tile of the forward horizontal string** of a word ending in `p` is at `v_1 - 1 - i`. -/
theorem lastPos_hString (wh : BinaryWord) (hl : wh.getLast? = some Letter.p) :
    lastPosOf (hStringAt wh 0) = almostV₁ (gH wh) + (-1, -1) := by
  obtain ⟨l, ls, rfl⟩ : ∃ l ls, wh = l :: ls := by
    cases wh with
    | nil => simp at hl
    | cons l ls => exact ⟨l, ls, rfl⟩
  have hc := pairChain_tileSeqAux none l ls
  rw [lastTile_of_last_p none l ls hl] at hc
  have h0 : excess (HBottom.zTileOf none l) = 0 := by cases l <;> rfl
  have hz : excess ZTile.zero = 0 := rfl
  rw [h0, hz, add_zero, sub_zero] at hc
  have hs : F2Word.sum (gH (l :: ls)) = (ls.map hOffset).sum + (1, 0) := by
    rw [sum_gH_chain]; unfold tileSeq; rw [hc]
  unfold lastPosOf hStringAt
  rw [List.tail_cons, lastPos_zip_scanl _ _ _ (by rw [tileSeq, length_tileSeqAux, List.length_map]; rfl)]
  unfold almostV₁
  rw [hs]
  ext <;> simp [gI]

/-! ### The vertical strings -/

theorem vec_mulI (x : Unit4) : (Unit4.mulI x).vec = (-(x.vec.2), x.vec.1) := by
  cases x <;> rfl

theorem sum_map_mulI (w : F2Word) : F2Word.sum (w.map Unit4.mulI) = (-(F2Word.sum w).2, (F2Word.sum w).1) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp only [F2Word.sum, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, vec_mulI]
    refine Prod.ext ?_ ?_ <;> simp
    all_goals ring

theorem sum_hOffset_flip (ls : BinaryWord) :
    ((flipW ls).map hOffset).sum = ((ls.count Letter.p : ℤ) + 2 * ls.count Letter.q, (ls.count Letter.p : ℤ)) := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    simp only [flipW, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    cases x <;> refine Prod.ext ?_ ?_ <;> simp [flipLetter, hOffset] <;> ring

theorem count_pq (ls : BinaryWord) : ls.count Letter.p + ls.count Letter.q = ls.length := by
  induction ls with
  | nil => rfl
  | cons x xs ih => cases x <;> simp <;> omega

theorem sum_vOffset (ls : BinaryWord) :
    (ls.map vOffset).sum = (-(ls.count Letter.p : ℤ), (ls.count Letter.p : ℤ) + 2 * ls.count Letter.q) := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    cases x <;> refine Prod.ext ?_ ?_ <;> simp [vOffset] <;> ring

theorem getLast_flip (w : BinaryWord) (h : w.getLast? = some Letter.q) : (flipW w).getLast? = some Letter.p := by
  rw [flipW, List.getLast?_map, h]; rfl

/-- **The second vector** `v_2 = Σ G(w_v) - 1` of a vertical word that begins with `p` and ends in `q`. -/
theorem almostV2_gV (wv : BinaryWord) (hh : wv.head? = some Letter.p) (hl : wv.getLast? = some Letter.q) :
    almostV₂ (gV wv) = ((wv.count Letter.q : ℤ) - wv.length, (wv.count Letter.q : ℤ) + wv.length) := by
  obtain ⟨ls, rfl⟩ : ∃ ls, wv = Letter.p :: ls := by
    cases wv with
    | nil => simp at hh
    | cons l ls => simp at hh; exact ⟨ls, by rw [hh]⟩
  have hfl := getLast_flip _ hl
  have hc := pairChain_tileSeqAux none Letter.q (flipW ls)
  have hf : flipW (Letter.p :: ls) = Letter.q :: flipW ls := rfl
  rw [hf] at hfl
  rw [lastTile_of_last_p none Letter.q (flipW ls) hfl] at hc
  have hs : F2Word.sum (gH (Letter.q :: flipW ls)) = ((flipW ls).map hOffset).sum + (1, 0) := by
    rw [sum_gH_chain]; unfold tileSeq; rw [hc]; simp [excess, HBottom.zTileOf]
  unfold almostV₂ gV
  rw [sum_map_mulI, hf, hs, sum_hOffset_flip]
  have hcp := count_pq ls
  simp only [List.count_cons, List.length_cons]
  ext <;> simp [gOne] <;> omega

theorem sum_vRev_pairs (a : Letter) (ls : BinaryWord) :
    (((a :: ls).zip ls).map fun ab => vRevOffset ab.1 ab.2).sum =
      (ls.map vOffset).sum + (((a :: ls).getLast?.map (fun x => if x = Letter.p then (0 : ℤ) else -1)).getD 0 -
        (if a = Letter.p then 0 else -1), 0) := by
  induction ls generalizing a with
  | nil => simp; rfl
  | cons b bs ih =>
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, ih b, List.getLast?_cons_cons, List.map_cons, List.sum_cons]
    cases a <;> cases b <;> refine Prod.ext ?_ ?_ <;> simp [vRevOffset, vOffset] <;> ring

/-- **The last tile of the reversed vertical string** at `0` of a vertical word that begins with `p` and ends in `q` is at
`v_2 + 1 - 2i`. -/
theorem lastPos_vRevString (wv : BinaryWord) (hh : wv.head? = some Letter.p) (hl : wv.getLast? = some Letter.q) :
    lastPosOf (vRevStringAt wv.reverse 0) = (1, -2) + almostV₂ (gV wv) := by
  rw [almostV2_gV wv hh hl]
  obtain ⟨u, x, e⟩ := (List.eq_nil_or_concat wv).resolve_left (by rintro rfl; simp at hh)
  subst e
  simp only [List.concat_eq_append] at hh hl ⊢
  rw [List.getLast?_concat, Option.some.injEq] at hl
  subst hl
  have hu : u.head? = some Letter.p := by
    cases u with
    | nil => simp at hh
    | cons a as => simpa using hh
  rw [List.reverse_concat]
  unfold lastPosOf vRevStringAt
  rw [List.tail_cons, lastPos_zip_scanl _ _ _ (by simp), sum_vRev_pairs]
  have hlast : ((Letter.q :: u.reverse).getLast?.map (fun x => if x = Letter.p then (0 : ℤ) else -1)).getD 0 = 0 := by
    rw [List.getLast?_cons, List.getLast?_reverse, hu]; rfl
  rw [hlast, List.map_reverse, List.sum_reverse, sum_vOffset]
  have hcp := count_pq u
  simp only [List.count_append, List.count_singleton, List.length_append, List.length_singleton]
  ext <;> simp <;> omega

end FLatticePaper.Tiles.PseudoSquareWords
