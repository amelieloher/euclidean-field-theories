module

public import SigmaModel.Proofs.Cost.Tuples.TileCost
public import SigmaModel.Proofs.Bg.Laws.Kernel.Transport

/-!
# Rectangular tile transport for ScreenSparseTraceProduct (L6134–L6141)

The patch-coordinate argument adapts SigmaModel's Cost/Tuples/TileCost.lean
to rectangular destination periods.
-/

public section

open MeasureTheory
open SigmaModel.CostTuples

namespace SigmaModel.ScreenSparse

@[expose] def rectCorner {t w : ℕ} (a : Site t w) (i j : ℕ) : Site t w :=
  a + ((i : ZMod t), (j : ZMod w))

theorem rect_mem {t w v : ℕ} {a x : Site t w} :
    x ∈ square a v ↔ ∃ i < v, ∃ j < v, x = rectCorner a i j := by
  simp only [square, Finset.mem_image, Prod.exists, Finset.mem_product, Finset.mem_range]
  exact ⟨fun ⟨i, j, ⟨hi, hj⟩, h⟩ => ⟨i, hi, j, hj, h.symm⟩,
    fun ⟨i, hi, j, hj, h⟩ => ⟨i, j, ⟨hi, hj⟩, h.symm⟩⟩

theorem rectCorner_add {t w : ℕ} (a : Site t w) (i j x y : ℕ) :
    rectCorner (rectCorner a i j) x y = rectCorner a (i + x) (j + y) := by
  simp [rectCorner, add_assoc]

theorem rectCorner_injective {t w v : ℕ} (a : Site t w) (ht : v ≤ t) (hw : v ≤ w) :
    Function.Injective (fun p : Fin v × Fin v => rectCorner a p.1.val p.2.val) := by
  intro p q h
  simp only [rectCorner, add_right_inj] at h
  exact Prod.ext (Fin.ext (by
    simpa only [Function.comp_apply, Prod.fst, ZMod.val_natCast_of_lt (p.1.isLt.trans_le ht),
      ZMod.val_natCast_of_lt (q.1.isLt.trans_le ht)] using congrArg (ZMod.val ∘ Prod.fst) h))
    (Fin.ext (by
      simpa only [Function.comp_apply, Prod.snd, ZMod.val_natCast_of_lt (p.2.isLt.trans_le hw),
        ZMod.val_natCast_of_lt (q.2.isLt.trans_le hw)] using congrArg (ZMod.val ∘ Prod.snd) h))

noncomputable def rectEquiv {t w v : ℕ} (a : Site t w) (ht : v ≤ t) (hw : v ≤ w) :
    (Fin v × Fin v) ≃ (square a v : Finset (Site t w)) :=
  Equiv.ofBijective (fun p => ⟨rectCorner a p.1.val p.2.val,
    rect_mem.mpr ⟨_, p.1.isLt, _, p.2.isLt, rfl⟩⟩)
    ⟨fun _ _ e => rectCorner_injective a ht hw (congrArg Subtype.val e),
      fun x => by
        obtain ⟨i, hi, j, hj, h⟩ := rect_mem.mp x.property
        exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), Subtype.ext h.symm⟩⟩

private theorem val_add_one {R W : ℕ} [NeZero R] (hWR : W ≤ R) (x : ZMod R)
    (h : x.val + 1 < W) : (x + 1).val = x.val + 1 := by
  have he : x + 1 = ((x.val + 1 : ℕ) : ZMod R) := by simp
  rw [he, ZMod.val_natCast_of_lt (h.trans_le hWR)]

private theorem val_sub_one {R W : ℕ} [NeZero R] (hWR : W ≤ R) (x : ZMod R)
    (h : 0 < x.val) (hlt : x.val < W) : (x - 1).val = x.val - 1 := by
  have he : x - 1 = ((x.val - 1 : ℕ) : ZMod R) := by
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [he, ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le ..) (hlt.trans_le hWR))]

private theorem interior_coords {R W v r₁ r₂ : ℕ} (hWR : W ≤ R)
    (hr₁ : 0 < r₁ ∧ r₁ + v < W) (hr₂ : 0 < r₂ ∧ r₂ + v < W)
    {x : Site R R} (hx : x ∈ square (squareCorner 0 r₁ r₂) v) :
    (0 < x.1.val ∧ x.1.val + 1 < W) ∧ (0 < x.2.val ∧ x.2.val + 1 < W) := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hx
  rw [squareCorner_add]
  simp only [squareCorner, zero_add]
  rw [ZMod.val_natCast_of_lt (by omega : r₁ + i < R),
    ZMod.val_natCast_of_lt (by omega : r₂ + j < R)]
  omega

private theorem patch_coords {R W v r₁ r₂ : ℕ} [NeZero R] (hWR : W ≤ R)
    (hr₁ : 0 < r₁ ∧ r₁ + v < W) (hr₂ : 0 < r₂ ∧ r₂ + v < W)
    {x : Site R R}
    (hx : x ∈ square (squareCorner 0 r₁ r₂) v ∨
      x ∈ Bg.exteriorNeighbours (square (squareCorner 0 r₁ r₂) v)) :
    x.1.val < W ∧ x.2.val < W := by
  rcases hx with hx | ⟨_, y, hy, i, he | he⟩
  · have hh := interior_coords hWR hr₁ hr₂ hx
    exact ⟨by omega, by omega⟩
  · subst x
    have hh := interior_coords hWR hr₁ hr₂ hy
    fin_cases i
    · change (y.1 + 1).val < W ∧ (y.2 + 0).val < W
      rw [val_add_one hWR _ hh.1.2, add_zero]
      exact ⟨hh.1.2, by omega⟩
    · change (y.1 + 0).val < W ∧ (y.2 + 1).val < W
      rw [val_add_one hWR _ hh.2.2, add_zero]
      exact ⟨by omega, hh.2.2⟩
  · subst y
    have hh := interior_coords hWR hr₁ hr₂ hy
    fin_cases i
    · change (0 < (x.1 + 1).val ∧ (x.1 + 1).val + 1 < W) ∧ _ at hh
      have hx' := val_sub_one hWR (x.1 + 1) hh.1.1 (by omega)
      rw [add_sub_cancel_right] at hx'
      simp [step] at hh
      exact ⟨by omega, by omega⟩
    · change _ ∧ (0 < (x.2 + 1).val ∧ (x.2 + 1).val + 1 < W) at hh
      have hx' := val_sub_one hWR (x.2 + 1) hh.2.1 (by omega)
      rw [add_sub_cancel_right] at hx'
      simp [step] at hh
      exact ⟨by omega, by omega⟩

private theorem patch_step {S t w W v r₁ r₂ : ℕ} [NeZero S] (hWS : W ≤ S)
    (hr₁ : 0 < r₁ ∧ r₁ + v < W) (hr₂ : 0 < r₂ ∧ r₂ + v < W)
    (o : Site t w) (i : Fin 2) (x : Site S S)
    (hx : x ∈ bondsMeeting (square (squareCorner 0 r₁ r₂) v) i) :
    rectCorner o (x + step S S i).1.val (x + step S S i).2.val =
      rectCorner o x.1.val x.2.val + step t w i := by
  suffices h : (i = 0 → x.1.val + 1 < W) ∧ (i = 1 → x.2.val + 1 < W) by
    fin_cases i
    · have e := val_add_one hWS x.1 (h.1 rfl)
      simp [step, rectCorner, e, add_assoc]
    · have e := val_add_one hWS x.2 (h.2 rfl)
      simp [step, rectCorner, e, add_assoc]
  rcases Finset.mem_union.mp hx with hx | hx
  · have hh := interior_coords hWS hr₁ hr₂ hx
    exact ⟨fun _ => hh.1.2, fun _ => hh.2.2⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hh := interior_coords hWS hr₁ hr₂ hy
    constructor
    · rintro rfl
      simp [step, val_sub_one hWS _ hh.1.1 (show y.1.val < W by omega)]
      omega
    · intro hi
      subst i
      simp [step, val_sub_one hWS _ hh.2.1 (show y.2.val < W by omega)]
      omega

private theorem patch_map_injective {S t w W : ℕ} [NeZero S]
    (hWt : W ≤ t) (hWw : W ≤ w) (o : Site t w) :
    Set.InjOn (fun x : Site S S => rectCorner o x.1.val x.2.val)
      {x | x.1.val < W ∧ x.2.val < W} := by
  intro x hx y hy he
  let p : Fin W × Fin W := (⟨x.1.val, hx.1⟩, ⟨x.2.val, hx.2⟩)
  let q : Fin W × Fin W := (⟨y.1.val, hy.1⟩, ⟨y.2.val, hy.2⟩)
  have h : p = q := rectCorner_injective o hWt hWw he
  apply Prod.ext
  · simpa only [p, q, ZMod.natCast_zmod_val] using
      congrArg (fun t : Fin W × Fin W => (t.1.val : ZMod S)) h
  · simpa only [p, q, ZMod.natCast_zmod_val] using
      congrArg (fun t : Fin W × Fin W => (t.2.val : ZMod S)) h

private theorem child_law_relabel {S t w W v r₁ r₂ n : ℕ} [NeZero S]
    (hWS : W ≤ S) (hWt : W ≤ t) (hWw : W ≤ w)
    (hr₁ : 0 < r₁ ∧ r₁ + v < W) (hr₂ : 0 < r₂ ∧ r₂ + v < W)
    (β h : ℝ) (o : Site t w) (ξ : Config (Site S S) n) (η : Config (Site t w) n)
    (hη : ∀ x : Site S S, x.1.val < W → x.2.val < W →
      η (rectCorner o x.1.val x.2.val) = ξ x) :
    FormCalc.traceRatio β h (squareCorner 0 r₁ r₂ : Site S S) v ξ =
      FormCalc.traceRatio β h (rectCorner o r₁ r₂) v η := by
  let Q : Finset (Site S S) := square (squareCorner 0 r₁ r₂) v
  let Q' : Finset (Site t w) := square (rectCorner o r₁ r₂) v
  let e : Q ≃ Q' := (squareEquiv _ (by omega : v ≤ S)).symm.trans
    (rectEquiv _ (by omega : v ≤ t) (by omega : v ≤ w))
  let f (x : Site S S) := rectCorner o x.1.val x.2.val
  have he (x : Q) : (e x : Site t w) = f x := by
    let E := squareEquiv (squareCorner (0 : Site S S) r₁ r₂) (by omega : v ≤ S)
    obtain ⟨p, rfl⟩ := E.surjective x
    change (((E.symm.trans (rectEquiv (rectCorner o r₁ r₂) _ _)) (E p) : Q') : Site t w) =
      f (E p)
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    change rectCorner (rectCorner o r₁ r₂) p.1.val p.2.val =
      rectCorner o (squareCorner (squareCorner (0 : Site S S) r₁ r₂) p.1.val p.2.val).1.val
        (squareCorner (squareCorner (0 : Site S S) r₁ r₂) p.1.val p.2.val).2.val
    rw [rectCorner_add, squareCorner_add]
    have h₁ : r₁ + p.1.val < S := by have := p.1.isLt; omega
    have h₂ : r₂ + p.2.val < S := by have := p.2.isLt; omega
    simp only [rectCorner, squareCorner, zero_add, ZMod.val_natCast_of_lt h₁,
      ZMod.val_natCast_of_lt h₂]
  have hi : Set.InjOn f ((Q : Set (Site S S)) ∪ Bg.exteriorNeighbours Q) :=
    (patch_map_injective hWt hWw o).mono fun _ hx => patch_coords hWS hr₁ hr₂ hx
  have hm := Bg.CondLawTransport.proof n S S t w β Q Q' f e he hi
    (patch_step hWS hr₁ hr₂ o) ξ η
    (fun x hx => have hb := patch_coords hWS hr₁ hr₂ (Or.inr hx); hη x hb.1 hb.2)
  have hmap : MeasurePreserving (fun (q : Config Q n) y => q (e.symm y))
      (condLaw β Q ξ) (condLaw β Q' η) :=
    ⟨Measurable.of_eval fun _ => measurable_pi_apply _, hm⟩
  unfold FormCalc.traceRatio traceCost
  congr 1
  exact Finset.sum_congr rfl fun p _ => rotCost_relabel e hmap _ (planeGen p.1 p.2)

/-- A trace ratio of an embedded square reads only its tile and is transported
to the same square in the reference torus. -/
theorem tileChildTest_rect {W t w n v : ℕ} (hW : 0 < W)
    (ht : W ≤ t) (hw : W ≤ w) (β h : ℝ)
    (o : Site t w) (r₁ r₂ : ℕ) (hr₁ : 0 < r₁ ∧ r₁ + v < W)
    (hr₂ : 0 < r₂ ∧ r₂ + v < W) (η : Config (Site t w) n) :
    tileChildTest hW β h v r₁ r₂ (locTileView W o false false η) =
      FormCalc.traceRatio β h (rectCorner o r₁ r₂) v η := by
  let ξ (x : Site (2 * W) (2 * W)) :=
    if hx : x.1.val < W ∧ x.2.val < W then
      locTileView W o false false η (⟨x.1.val, hx.1⟩, ⟨x.2.val, hx.2⟩)
    else locTileView W o false false η (⟨0, hW⟩, ⟨0, hW⟩)
  have : NeZero (2 * W) := ⟨by omega⟩
  have hv : locTileView W 0 false false ξ = locTileView W o false false η := by
    funext a
    simp only [locTileView, Bool.false_eq_true, ite_false, zero_add, ξ,
      ZMod.val_natCast_of_lt (show a.1.val < 2 * W by omega),
      ZMod.val_natCast_of_lt (show a.2.val < 2 * W by omega), a.1.isLt, a.2.isLt,
      and_self, dite_true]
  rw [← hv, tileChildTest_eq hW (by omega : W ≤ 2 * W) β h 0 r₁ r₂ hr₁ hr₂]
  apply child_law_relabel (by omega : W ≤ 2 * W) ht hw hr₁ hr₂
  intro x hx hy
  simp [ξ, hx, hy, locTileView, rectCorner]

end SigmaModel.ScreenSparse
