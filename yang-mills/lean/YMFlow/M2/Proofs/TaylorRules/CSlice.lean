module

public import YMFlow.M2.Proofs.TaylorRules.AE
public import YMFlow.M2.Proofs.TaylorRules.Series

/-!
# x.taylorrules (c), part 1: sums over the family, uniform constants, smoothness of the series on slices

* `summable_comp_fiber`: `Σ_j h(pos j)` converges when `h` is summable on `ℤ⁴` and the fibres of `pos` have at most
  `M` elements.
* `unif_hyp`: the hypothesis of (c) with one `c, C, δ` for all orders `≤ n`.
* `slice_tsum`: on a slice, `Σ_j F_j G_j` is `C^n` at `0`, with derivatives the sums of the derivatives
  (`contDiffOn_tsum'` on a small ball, with the bounds of `CoeffBound` at the fields of the ball).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.TaylorRules

open YMFlow YMFlow.M2 Metric

variable {N : ℕ}

theorem summable_comp_fiber {κ : Type} (pos : κ → Pt ℤ) {M : ℕ}
    (hM : ∀ x, {j | pos j = x}.Finite ∧ {j | pos j = x}.ncard ≤ M) (h : Pt ℤ → ℝ)
    (h0 : ∀ x, 0 ≤ h x) (hs : Summable h) : Summable fun j => h (pos j) := by
  classical
  refine summable_of_sum_le (fun j => h0 _) (c := M * ∑' x, h x) fun S => ?_
  rw [Finset.sum_comp]
  calc ∑ x ∈ S.image pos, (Finset.card {j ∈ S | pos j = x}) • h x
      ≤ ∑ x ∈ S.image pos, (M : ℝ) * h x := Finset.sum_le_sum fun x _ => by
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (h0 x)
        have h1 : ({j ∈ S | pos j = x} : Finset κ).card ≤ {j | pos j = x}.ncard := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard (fun j hj => by
            simp only [Finset.coe_filter, Set.mem_setOf_eq] at hj; exact hj.2) (hM x).1
        exact_mod_cast h1.trans (hM x).2
    _ = (M : ℝ) * ∑ x ∈ S.image pos, h x := by rw [Finset.mul_sum]
    _ ≤ (M : ℝ) * ∑' x, h x :=
        mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun x _ => h0 x) (Nat.cast_nonneg _)

theorem pdist_sub_zero (x y : Pt ℤ) : pdist (x - y) 0 = pdist x y := by
  unfold pdist; simp

theorem summable_exp_pdist {c : ℝ} (hc : 0 < c) (x₀ : Pt ℤ) :
    Summable fun x : Pt ℤ => Real.exp (-(c * (pdist x₀ x : ℝ))) := by
  have h := (Equiv.subRight x₀).summable_iff.2 (summable_decay c hc)
  refine h.congr fun x => ?_
  simp [pdist_sub_zero, pdist_comm x x₀, neg_mul]

/-- `CoeffBound` with a smaller rate and a larger constant. -/
theorem CoeffBound.mono {G : Field ℤ (Lie N) → ℝ} {B : Field ℤ (Lie N)} {m : ℕ} {xs : Fin m → Pt ℤ}
    {k : ℕ} {c C c' C' : ℝ} (h : CoeffBound G B xs k c C) (hcc : c' ≤ c)
    (hC : C ≤ C') (hC' : 0 ≤ C') : CoeffBound G B xs k c' C' := by
  refine ⟨h.1, fun fs Ys => (h.2 fs Ys).trans ?_⟩
  set D : ℝ := (ptDiam (Fin.append xs fun i => (fs i).1) : ℝ)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hP : 0 ≤ ∏ i, ‖Ys i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have he : Real.exp (-(c * D)) ≤ Real.exp (-(c' * D)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hcc hD))
  have h0 : 0 ≤ Real.exp (-(c * D)) := (Real.exp_pos _).le
  rcases le_or_gt 0 C with hC0 | hC0
  · gcongr
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC0.le h0) hP).trans
      (by positivity)

/-- The hypothesis of (c), uniform in the orders `≤ n`. -/
@[expose] def UnifH {κ : Type} (F G : κ → Field ℤ (Lie N) → ℝ) (pos : κ → Pt ℤ) (x₀ x₁ : Pt ℤ)
    (n : ℕ) (c C δ : ℝ) : Prop :=
  ∀ k ≤ n, ∀ B₀ : Field ℤ (Lie N), (∀ e, ‖B₀ e‖ ≤ δ) → ∀ j,
    CoeffBound (F j) B₀ ![x₀, pos j] k c C ∧ CoeffBound (G j) B₀ ![pos j, x₁] k c C

theorem unif_hyp {κ : Type} {F G : κ → Field ℤ (Lie N) → ℝ} {pos : κ → Pt ℤ} {x₀ x₁ : Pt ℤ}
    (hyp : ∀ n, ∃ c C δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ B₀ : Field ℤ (Lie N), (∀ e, ‖B₀ e‖ ≤ δ) →
        ∀ j, CoeffBound (F j) B₀ ![x₀, pos j] n c C ∧ CoeffBound (G j) B₀ ![pos j, x₁] n c C) :
    ∀ n, ∃ c C δ : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 < δ ∧ UnifH F G pos x₀ x₁ n c C δ := by
  intro n
  induction n with
  | zero =>
    obtain ⟨c, C, δ, hc, hδ, h⟩ := hyp 0
    refine ⟨c, |C|, δ, hc, abs_nonneg _, hδ, fun k hk B₀ hB j => ?_⟩
    obtain rfl : k = 0 := by omega
    exact ⟨CoeffBound.mono (h B₀ hB j).1 le_rfl (le_abs_self _) (abs_nonneg _),
      CoeffBound.mono (h B₀ hB j).2 le_rfl (le_abs_self _) (abs_nonneg _)⟩
  | succ n ih =>
    obtain ⟨c, C, δ, hc, hC, hδ, h⟩ := ih
    obtain ⟨c', C', δ', hc', hδ', h'⟩ := hyp (n + 1)
    refine ⟨min c c', max C |C'|, min δ δ', lt_min hc hc', le_max_of_le_left hC,
      lt_min hδ hδ', fun k hk B₀ hB j => ?_⟩
    have hM : 0 ≤ max C |C'| := le_max_of_le_left hC
    rcases Nat.lt_or_ge k (n + 1) with hk' | hk'
    · have hB' : ∀ e, ‖B₀ e‖ ≤ δ := fun e => (hB e).trans (min_le_left _ _)
      obtain ⟨h1, h2⟩ := h k (by omega) B₀ hB' j
      exact ⟨CoeffBound.mono h1 (min_le_left _ _) (le_max_left _ _) hM,
        CoeffBound.mono h2 (min_le_left _ _) (le_max_left _ _) hM⟩
    · obtain rfl : k = n + 1 := by omega
      have hB' : ∀ e, ‖B₀ e‖ ≤ δ' := fun e => (hB e).trans (min_le_right _ _)
      obtain ⟨h1, h2⟩ := h' B₀ hB' j
      exact ⟨CoeffBound.mono h1 (min_le_right _ _) ((le_abs_self _).trans (le_max_right _ _)) hM,
        CoeffBound.mono h2 (min_le_right _ _) ((le_abs_self _).trans (le_max_right _ _)) hM⟩

theorem norm_atLink_apply_le (f : Link ℤ) (Y : Lie N) (e : Link ℤ) : ‖atLink f Y e‖ ≤ ‖Y‖ := by
  by_cases h : e = f
  · subst h; simp [atLink]
  · simp [atLink, h]

/-- The fields of a small ball of a slice are small. -/
theorem small_of_ball {K : ℕ} (fs : Fin K → Link ℤ) (Ys : Fin K → Lie N) {δ : ℝ} (hδ : 0 ≤ δ)
    (t : Fin K → ℝ) (ht : t ∈ ball (0 : Fin K → ℝ) (δ / (∑ i, ‖Ys i‖ + 1))) (e : Link ℤ) :
    ‖((0 : Field ℤ (Lie N)) + ∑ i, t i • atLink (fs i) (Ys i)) e‖ ≤ δ := by
  set W := ∑ i, ‖Ys i‖
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have ht' : ‖t‖ < δ / (W + 1) := by simpa using ht
  rw [zero_add, Finset.sum_apply]
  calc ‖∑ i, (t i • atLink (fs i) (Ys i)) e‖ ≤ ∑ i, ‖(t i • atLink (fs i) (Ys i)) e‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i, ‖t‖ * ‖Ys i‖ := Finset.sum_le_sum fun i _ => by
        rw [Pi.smul_apply, norm_smul]
        exact mul_le_mul (norm_le_pi_norm t i) (norm_atLink_apply_le _ _ _) (norm_nonneg _)
          (norm_nonneg _)
    _ = ‖t‖ * W := by rw [Finset.mul_sum]
    _ ≤ δ / (W + 1) * W := mul_le_mul_of_nonneg_right ht'.le hW
    _ ≤ δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

/-- Smoothness at a point of a slice from smoothness of the slices at the shifted field. -/
theorem contDiffAt_sliceX_of_smooth {F : Field ℤ (Lie N) → ℝ} {n K : ℕ} (fs : Fin K → Link ℤ)
    (Ys : Fin K → Lie N) (t : Fin K → ℝ)
    (h : SmoothSlicesAt n F (0 + ∑ i, t i • atLink (fs i) (Ys i))) :
    ContDiffAt ℝ n (sliceX F 0 fun i => atLink (fs i) (Ys i)) t := by
  have h1 := h K fs Ys
  have e : sliceX F 0 (fun i => atLink (fs i) (Ys i)) = fun y =>
      F ((0 + ∑ i, t i • atLink (fs i) (Ys i)) + ∑ i, (y - t) i • atLink (fs i) (Ys i)) := by
    funext y
    simp only [sliceX, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    congr 1
    abel
  rw [e]
  have h2 : ContDiffAt ℝ n (fun y : Fin K → ℝ => y - t) t := contDiffAt_id.sub contDiffAt_const
  have h3 : ContDiffAt ℝ n (fun u : Fin K → ℝ =>
      F ((0 + ∑ i, t i • atLink (fs i) (Ys i)) + ∑ i, u i • atLink (fs i) (Ys i))) (t - t) := by
    rw [sub_self]; exact h1
  exact h3.comp (g := fun u : Fin K → ℝ =>
      F ((0 + ∑ i, t i • atLink (fs i) (Ys i)) + ∑ i, u i • atLink (fs i) (Ys i)))
    (f := fun y : Fin K → ℝ => y - t) t h2

/-- The bound of the derivatives of a slice at a point of a small ball. -/
theorem norm_iteratedFDeriv_sliceX_le {F : Field ℤ (Lie N) → ℝ} {i K : ℕ} (fs : Fin K → Link ℤ)
    (Ys : Fin K → Lie N) (t : Fin K → ℝ) {a b : Pt ℤ} {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hCB : CoeffBound F (0 + ∑ i, t i • atLink (fs i) (Ys i)) ![a, b] i c C) :
    ‖iteratedFDeriv ℝ i (sliceX F 0 fun i => atLink (fs i) (Ys i)) t‖ ≤
      (K : ℝ) ^ i * (C * Real.exp (-(c * (pdist a b : ℝ))) * (∑ l, ‖Ys l‖) ^ i) := by
  set X : Fin K → Field ℤ (Lie N) := fun i => atLink (fs i) (Ys i)
  set W := ∑ l, ‖Ys l‖
  have hsm : ContDiffAt ℝ i (sliceX F 0 X) t := contDiffAt_sliceX_of_smooth fs Ys t hCB.1
  refine (norm_le_sum_single _).trans ?_
  have hterm : ∀ ι : Fin i → Fin K,
      |iteratedFDeriv ℝ i (sliceX F 0 X) t fun l => Pi.single (ι l) 1| ≤
        C * Real.exp (-(c * (pdist a b : ℝ))) * W ^ i := by
    intro ι
    have e := iteratedFDeriv_sliceX_sub_ev F 0 X ι t hsm
    rw [← e]
    have hb := hCB.2 (fs ∘ ι) (Ys ∘ ι)
    refine hb.trans ?_
    have hd : (pdist a b : ℝ) ≤ ptDiam (Fin.append ![a, b] fun l => ((fs ∘ ι) l).1) := by
      have := le_ptDiam (Fin.append ![a, b] fun l => ((fs ∘ ι) l).1) (Fin.castAdd i 0)
        (Fin.castAdd i 1)
      simp only [Fin.append_left] at this
      exact_mod_cast this
    have hP : ∏ l, ‖(Ys ∘ ι) l‖ ≤ W ^ i := by
      calc ∏ l, ‖(Ys ∘ ι) l‖ ≤ ∏ _l : Fin i, W :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun l _ =>
              Finset.single_le_sum (f := fun l => ‖Ys l‖) (fun _ _ => norm_nonneg _)
                (Finset.mem_univ _)
        _ = W ^ i := by simp
    have he : Real.exp (-(c * ptDiam (Fin.append ![a, b] fun l => ((fs ∘ ι) l).1))) ≤
        Real.exp (-(c * (pdist a b : ℝ))) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hd hc))
    have hP0 : 0 ≤ ∏ l, ‖(Ys ∘ ι) l‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    gcongr
  calc ∑ ι : Fin i → Fin K, |iteratedFDeriv ℝ i (sliceX F 0 X) t fun l => Pi.single (ι l) 1|
      ≤ ∑ _ι : Fin i → Fin K, C * Real.exp (-(c * (pdist a b : ℝ))) * W ^ i :=
        Finset.sum_le_sum fun ι _ => hterm ι
    _ = _ := by simp

end YMFlow.M2.Proofs.TaylorRules
