module

public import YMFlow.M2.Proofs.TaylorRules.CSlice
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# x.taylorrules (c), part 2: the series `Σ_j F_j G_j` on a slice

* `slice_tsum`: on a slice, `Σ_j F_j G_j` is `C^n` at `0`, with derivatives the sums of the derivatives
  (`contDiffOn_tsum'` on a small ball, with the bounds of `CoeffBound` at the fields of the ball and Leibniz).
* `dirDeriv_tsum`: the same for the directional derivatives at `0`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.TaylorRules

open YMFlow YMFlow.M2 Metric

variable {N : ℕ}

theorem exp_neg_le_one {c : ℝ} (hc : 0 ≤ c) (d : ℕ) : Real.exp (-(c * (d : ℝ))) ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc (Nat.cast_nonneg _)))

/-- Leibniz with the bounds of a small ball. -/
theorem norm_iteratedFDeriv_slice_mul_le {F G : Field ℤ (Lie N) → ℝ} {K : ℕ} (fs : Fin K → Link ℤ)
    (Ys : Fin K → Lie N) {s : Set (Fin K → ℝ)} (hs : IsOpen s) {n : ℕ}
    (hF : ContDiffOn ℝ n (sliceX F 0 fun i => atLink (fs i) (Ys i)) s)
    (hG : ContDiffOn ℝ n (sliceX G 0 fun i => atLink (fs i) (Ys i)) s) {i : ℕ} (hi : i ≤ n)
    {t : Fin K → ℝ} (ht : t ∈ s) {M : ℝ}
    (ha : ∀ k ≤ i, ‖iteratedFDeriv ℝ k (sliceX F 0 fun i => atLink (fs i) (Ys i)) t‖ *
      ‖iteratedFDeriv ℝ (i - k) (sliceX G 0 fun i => atLink (fs i) (Ys i)) t‖ ≤ M) :
    ‖iteratedFDeriv ℝ i (sliceX (fun B => F B * G B) 0 fun i => atLink (fs i) (Ys i)) t‖ ≤
      2 ^ i * M := by
  set X : Fin K → Field ℤ (Lie N) := fun i => atLink (fs i) (Ys i)
  have e : sliceX (fun B => F B * G B) 0 X = fun y => sliceX F 0 X y * sliceX G 0 X y := rfl
  rw [← iteratedFDerivWithin_of_isOpen i hs ht, e]
  refine (norm_iteratedFDerivWithin_mul_le hF hG hs.uniqueDiffOn ht
    (by exact_mod_cast hi)).trans ?_
  calc ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * ‖iteratedFDerivWithin ℝ k (sliceX F 0 X) s t‖ *
        ‖iteratedFDerivWithin ℝ (i - k) (sliceX G 0 X) s t‖
      ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * M := Finset.sum_le_sum fun k hk => by
        rw [mul_assoc, iteratedFDerivWithin_of_isOpen _ hs ht,
          iteratedFDerivWithin_of_isOpen _ hs ht]
        exact mul_le_mul_of_nonneg_left (ha k (by simpa [Nat.lt_succ_iff] using hk))
          (Nat.cast_nonneg _)
    _ = 2 ^ i * M := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose i

/-- The bound of the derivatives of the products on a small ball. -/
theorem slice_mul_bound {κ : Type} {F G : κ → Field ℤ (Lie N) → ℝ} {pos : κ → Pt ℤ} {x₀ x₁ : Pt ℤ}
    {n : ℕ} {c C δ : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hU : UnifH F G pos x₀ x₁ n c C δ)
    {K : ℕ} (fs : Fin K → Link ℤ) (Ys : Fin K → Lie N) (j : κ) :
    ContDiffOn ℝ n (sliceX (fun B => F j B * G j B) 0 fun i => atLink (fs i) (Ys i))
        (ball 0 (δ / (∑ i, ‖Ys i‖ + 1))) ∧
      ∀ i ≤ n, ∀ t ∈ ball (0 : Fin K → ℝ) (δ / (∑ i, ‖Ys i‖ + 1)),
        ‖iteratedFDeriv ℝ i (sliceX (fun B => F j B * G j B) 0 fun i => atLink (fs i) (Ys i)) t‖ ≤
          2 ^ i * (((K : ℝ) * ∑ l, ‖Ys l‖) ^ i * C ^ 2 * Real.exp (-(c * (pdist x₀ (pos j) : ℝ)))) := by
  set X : Fin K → Field ℤ (Lie N) := fun i => atLink (fs i) (Ys i)
  set W := ∑ l, ‖Ys l‖
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hCB : ∀ k ≤ n, ∀ t ∈ ball (0 : Fin K → ℝ) (δ / (W + 1)),
      CoeffBound (F j) (0 + ∑ i, t i • X i) ![x₀, pos j] k c C ∧
        CoeffBound (G j) (0 + ∑ i, t i • X i) ![pos j, x₁] k c C :=
    fun k hk t ht => hU k hk _ (small_of_ball fs Ys hδ t ht) j
  have hF : ContDiffOn ℝ n (sliceX (F j) 0 X) (ball 0 (δ / (W + 1))) := fun t ht =>
    (contDiffAt_sliceX_of_smooth fs Ys t (hCB n le_rfl t ht).1.1).contDiffWithinAt
  have hG : ContDiffOn ℝ n (sliceX (G j) 0 X) (ball 0 (δ / (W + 1))) := fun t ht =>
    (contDiffAt_sliceX_of_smooth fs Ys t (hCB n le_rfl t ht).2.1).contDiffWithinAt
  refine ⟨fun t ht => (hF t ht).mul (hG t ht), fun i hi t ht => ?_⟩
  refine norm_iteratedFDeriv_slice_mul_le fs Ys isOpen_ball hF hG hi ht fun k hk => ?_
  have h1 := norm_iteratedFDeriv_sliceX_le fs Ys t hc hC (hCB k (hk.trans hi) t ht).1
  have h2 := norm_iteratedFDeriv_sliceX_le fs Ys t hc hC (hCB (i - k) (by omega) t ht).2
  have he := exp_neg_le_one hc (pdist (pos j) x₁)
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have he0 : 0 ≤ Real.exp (-(c * (pdist x₀ (pos j) : ℝ))) := (Real.exp_pos _).le
  calc ‖iteratedFDeriv ℝ k (sliceX (F j) 0 X) t‖ * ‖iteratedFDeriv ℝ (i - k) (sliceX (G j) 0 X) t‖
      ≤ ((K : ℝ) ^ k * (C * Real.exp (-(c * (pdist x₀ (pos j) : ℝ))) * W ^ k)) *
          ((K : ℝ) ^ (i - k) * (C * 1 * W ^ (i - k))) := by
        refine mul_le_mul h1 (h2.trans ?_) (norm_nonneg _) (by positivity)
        gcongr
    _ = ((K : ℝ) ^ k * (K : ℝ) ^ (i - k)) * (W ^ k * W ^ (i - k)) * C ^ 2 *
          Real.exp (-(c * (pdist x₀ (pos j) : ℝ))) := by ring
    _ = ((K : ℝ) * W) ^ i * C ^ 2 * Real.exp (-(c * (pdist x₀ (pos j) : ℝ))) := by
        rw [← pow_add, ← pow_add, Nat.add_sub_cancel' hk, mul_pow]

/-- **The series on a slice.** -/
theorem slice_tsum {κ : Type} {F G : κ → Field ℤ (Lie N) → ℝ} {pos : κ → Pt ℤ} {x₀ x₁ : Pt ℤ}
    {M : ℕ} (hM : ∀ x, {j | pos j = x}.Finite ∧ {j | pos j = x}.ncard ≤ M)
    {n : ℕ} {c C δ : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hU : UnifH F G pos x₀ x₁ n c C δ)
    {K : ℕ} (fs : Fin K → Link ℤ) (Ys : Fin K → Lie N) :
    ContDiffAt ℝ n (sliceX (fun B => ∑' j, F j B * G j B) 0 fun i => atLink (fs i) (Ys i)) 0 ∧
      ∀ i ≤ n,
        Summable (fun j => iteratedFDeriv ℝ i
          (sliceX (fun B => F j B * G j B) 0 fun i => atLink (fs i) (Ys i)) 0) ∧
        iteratedFDeriv ℝ i (sliceX (fun B => ∑' j, F j B * G j B) 0 fun i => atLink (fs i) (Ys i)) 0 =
          ∑' j, iteratedFDeriv ℝ i
            (sliceX (fun B => F j B * G j B) 0 fun i => atLink (fs i) (Ys i)) 0 := by
  set X : Fin K → Field ℤ (Lie N) := fun i => atLink (fs i) (Ys i)
  set W := ∑ l, ‖Ys l‖
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hr : 0 < δ / (W + 1) := by positivity
  have h0 : (0 : Fin K → ℝ) ∈ ball (0 : Fin K → ℝ) (δ / (W + 1)) := mem_ball_self hr
  set u : ℕ → κ → ℝ := fun i j =>
    2 ^ i * (((K : ℝ) * W) ^ i * C ^ 2 * Real.exp (-(c * (pdist x₀ (pos j) : ℝ))))
  have hu : ∀ i ≤ n, Summable (u i) := fun i _ => by
    have := (summable_comp_fiber pos hM _ (fun x => (Real.exp_pos _).le)
      (summable_exp_pdist hc x₀)).mul_left (2 ^ i * (((K : ℝ) * W) ^ i * C ^ 2))
    refine this.congr fun j => ?_
    simp only [u]
    ring
  have hb := fun j => slice_mul_bound (F := F) (G := G) hc.le hC hδ.le hU fs Ys j
  obtain ⟨hcd, hd⟩ := contDiffOn_tsum' isOpen_ball (convex_ball _ _).isPreconnected ⟨0, h0⟩
    (fun j => (hb j).1) u hu fun i hi j t ht => (hb j).2 i hi t ht
  refine ⟨hcd.contDiffAt (isOpen_ball.mem_nhds h0), fun i hi => ⟨?_, hd i hi 0 h0⟩⟩
  exact Summable.of_norm_bounded (hu i hi) fun j => (hb j).2 i hi 0 h0

/-- **The derivatives of the series at `0`.** -/
theorem dirDeriv_tsum {κ : Type} {F G : κ → Field ℤ (Lie N) → ℝ} {pos : κ → Pt ℤ} {x₀ x₁ : Pt ℤ}
    {M : ℕ} (hM : ∀ x, {j | pos j = x}.Finite ∧ {j | pos j = x}.ncard ≤ M)
    {n : ℕ} {c C δ : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ) (hU : UnifH F G pos x₀ x₁ n c C δ)
    (fs : Fin n → Link ℤ) (Ys : Fin n → Lie N) :
    Summable (fun j => dirDeriv (fun B => F j B * G j B) 0 fs Ys) ∧
      dirDeriv (fun B => ∑' j, F j B * G j B) 0 fs Ys =
        ∑' j, dirDeriv (fun B => F j B * G j B) 0 fs Ys := by
  obtain ⟨hs, he⟩ := (slice_tsum hM hc hC hδ hU fs Ys).2 n le_rfl
  set L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Fin n → ℝ) ℝ (ev n)
  refine ⟨hs.map L L.continuous, ?_⟩
  rw [dirDeriv_eq_sliceX, he]
  exact L.map_tsum hs

end YMFlow.M2.Proofs.TaylorRules
