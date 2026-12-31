module

public import Phi44Eps.Defs.S5.Volume
public import Phi44Eps.Proofs.S18A.Stationary.Shape
import Phi44Eps.Proofs.S10.LocalLimit.Pointwise
import Phi44Eps.Proofs.S15.CorrelationLimit.Kernel
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Kernels on the torus that have a shape

Paper `paper/phi44eps.tex`, lines 7777–7783, on tori. `Folds n k K`: the kernel `K` on the torus is the sum of `k` over the images. If the kernels `k r` have a shape, their periodic sums have the same size and continuity, uniformly in the
torus (`sum_abs_le`, `sum_shift_le`, `abs_le`, `shift_le`), and on large tori they are close to functions of compact support (`exists_test`) and converge at points (`tendsto_grid`).
-/

public section

open Filter Finset
open scoped Topology

namespace Phi44Eps.Proofs.FrozenLimit

/-- `K` is the sum of `k` over the images of a site. -/
@[expose] def Folds (n : ℕ) (k : Site → ℝ) (K : TorusSite n → ℝ) : Prop := ∀ x, HasSum (fun w : Site => if torusProj n w = x then k w else 0) (K x)

theorem torusProj_add {n : ℕ} (u v : Site) : torusProj n (u + v) = torusProj n u + torusProj n v := by
  funext i
  simp [torusProj]

theorem torusProj_rep {n : ℕ} (x : TorusSite n) : torusProj n (torusRep x) = x := by
  funext i
  simp [torusProj, torusRep]

namespace Folds

variable {n : ℕ} [NeZero n] {k k' : Site → ℝ} {K K' : TorusSite n → ℝ}

omit [NeZero n] in
theorem sub (h : Folds n k K) (h' : Folds n k' K') : Folds n (fun w => k w - k' w) fun x => K x - K' x := fun x => by
  refine ((h x).sub (h' x)).congr_fun fun w => ?_
  split_ifs <;> simp

omit [NeZero n] in
theorem shift (h : Folds n k K) (a : Site) : Folds n (fun w => k (w + a)) fun x => K (x + torusProj n a) := fun x => by
  refine ((Equiv.addRight a).hasSum_iff.2 (h (x + torusProj n a))).congr_fun fun w => ?_
  simp only [Function.comp, Equiv.coe_addRight, torusProj_add, add_left_inj]

omit [NeZero n] in
theorem reflect (h : Folds n k K) (a : Site) : Folds n (fun w => k (a - w)) fun x => K (torusProj n a - x) := fun x => by
  refine ((Equiv.subLeft a).hasSum_iff.2 (h (torusProj n a - x))).congr_fun fun w => ?_
  simp only [Function.comp, Equiv.subLeft_apply, FiniteSet.torusProj_sub, sub_right_inj]

/-- A sum over the torus is a sum over the lattice. -/
theorem hasSum (h : Folds n k K) (σ : TorusSite n → ℝ) : HasSum (fun w => σ (torusProj n w) * k w) (∑ x, σ x * K x) := by
  refine (hasSum_sum (s := univ) fun x _ => (h x).mul_left (σ x)).congr_fun fun w => ?_
  simp

/-- A weighted `ℓ¹` norm on the torus is at most that on the lattice. -/
theorem sum_mul_abs_le (h : Folds n k K) {φ : TorusSite n → ℝ} (hφ : ∀ x, 0 ≤ φ x) {B : ℝ} (hB : ∀ s : Finset Site, ∑ w ∈ s, φ (torusProj n w) * |k w| ≤ B) : ∑ x, φ x * |K x| ≤ B := by
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : TorusSite n → ℝ, (∀ x, |σ x| ≤ 1) ∧ ∀ x, σ x * K x = |K x| := by
    refine ⟨fun x => if 0 ≤ K x then 1 else -1, fun x => ?_, fun x => ?_⟩
    · dsimp only
      split_ifs <;> simp
    · dsimp only
      split_ifs with h1
      · rw [one_mul, abs_of_nonneg h1]
      · rw [neg_one_mul, abs_of_neg (not_le.1 h1)]
  have h1 := h.hasSum fun x => φ x * σ x
  simp only [mul_assoc, hσ'] at h1
  refine hasSum_le_of_sum_le h1 fun s => (sum_le_sum fun w _ => ?_).trans (hB s)
  refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (hφ _)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hσ _)

omit [NeZero n] in
/-- Without the image in the cube. -/
theorem outside [DecidablePred (InTorusCube n)] (h : Folds n k K) : Folds n (fun w => if InTorusCube n w then 0 else k w) fun x => K x - k (torusRep x) := fun x => by
  have h1 : HasSum (fun w : Site => if w = torusRep x then k (torusRep x) else 0) (k (torusRep x)) := hasSum_ite_eq _ _
  refine ((h x).sub h1).congr_fun fun w => ?_
  by_cases hw : torusProj n w = x
  · by_cases hc : InTorusCube n w
    · have h2 : w = torusRep x := by rw [← hw]; exact hc.symm
      simp [h2, torusProj_rep, InTorusCube]
    · have h2 : w ≠ torusRep x := fun h3 => hc (by rw [h3, InTorusCube, torusProj_rep])
      simp [hw, hc, h2]
  · have h2 : w ≠ torusRep x := fun h3 => hw (by rw [h3, torusProj_rep])
    simp [hw, h2]

/-- The kernel on the torus and the image in the cube, in `ℓ¹`. -/
theorem sum_abs_sub_le (h : Folds n k K) {τ : ℝ} (hτ : ∀ s : Finset Site, (∀ w ∈ s, ¬InTorusCube n w) → ∑ w ∈ s, |k w| ≤ τ) : ∑ x, |K x - k (torusRep x)| ≤ τ := by
  classical
  have h1 := h.outside.sum_mul_abs_le (φ := fun _ => 1) (fun _ => zero_le_one) (B := τ) fun s => ?_
  · simpa using h1
  · refine le_trans (le_of_eq ?_) (hτ (s.filter fun w => ¬InTorusCube n w) fun w hw => (mem_filter.1 hw).2)
    rw [sum_filter]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : InTorusCube n w <;> simp [hw]

/-- The kernel on the torus and a majorant of the kernel on the lattice. -/
theorem abs_le_of_majorant (h : Folds n k K) {m : Site → ℝ} (hm : ∀ w, |k w| ≤ m w) {τ : ℝ} (hτ : ∀ s : Finset Site, (∀ w ∈ s, ¬InTorusCube n w) → ∑ w ∈ s, m w ≤ τ) (x : TorusSite n) :
    |K x| ≤ m (torusRep x) + τ := by
  have h1 := h.sum_abs_sub_le fun s hs => (sum_le_sum fun w _ => hm w).trans (hτ s hs)
  have h2 := (single_le_sum (f := fun x => |K x - k (torusRep x)|) (fun _ _ => abs_nonneg _) (mem_univ x)).trans h1
  have h3 := abs_sub_abs_le_abs_sub (K x) (k (torusRep x))
  linarith only [h2, h3, hm (torusRep x)]

end Folds

/-- Outside a large cube a summable function is small. -/
theorem eventually_tail {m : Site → ℝ} (hm : Summable m) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ n : ℕ+ in atTop, ∀ s : Finset Site, (∀ w ∈ s, ¬InTorusCube n w) → ∑ w ∈ s, m w ≤ τ := by
  obtain ⟨S, hS⟩ := summable_iff_vanishing_norm.1 hm τ hτ
  filter_upwards [CorrelationLimit.eventually_cube S] with n hn s hs
  refine (le_abs_self _).trans (hS s (disjoint_left.2 fun w hw hw' => hs w hw (hn w hw'))).le

theorem sum_exp_le {c B r : ℝ} (hr : 0 < r) (h : ∀ s : Finset Site, ∑ w ∈ s, (r ^ 3)⁻¹ * Real.exp (-(c * ‖scaledSite r w‖)) * (1 + ‖scaledSite r w‖) ≤ B) (s : Finset Site) :
    ∑ w ∈ s, (r ^ 3)⁻¹ * Real.exp (-(c * ‖scaledSite r w‖)) ≤ B :=
  (sum_le_sum fun w _ => le_mul_of_one_le_right (by positivity) (by linarith only [norm_nonneg (scaledSite r w)])).trans (h s)

theorem summable_exp {c B r : ℝ} (hr : 0 < r) (h : ∀ s : Finset Site, ∑ w ∈ s, (r ^ 3)⁻¹ * Real.exp (-(c * ‖scaledSite r w‖)) * (1 + ‖scaledSite r w‖) ≤ B) :
    Summable fun w => (r ^ 3)⁻¹ * Real.exp (-(c * ‖scaledSite r w‖)) :=
  summable_of_sum_le (fun _ => by positivity) (sum_exp_le hr h)

namespace IsShape

variable {c : ℝ} {k : ℝ → Site → ℝ} {q : Space → ℝ} {K : ℝ → (n : ℕ+) → TorusSite n → ℝ}

/-- The `ℓ¹` norm of the kernel on the torus, with a weight. -/
theorem torus_sum_le (h : IsShape c k q) (hK : ∀ᶠ r in atTop, ∀ n : ℕ+, Folds n (k r) (K r n)) : ∃ A : ℝ, 0 < A ∧ ∀ᶠ r in atTop, ∀ n : ℕ+, ∑ x, (1 + torusNorm x / r) * |K r n x| ≤ A := by
  obtain ⟨A, hA, h1⟩ := h.abs_le
  obtain ⟨B, hB, h2⟩ := exists_sum_exp_le (half_pos h.pos)
  refine ⟨A * B, by positivity, ?_⟩
  filter_upwards [h1, hK, eventually_ge_atTop 1] with r h1 hK hr n
  have hr0 : 0 < r := by linarith only [hr]
  refine (hK n).sum_mul_abs_le (fun x => by have := FiniteSet.torusNorm_nonneg x; positivity) fun s => ?_
  refine le_trans (sum_le_sum fun w _ => ?_) ((mul_sum s _ A).symm.trans_le (mul_le_mul_of_nonneg_left (h2 r hr s) hA.le))
  have h3 : torusNorm (torusProj n w) / r ≤ ‖scaledSite r w‖ := by
    rw [LocalLimit.norm_scaledSite hr0]
    exact div_le_div_of_nonneg_right (FiniteSet.torusNorm_torusProj_le w) hr0.le
  refine (mul_le_mul (add_le_add le_rfl h3) (h1 w) (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- The kernel on the torus is continuous under shifts, in `ℓ¹`. -/
theorem torus_sum_shift_le (h : IsShape c k q) (hK : ∀ᶠ r in atTop, ∀ n : ℕ+, Folds n (k r) (K r n)) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r in atTop, ∀ n : ℕ+, ∀ a : TorusSite n, torusNorm a ≤ δ * r → ∑ x, |K r n x - K r n (x + a)| ≤ η := by
  obtain ⟨B, hB, h2⟩ := exists_sum_exp_le (half_pos h.pos)
  obtain ⟨δ, hδ, h1⟩ := h.abs_shift_le (div_pos hη hB)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h1, hK, eventually_ge_atTop 1] with r h1 hK hr n a ha
  have hr0 : 0 < r := by linarith only [hr]
  have h3 := (hK n).sub ((hK n).shift (torusRep a))
  simp only [torusProj_rep] at h3
  have h4 := h3.sum_mul_abs_le (φ := fun _ => 1) (fun _ => zero_le_one) (B := η) fun s => ?_
  · simpa using h4
  · have h5 : ‖scaledSite r (torusRep a)‖ ≤ δ := by
      rw [LocalLimit.norm_scaledSite hr0]
      exact (div_le_iff₀ hr0).2 ha
    calc ∑ w ∈ s, 1 * |k r w - k r (w + torusRep a)| ≤ ∑ w ∈ s, η / B * ((r ^ 3)⁻¹ * Real.exp (-(c / 2 * ‖scaledSite r w‖))) :=
          sum_le_sum fun w _ => by
            rw [one_mul, ← mul_assoc]
            exact h1 w _ h5
      _ ≤ η / B * B := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_exp_le hr0 (h2 r hr) s) (by positivity)
      _ = η := by field_simp

/-- The size of the kernel on a large torus. -/
theorem torus_abs_le (h : IsShape c k q) (hK : ∀ᶠ r in atTop, ∀ n : ℕ+, Folds n (k r) (K r n)) : ∃ A : ℝ, 0 < A ∧ ∀ᶠ r in atTop, ∀ᶠ n : ℕ+ in atTop, ∀ x, |K r n x| ≤ A * (r ^ 3)⁻¹ := by
  obtain ⟨A, hA, h1⟩ := h.abs_le
  obtain ⟨B, hB, h2⟩ := exists_sum_exp_le (half_pos h.pos)
  refine ⟨2 * A, by positivity, ?_⟩
  filter_upwards [h1, hK, eventually_ge_atTop 1] with r h1 hK hr
  have hr0 : 0 < r := by linarith only [hr]
  have h3 := (summable_exp hr0 (h2 r hr)).mul_left A
  filter_upwards [eventually_tail h3 (show 0 < A * (r ^ 3)⁻¹ by positivity)] with n hn x
  refine ((hK n).abs_le_of_majorant (fun w => (h1 w).trans_eq (mul_assoc _ _ _)) hn x).trans ?_
  have h4 : Real.exp (-(c / 2 * ‖scaledSite r (torusRep x)‖)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (half_pos h.pos).le (norm_nonneg _)))
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ A * (r ^ 3)⁻¹ by positivity)
  linarith only [h5]

/-- The kernel on a large torus is continuous under shifts. -/
theorem torus_shift_le (h : IsShape c k q) (hK : ∀ᶠ r in atTop, ∀ n : ℕ+, Folds n (k r) (K r n)) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r in atTop, ∀ᶠ n : ℕ+ in atTop, ∀ x a : TorusSite n, torusNorm a ≤ δ * r → |K r n x - K r n (x + a)| ≤ η * (r ^ 3)⁻¹ := by
  obtain ⟨B, hB, h2⟩ := exists_sum_exp_le (half_pos h.pos)
  obtain ⟨δ, hδ, h1⟩ := h.abs_shift_le (half_pos hη)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h1, hK, eventually_ge_atTop 1] with r h1 hK hr
  have hr0 : 0 < r := by linarith only [hr]
  have h3 := (summable_exp hr0 (h2 r hr)).mul_left (η / 2)
  filter_upwards [eventually_tail h3 (show 0 < η / 2 * (r ^ 3)⁻¹ by positivity)] with n hn x a ha
  have h4 := (hK n).sub ((hK n).shift (torusRep a))
  simp only [torusProj_rep] at h4
  have h5 : ‖scaledSite r (torusRep a)‖ ≤ δ := by
    rw [LocalLimit.norm_scaledSite hr0]
    exact (div_le_iff₀ hr0).2 ha
  refine (h4.abs_le_of_majorant (fun w => (h1 w _ h5).trans_eq (mul_assoc _ _ _)) hn x).trans ?_
  have h6 : Real.exp (-(c / 2 * ‖scaledSite r (torusRep x)‖)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (half_pos h.pos).le (norm_nonneg _)))
  have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ η / 2 * (r ^ 3)⁻¹ by positivity)
  linarith only [h7]

/-- **On a large torus the kernel is close to a function of compact support.** -/
theorem torus_exists_test (h : IsShape c k q) (hK : ∀ᶠ r in atTop, ∀ n : ℕ+, Folds n (k r) (K r n)) (z : Space) {η : ℝ} (hη : 0 < η) :
    ∃ p : Space → ℝ, IsCc p ∧ ∀ᶠ r in atTop, ∀ᶠ n : ℕ+ in atTop, ∑ x, |K r n (torusProj n (grid r z) - x) - (r ^ 3)⁻¹ * p (scaledSite r (torusRep x))| ≤ η := by
  obtain ⟨A, hA, h1⟩ := h.abs_le
  obtain ⟨B, hB, h2⟩ := exists_sum_exp_le (half_pos h.pos)
  obtain ⟨p, hp, h3⟩ := h.exists_test z (show 0 < η / 2 / B by positivity)
  refine ⟨p, hp, ?_⟩
  filter_upwards [h1, h3, hK, eventually_ge_atTop 1] with r h1 h3 hK hr
  have hr0 : 0 < r := by linarith only [hr]
  have hs : Summable fun w => |k r (grid r z - w)| := by
    have h4 : Summable fun w => |k r w| := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun w => (h1 w).trans_eq (mul_assoc _ _ _)) ((summable_exp hr0 (h2 r hr)).mul_left A)
    exact (Equiv.subLeft (grid r z)).summable_iff.2 h4
  filter_upwards [eventually_tail hs (half_pos hη)] with n hn
  have h4 := ((hK n).reflect (grid r z)).sum_abs_sub_le hn
  have h5 : ∑ x : TorusSite n, |k r (grid r z - torusRep x) - (r ^ 3)⁻¹ * p (scaledSite r (torusRep x))| ≤ η / 2 := by
    calc _ ≤ ∑ x : TorusSite n, η / 2 / B * ((r ^ 3)⁻¹ * Real.exp (-(c / 2 * ‖scaledSite r (torusRep x)‖))) := sum_le_sum fun x _ => (h3 _).trans_eq (mul_assoc _ _ _)
      _ = η / 2 / B * ∑ w ∈ univ.map ⟨torusRep (N := (n : ℕ)), FiniteSet.torusRep_injective⟩, (r ^ 3)⁻¹ * Real.exp (-(c / 2 * ‖scaledSite r w‖)) := by
          rw [← mul_sum, sum_map]
          rfl
      _ ≤ η / 2 / B * B := mul_le_mul_of_nonneg_left (sum_exp_le hr0 (h2 r hr) _) (by positivity)
      _ = η / 2 := by field_simp
  calc _ ≤ ∑ x : TorusSite n, (|K r n (torusProj n (grid r z) - x) - k r (grid r z - torusRep x)| + |k r (grid r z - torusRep x) - (r ^ 3)⁻¹ * p (scaledSite r (torusRep x))|) :=
        sum_le_sum fun x _ => abs_sub_le _ _ _
    _ ≤ η / 2 + η / 2 := by
        rw [sum_add_distrib]
        exact add_le_add h4 h5
    _ = η := add_halves η

/-- **The kernel on the torus converges at points.** -/
theorem torus_grid (h : IsShape c k q) (hK : ∀ᶠ r in atTop, ∀ n : ℕ+, Folds n (k r) (K r n)) (z z' : Space) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in atTop, ∀ᶠ n : ℕ+ in atTop, |r ^ 3 * K r n (torusProj n (grid r z) - torusProj n (grid r z')) - q (z - z')| ≤ η := by
  obtain ⟨A, hA, h1⟩ := h.abs_le
  obtain ⟨B, hB, h2⟩ := exists_sum_exp_le (half_pos h.pos)
  filter_upwards [h1, hK, eventually_ge_atTop 1, Metric.tendsto_nhds.1 (h.tendsto_grid z z') (η / 2) (half_pos hη)] with r h1 hK hr h3
  have hr0 : 0 < r := by linarith only [hr]
  have h4 : Summable fun w => |k r w| := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun w => (h1 w).trans_eq (mul_assoc _ _ _)) ((summable_exp hr0 (h2 r hr)).mul_left A)
  filter_upwards [eventually_tail h4 (show 0 < η / 2 * (r ^ 3)⁻¹ by positivity), CorrelationLimit.eventually_cube {grid r z - grid r z'}] with n hn hc
  have h5 := (hK n).sum_abs_sub_le hn
  have h6 := (single_le_sum (f := fun x => |K r n x - k r (torusRep x)|) (fun _ _ => abs_nonneg _) (mem_univ (torusProj n (grid r z - grid r z')))).trans h5
  rw [show torusRep (torusProj n (grid r z - grid r z')) = grid r z - grid r z' from hc _ (mem_singleton_self _), FiniteSet.torusProj_sub] at h6
  rw [Real.dist_eq] at h3
  have h7 : |r ^ 3 * K r n (torusProj n (grid r z) - torusProj n (grid r z')) - r ^ 3 * k r (grid r z - grid r z')| ≤ η / 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < r ^ 3)]
    refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq ?_
    field_simp
  exact (abs_sub_le _ (r ^ 3 * k r (grid r z - grid r z')) _).trans (by linarith only [h7, h3])

end IsShape

end Phi44Eps.Proofs.FrozenLimit
