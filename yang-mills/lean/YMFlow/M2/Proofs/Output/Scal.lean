module

public import YMFlow.M2.Proofs.Output.Asym
public import YMFlow.Paper.Defs.Perturbative
public import Mathlib.Analysis.Calculus.Taylor

/-!
# Taylor coefficients: remainders, linearity and the scaling argument

* `taylor_bound`: the Taylor remainder of a function of class `C^{Q+1}` at `0` is `O(t^{Q+1})` on `[0,t₀]`.
* `taylorCoeff_sum`, `taylorCoeff_const_mul`, `taylorCoeff_sub`: linearity.
* `taylorCoeff_eq_zero_of_le`: a function which is `O(t^d)` has no Taylor coefficients below `d`.
* `scal_coeff`: if `Σ_h s^{2h} E_h(λ s) = O(s^{Q+1})` for every `0 < λ ≤ 1`, then the coefficient of `t^k` in
  `E_h` vanishes for `2h + k ≤ Q` (expand in `s`, then in `λ`).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Output

open Finset Filter Topology Set

/-- Uniqueness in `s` with a tail of higher powers. -/
theorem coeff_eq_zero_of_bound' (J M : ℕ) (hJM : J ≤ M) (a : ℕ → ℝ) (C s₀ : ℝ) (hs₀ : 0 < s₀)
    (h : ∀ s, 0 < s → s ≤ s₀ → |∑ j ∈ range (M + 1), s ^ j * a j| ≤ C * s ^ (J + 1)) :
    ∀ j ≤ J, a j = 0 := by
  set T := ∑ j ∈ Ico (J + 1) (M + 1), |a j|
  refine coeff_eq_zero_of_bound J a (C + T) (min s₀ 1) (lt_min hs₀ one_pos) fun s hs hss => ?_
  have hs1 : s ≤ 1 := hss.trans (min_le_right _ _)
  have e := Finset.sum_range_add_sum_Ico (fun j => s ^ j * a j) (Nat.succ_le_succ hJM)
  have htail : |∑ j ∈ Ico (J + 1) (M + 1), s ^ j * a j| ≤ T * s ^ (J + 1) := by
    rw [Finset.sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    rw [Finset.mem_Ico] at hj
    rw [abs_mul, abs_of_nonneg (pow_nonneg hs.le _), mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le hs1 hj.1) (abs_nonneg _)
  have h1 := h s hs (hss.trans (min_le_left _ _))
  rw [← e] at h1
  calc |∑ j ∈ range (J + 1), s ^ j * a j|
      = |(∑ j ∈ range (J + 1), s ^ j * a j + ∑ j ∈ Ico (J + 1) (M + 1), s ^ j * a j) -
          ∑ j ∈ Ico (J + 1) (M + 1), s ^ j * a j| := by ring_nf
    _ ≤ |∑ j ∈ range (J + 1), s ^ j * a j + ∑ j ∈ Ico (J + 1) (M + 1), s ^ j * a j| +
          |∑ j ∈ Ico (J + 1) (M + 1), s ^ j * a j| := abs_sub _ _
    _ ≤ C * s ^ (J + 1) + T * s ^ (J + 1) := add_le_add h1 htail
    _ = (C + T) * s ^ (J + 1) := by ring

/-- **The Taylor remainder.** -/
theorem taylor_bound {f : ℝ → ℝ} {Q : ℕ} (hf : ContDiffAt ℝ (Q + 1) f 0) :
    ∃ t₀ M : ℝ, 0 < t₀ ∧ ∀ t, 0 ≤ t → t ≤ t₀ →
      |f t - ∑ k ∈ range (Q + 1), t ^ k * taylorCoeff k f| ≤ M * t ^ (Q + 1) := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn le_rfl (by intro h; exact absurd h (by exact_mod_cast
    (WithTop.natCast_ne_top (Q + 1))))
  obtain ⟨ε', hε', hball⟩ := Metric.mem_nhds_iff.1 hu
  set t₀ := ε' / 2
  have ht₀ : 0 < t₀ := by positivity
  have hsub : Icc 0 t₀ ⊆ u := fun t ht => hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    have h2 : t ≤ ε' / 2 := ht.2
    linarith)
  obtain ⟨M, hM⟩ := exists_taylor_mean_remainder_bound ht₀.le (hfu.mono hsub)
  refine ⟨t₀, M, ht₀, fun t ht0 ht1 => ?_⟩
  have h1 := hM t ⟨ht0, ht1⟩
  rw [taylor_within_apply, Real.norm_eq_abs, sub_zero] at h1
  have e : ∑ k ∈ range (Q + 1), ((k.factorial : ℝ)⁻¹ * t ^ k) • iteratedDerivWithin k f (Icc 0 t₀) 0 =
      ∑ k ∈ range (Q + 1), t ^ k * taylorCoeff k f := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht₀) (hf.of_le ?_)
      (left_mem_Icc.2 ht₀.le)]
    · simp only [taylorCoeff, smul_eq_mul, div_eq_mul_inv]
      ring
    · rw [Finset.mem_range] at hk
      exact_mod_cast hk.le
  rwa [e] at h1

/-- A function which is `O(t^d)` at `0⁺` has no Taylor coefficients below `d`. -/
theorem taylorCoeff_eq_zero_of_le {f : ℝ → ℝ} {d : ℕ} (hf : ContDiffAt ℝ d f 0) {C t₀ : ℝ}
    (ht₀ : 0 < t₀) (hb : ∀ t, 0 < t → t ≤ t₀ → |f t| ≤ C * t ^ d) : ∀ k < d, taylorCoeff k f = 0 := by
  intro k hk
  obtain ⟨Q, rfl⟩ : ∃ Q, d = Q + 1 := ⟨d - 1, by omega⟩
  obtain ⟨t₁, M, ht₁, hM⟩ := taylor_bound (f := f) (Q := Q) (by exact_mod_cast hf)
  refine coeff_eq_zero_of_bound Q (fun k => taylorCoeff k f) (C + M) (min t₀ t₁) (lt_min ht₀ ht₁)
    (fun t ht htt => ?_) k (by omega)
  have h1 := hb t ht (htt.trans (min_le_left _ _))
  have h2 := hM t ht.le (htt.trans (min_le_right _ _))
  calc |∑ j ∈ range (Q + 1), t ^ j * taylorCoeff j f|
      = |f t - (f t - ∑ j ∈ range (Q + 1), t ^ j * taylorCoeff j f)| := by ring_nf
    _ ≤ |f t| + |f t - ∑ j ∈ range (Q + 1), t ^ j * taylorCoeff j f| := abs_sub _ _
    _ ≤ C * t ^ (Q + 1) + M * t ^ (Q + 1) := add_le_add h1 h2
    _ = (C + M) * t ^ (Q + 1) := by ring

/-- The reorganisation of `Σ_h s^{2h} Σ_k (λs)^k e_{h,k}` by powers of `s`. -/
private theorem reorg (H Q : ℕ) (e : ℕ → ℕ → ℝ) (l s : ℝ) :
    ∑ m ∈ range (2 * H + Q + 1), s ^ m *
        ∑ k ∈ range (Q + 1), l ^ k * ∑ h ∈ range (H + 1), (if 2 * h + k = m then e h k else 0) =
      ∑ h ∈ range (H + 1), s ^ (2 * h) * ∑ k ∈ range (Q + 1), (l * s) ^ k * e h k := by
  simp_rw [mul_sum]
  rw [Finset.sum_comm]
  have e1 : ∀ k ∈ range (Q + 1), ∑ m ∈ range (2 * H + Q + 1), ∑ h ∈ range (H + 1),
      s ^ m * (l ^ k * (if 2 * h + k = m then e h k else 0)) =
      ∑ h ∈ range (H + 1), ∑ m ∈ range (2 * H + Q + 1),
        (if 2 * h + k = m then s ^ (2 * h + k) * (l ^ k * e h k) else 0) := by
    intro k _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun m _ => ?_
    split_ifs with hm
    · rw [hm]
    · simp
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_ite_eq, if_pos]
  · ring
  · rw [Finset.mem_range] at hh hk ⊢
    omega

/-- **The scaling argument.** -/
theorem scal_coeff (H Q : ℕ) (E : ℕ → ℝ → ℝ) (hE : ∀ h ∈ range (H + 1), ContDiffAt ℝ (Q + 1) (E h) 0)
    (hb : ∀ l : ℝ, 0 < l → l ≤ 1 → ∃ C s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s ≤ s₀ →
      |∑ h ∈ range (H + 1), s ^ (2 * h) * E h (l * s)| ≤ C * s ^ (Q + 1)) :
    ∀ h ∈ range (H + 1), ∀ k, 2 * h + k ≤ Q → taylorCoeff k (E h) = 0 := by
  have ht : ∀ h, ∃ t₀ M : ℝ, 0 < t₀ ∧ (h ∈ range (H + 1) → ∀ t, 0 ≤ t → t ≤ t₀ →
      |E h t - ∑ k ∈ range (Q + 1), t ^ k * taylorCoeff k (E h)| ≤ M * t ^ (Q + 1)) := by
    intro h
    by_cases hh : h ∈ range (H + 1)
    · obtain ⟨t₀, M, h0, hM⟩ := taylor_bound (hE h hh)
      exact ⟨t₀, M, h0, fun _ => hM⟩
    · exact ⟨1, 0, one_pos, fun h' => absurd h' hh⟩
  choose t₀ M ht₀ hM using ht
  set T := (range (H + 1)).inf' nonempty_range_add_one t₀
  have hT : 0 < T := (Finset.lt_inf'_iff _).2 fun h _ => ht₀ h
  set e : ℕ → ℕ → ℝ := fun h k => taylorCoeff k (E h) with he
  set Mt := ∑ h ∈ range (H + 1), |M h|
  set a : ℕ → ℕ → ℝ := fun m k => ∑ h ∈ range (H + 1), (if 2 * h + k = m then e h k else 0)
  have step1 : ∀ l : ℝ, 0 < l → l ≤ 1 → ∀ m ≤ Q, ∑ k ∈ range (Q + 1), l ^ k * a m k = 0 := by
    intro l hl hl1
    obtain ⟨C, s₀, hs₀, hC⟩ := hb l hl hl1
    refine coeff_eq_zero_of_bound' Q (2 * H + Q) (by omega)
      (fun m => ∑ k ∈ range (Q + 1), l ^ k * a m k) (C + Mt) (min s₀ (min T 1))
      (lt_min hs₀ (lt_min hT one_pos)) fun s hs hss => ?_
    have hs1 : s ≤ 1 := hss.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsT : s ≤ T := hss.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [reorg H Q e l s]
    have hls0 : 0 ≤ l * s := by positivity
    have hls : l * s ≤ s := by nlinarith
    have hrem : ∀ h ∈ range (H + 1), |s ^ (2 * h) * (E h (l * s) -
        ∑ k ∈ range (Q + 1), (l * s) ^ k * e h k)| ≤ |M h| * s ^ (Q + 1) := by
      intro h hh
      have h1 := hM h hh (l * s) hls0 (hls.trans (hsT.trans (Finset.inf'_le _ hh)))
      rw [abs_mul, abs_of_nonneg (pow_nonneg hs.le _)]
      have h2 : s ^ (2 * h) ≤ 1 := pow_le_one₀ hs.le hs1
      have h3 : (l * s) ^ (Q + 1) ≤ s ^ (Q + 1) := pow_le_pow_left₀ hls0 hls _
      have h4 : M h * (l * s) ^ (Q + 1) ≤ |M h| * s ^ (Q + 1) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hls0 _)).trans
          (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
      calc s ^ (2 * h) * |E h (l * s) - ∑ k ∈ range (Q + 1), (l * s) ^ k * e h k|
          ≤ 1 * |E h (l * s) - ∑ k ∈ range (Q + 1), (l * s) ^ k * e h k| :=
            mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
        _ ≤ |M h| * s ^ (Q + 1) := by rw [one_mul]; exact h1.trans h4
    have e2 : ∑ h ∈ range (H + 1), s ^ (2 * h) * ∑ k ∈ range (Q + 1), (l * s) ^ k * e h k =
        ∑ h ∈ range (H + 1), s ^ (2 * h) * E h (l * s) -
          ∑ h ∈ range (H + 1), s ^ (2 * h) * (E h (l * s) - ∑ k ∈ range (Q + 1), (l * s) ^ k * e h k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      ring
    rw [e2]
    refine (abs_sub _ _).trans ?_
    have h5 := hC s hs (hss.trans (min_le_left _ _))
    have h6 : |∑ h ∈ range (H + 1), s ^ (2 * h) * (E h (l * s) -
        ∑ k ∈ range (Q + 1), (l * s) ^ k * e h k)| ≤ Mt * s ^ (Q + 1) := by
      rw [Finset.sum_mul]
      exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hrem)
    linarith
  have step2 : ∀ m ≤ Q, ∀ k ≤ Q, a m k = 0 := by
    intro m hm
    refine coeff_eq_zero_of_bound Q (a m) 0 1 one_pos fun l hl hl1 => ?_
    rw [step1 l hl hl1 m hm]
    simp
  intro h hh k hk
  have := step2 (2 * h + k) hk k (by omega)
  simp only [a] at this
  rw [Finset.sum_eq_single h] at this
  · simpa [he] using this
  · intro h' _ hne
    rw [if_neg (by omega)]
  · intro hn
    exact absurd hh hn

end YMFlow.M2.Proofs.Output
