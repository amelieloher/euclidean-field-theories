module

public import KPZ.Proofs.SHF.Stationary.Pieces.Form
import KPZ.Proofs.Common.GaussianKernels

/-!
# Lemma 4.5(iii): Gaussian bounds for the tails of `Γ`

Deterministic bounds for the truncation step of the proof of Lemma 4.5(iii) of the SHF paper
(`paper-shf/sections/04-stationary.tex:124`). After the kernels are replaced by their means, the
part of `Γ` where one of the points `x, z_1, …` has norm at least `N` is bounded by
* `(p_{t_Γ} * g)(x)` where `|x| ≥ R`, and
* `C e^{-((N - R)/2)²/(4 t_Γ)} (p_{2 t_Γ} * g)(x)` where `|x| < R`: some increment of the path
  `x → z_1 → …` is at least `(N - R)/2` (`kernel_le_tail`, from `heatKernel_double_time`).

* `psi_one_le`, `psi_two_le`: these bounds for one and two pieces.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.PiecesProof

theorem kernel_le_two {u : ℝ} (hu : 0 < u) (Δ : Plane) :
    heatKernel u Δ ≤ 2 * heatKernel (2 * u) Δ := by
  rw [heatKernel_double_time hu]
  have hp : 0 ≤ heatKernel (2 * u) Δ := heatKernel_nonneg' (by positivity) Δ
  have he : Real.exp (-‖Δ‖ ^ 2 / (4 * u)) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖Δ‖])
      (by positivity))
  nlinarith

theorem kernel_le_tail {u U r : ℝ} (hu : 0 < u) (huU : u ≤ U) (hr : 0 ≤ r) {Δ : Plane}
    (hΔ : r ≤ ‖Δ‖) :
    heatKernel u Δ ≤ 2 * Real.exp (-r ^ 2 / (4 * U)) * heatKernel (2 * u) Δ := by
  rw [heatKernel_double_time hu]
  have hp : 0 ≤ heatKernel (2 * u) Δ := heatKernel_nonneg' (by positivity) Δ
  have hU : 0 < U := hu.trans_le huU
  have he : Real.exp (-‖Δ‖ ^ 2 / (4 * u)) ≤ Real.exp (-r ^ 2 / (4 * U)) := by
    apply Real.exp_le_exp.2
    have h1 : r ^ 2 ≤ ‖Δ‖ ^ 2 := pow_le_pow_left₀ hr hΔ 2
    have h2 : r ^ 2 / (4 * U) ≤ ‖Δ‖ ^ 2 / (4 * u) :=
      div_le_div₀ (by positivity) h1 (by positivity) (by linarith)
    rw [neg_div, neg_div]
    linarith
  calc 2 * heatKernel (2 * u) Δ * Real.exp (-‖Δ‖ ^ 2 / (4 * u)) ≤
      2 * heatKernel (2 * u) Δ * Real.exp (-r ^ 2 / (4 * U)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

theorem ofReal_kernel_le_two {u : ℝ} (hu : 0 < u) (Δ : Plane) :
    ENNReal.ofReal (heatKernel u Δ) ≤ 2 * ENNReal.ofReal (heatKernel (2 * u) Δ) := by
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (kernel_le_two hu Δ)

theorem ofReal_kernel_le_tail {u U r : ℝ} (hu : 0 < u) (huU : u ≤ U) (hr : 0 ≤ r) {Δ : Plane}
    (hΔ : r ≤ ‖Δ‖) :
    ENNReal.ofReal (heatKernel u Δ) ≤
      2 * ENNReal.ofReal (Real.exp (-r ^ 2 / (4 * U))) * ENNReal.ofReal (heatKernel (2 * u) Δ) := by
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (kernel_le_tail hu huU hr hΔ)

theorem norm_lt_of_max {a b c N : ℝ} (ha : a < N) (hb : b < N) (hc : c < N) :
    max a (max b c) < N :=
  max_lt ha (max_lt hb hc)

/-- The tail integrand of one piece. -/
@[expose] def tailOne (ς : ℝ) (G : Plane → ℝ≥0∞) (N : ℝ) (u : Plane × (Plane × Plane)) :
    ℝ≥0∞ :=
  {u : Plane × (Plane × Plane) | N ≤ ‖u‖}.indicator (F1 ς G) u

/-- The tail integrand of two pieces. -/
@[expose] def tailTwo (ς₁ ς₂ : ℝ) (G : Plane → ℝ≥0∞) (N : ℝ)
    (u : Plane × ((Plane × Plane) × (Plane × Plane))) : ℝ≥0∞ :=
  {u : Plane × ((Plane × Plane) × (Plane × Plane)) | N ≤ ‖u‖}.indicator (F2 ς₁ ς₂ G) u

theorem measurable_tailOne (ς : ℝ) {G : Plane → ℝ≥0∞} (hG : Measurable G) (N : ℝ) :
    Measurable (tailOne ς G N) :=
  (measurable_F1 ς hG).indicator (measurableSet_le measurable_const measurable_norm)

theorem measurable_tailTwo (ς₁ ς₂ : ℝ) {G : Plane → ℝ≥0∞} (hG : Measurable G) (N : ℝ) :
    Measurable (tailTwo ς₁ ς₂ G N) :=
  (measurable_F2 ς₁ ς₂ hG).indicator (measurableSet_le measurable_const measurable_norm)

/-- The tail of one piece, after the kernel is replaced by its mean. -/
theorem psi_one_le {ς τ q R N : ℝ} (hς : 0 < ς) (hτ : 0 < τ) {G : Plane → ℝ≥0∞}
    (hG : Measurable G) (hq : ∀ y, G y ≠ 0 → ‖y‖ ≤ q) (hqR : q < R) (hRN : R ≤ N) (x : Plane) :
    ∫⁻ w : Plane × Plane, ENNReal.ofReal (heatKernel τ (w.2 - w.1)) * tailOne ς G N (x, w) ≤
      {x : Plane | R ≤ ‖x‖}.indicator
          (fun x => ∫⁻ y, ENNReal.ofReal (heatKernel (ς + τ) (y - x)) * G y) x +
        4 * ENNReal.ofReal (Real.exp (-((N - R) / 2) ^ 2 / (4 * (ς + τ)))) *
          ∫⁻ y, ENNReal.ofReal (heatKernel (2 * ς + 2 * τ) (y - x)) * G y := by
  by_cases hx : R ≤ ‖x‖
  · rw [indicator_of_mem (show x ∈ {x : Plane | R ≤ ‖x‖} from hx)]
    refine le_trans ?_ le_self_add
    rw [← lintegral_mean_one hς hτ hG x]
    refine lintegral_mono fun w => mul_le_mul_right ?_ _
    exact indicator_le_self _ _ _
  · rw [indicator_of_notMem (show x ∉ {x : Plane | R ≤ ‖x‖} from hx), zero_add]
    push Not at hx
    set e := ENNReal.ofReal (Real.exp (-((N - R) / 2) ^ 2 / (4 * (ς + τ))))
    rw [← lintegral_mean_one (by positivity : 0 < 2 * ς) (by positivity : 0 < 2 * τ) hG x,
      ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun w => ?_
    by_cases hN : (x, w) ∈ {u : Plane × (Plane × Plane) | N ≤ ‖u‖}
    · rw [tailOne, indicator_of_mem hN, F1, F1]
      by_cases hGw : G w.2 = 0
      · simp [hGw]
      have hw2 : ‖w.2‖ < N := lt_of_le_of_lt (hq _ hGw) (hqR.trans_le hRN)
      have hw1 : N ≤ ‖w.1‖ := by
        by_contra h
        push Not at h
        have := norm_lt_of_max (hx.trans_le hRN) h hw2
        simp only [mem_ofPred_eq] at hN
        rw [Prod.norm_def, Prod.norm_def] at hN
        exact absurd hN (not_le.2 this)
      have hd : (N - R) / 2 ≤ ‖w.1 - x‖ := by
        have := norm_sub_norm_le w.1 x
        linarith
      have h1 := ofReal_kernel_le_two hτ (w.2 - w.1)
      have h2 := ofReal_kernel_le_tail hς (by linarith : ς ≤ ς + τ) (by linarith) hd
      calc ENNReal.ofReal (heatKernel τ (w.2 - w.1)) *
            (ENNReal.ofReal (heatKernel ς (w.1 - x)) * G w.2) ≤
          (2 * ENNReal.ofReal (heatKernel (2 * τ) (w.2 - w.1))) *
            ((2 * e * ENNReal.ofReal (heatKernel (2 * ς) (w.1 - x))) * G w.2) := by
            gcongr
        _ = 4 * e * (ENNReal.ofReal (heatKernel (2 * τ) (w.2 - w.1)) *
            (ENNReal.ofReal (heatKernel (2 * ς) (w.1 - x)) * G w.2)) := by
            rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
            ring
    · rw [tailOne, indicator_of_notMem hN, mul_zero]
      exact bot_le

theorem prod_bound {a1 a2 a3 a4 b1 b2 b3 b4 e G : ℝ≥0∞} (h1 : a1 ≤ 2 * b1) (h2 : a2 ≤ 2 * b2)
    (h3 : a3 ≤ 2 * b3) (h4 : a4 ≤ 2 * b4)
    (hj : a1 ≤ 2 * e * b1 ∨ a2 ≤ 2 * e * b2 ∨ a4 ≤ 2 * e * b4) :
    a2 * a4 * (a1 * a3 * G) ≤ 16 * e * (b2 * b4 * (b1 * b3 * G)) := by
  have h16 : (16 : ℝ≥0∞) = 2 * 2 * 2 * 2 := by norm_num
  rcases hj with h | h | h
  · calc a2 * a4 * (a1 * a3 * G) ≤ (2 * b2) * (2 * b4) * ((2 * e * b1) * (2 * b3) * G) := by
          gcongr
      _ = _ := by rw [h16]; ring
  · calc a2 * a4 * (a1 * a3 * G) ≤ (2 * e * b2) * (2 * b4) * ((2 * b1) * (2 * b3) * G) := by
          gcongr
      _ = _ := by rw [h16]; ring
  · calc a2 * a4 * (a1 * a3 * G) ≤ (2 * b2) * (2 * e * b4) * ((2 * b1) * (2 * b3) * G) := by
          gcongr
      _ = _ := by rw [h16]; ring

/-- The tail of two pieces, after the kernels are replaced by their means. -/
theorem psi_two_le {ς₁ τ₁ ς₂ τ₂ q R N : ℝ} (hς₁ : 0 < ς₁) (hτ₁ : 0 < τ₁) (hς₂ : 0 < ς₂)
    (hτ₂ : 0 < τ₂) {G : Plane → ℝ≥0∞} (hG : Measurable G) (hq : ∀ y, G y ≠ 0 → ‖y‖ ≤ q)
    (hqR : q < R) (hRN : R ≤ N) (x : Plane) :
    ∫⁻ w, ENNReal.ofReal (heatKernel τ₁ (w.1.2 - w.1.1)) *
        ENNReal.ofReal (heatKernel τ₂ (w.2.2 - w.2.1)) * tailTwo ς₁ ς₂ G N (x, w)
        ∂((volume : Measure (Plane × Plane)).prod volume) ≤
      {x : Plane | R ≤ ‖x‖}.indicator
          (fun x => ∫⁻ y, ENNReal.ofReal (heatKernel (ς₁ + τ₁ + ς₂ + τ₂) (y - x)) * G y) x +
        16 * ENNReal.ofReal (Real.exp (-((N - R) / 2) ^ 2 / (4 * (ς₁ + τ₁ + ς₂ + τ₂)))) *
          ∫⁻ y, ENNReal.ofReal (heatKernel (2 * ς₁ + 2 * τ₁ + 2 * ς₂ + 2 * τ₂) (y - x)) * G y := by
  have hT : 0 < ς₁ + τ₁ + ς₂ + τ₂ := by linarith
  by_cases hx : R ≤ ‖x‖
  · rw [indicator_of_mem (show x ∈ {x : Plane | R ≤ ‖x‖} from hx)]
    refine le_trans ?_ le_self_add
    have hm := lintegral_mean_two hς₁ hτ₁ hς₂ hτ₂ hG x
    rw [Measure.volume_eq_prod] at hm
    rw [← hm]
    refine lintegral_mono fun w => mul_le_mul_right ?_ _
    exact indicator_le_self _ _ _
  · rw [indicator_of_notMem (show x ∉ {x : Plane | R ≤ ‖x‖} from hx), zero_add]
    push Not at hx
    set e := ENNReal.ofReal (Real.exp (-((N - R) / 2) ^ 2 / (4 * (ς₁ + τ₁ + ς₂ + τ₂))))
    have hm := lintegral_mean_two (by positivity : 0 < 2 * ς₁) (by positivity : 0 < 2 * τ₁)
      (by positivity : 0 < 2 * ς₂) (by positivity : 0 < 2 * τ₂) hG x
    rw [Measure.volume_eq_prod] at hm
    rw [← hm, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun w => ?_
    by_cases hN : (x, w) ∈ {u : Plane × ((Plane × Plane) × (Plane × Plane)) | N ≤ ‖u‖}
    · rw [tailTwo, indicator_of_mem hN, F2, F2]
      by_cases hGw : G w.2.2 = 0
      · simp [hGw]
      have hw22 : ‖w.2.2‖ < N := lt_of_le_of_lt (hq _ hGw) (hqR.trans_le hRN)
      have hr : 0 ≤ (N - R) / 2 := by linarith
      have hj : (N - R) / 2 ≤ ‖w.1.1 - x‖ ∨ (N - R) / 2 ≤ ‖w.1.2 - w.1.1‖ ∨
          (N - R) / 2 ≤ ‖w.2.2 - w.2.1‖ := by
        simp only [mem_ofPred_eq] at hN
        rw [Prod.norm_def, Prod.norm_def, Prod.norm_def, Prod.norm_def] at hN
        by_cases h11 : N ≤ ‖w.1.1‖
        · left
          have := norm_sub_norm_le w.1.1 x
          linarith
        by_cases h12 : N ≤ ‖w.1.2‖
        · have h1 := norm_sub_norm_le w.1.2 x
          have h2 : ‖w.1.2 - x‖ ≤ ‖w.1.2 - w.1.1‖ + ‖w.1.1 - x‖ := by
            have := norm_add_le (w.1.2 - w.1.1) (w.1.1 - x)
            rwa [sub_add_sub_cancel] at this
          by_cases h3 : (N - R) / 2 ≤ ‖w.1.1 - x‖
          · exact Or.inl h3
          · right; left; linarith
        by_cases h21 : N ≤ ‖w.2.1‖
        · right; right
          have := norm_sub_norm_le w.2.1 w.2.2
          rw [norm_sub_rev] at this
          linarith [hq _ hGw]
        push Not at h11 h12 h21
        exact absurd hN (not_le.2 (max_lt (hx.trans_le hRN) (max_lt (max_lt h11 h12)
          (max_lt h21 hw22))))
      have hU1 : ς₁ ≤ ς₁ + τ₁ + ς₂ + τ₂ := by linarith
      have hU2 : τ₁ ≤ ς₁ + τ₁ + ς₂ + τ₂ := by linarith
      have hU4 : τ₂ ≤ ς₁ + τ₁ + ς₂ + τ₂ := by linarith
      refine prod_bound (ofReal_kernel_le_two hς₁ _) (ofReal_kernel_le_two hτ₁ _)
        (ofReal_kernel_le_two hς₂ _) (ofReal_kernel_le_two hτ₂ _) ?_
      rcases hj with h | h | h
      · exact Or.inl (ofReal_kernel_le_tail hς₁ hU1 hr h)
      · exact Or.inr (Or.inl (ofReal_kernel_le_tail hτ₁ hU2 hr h))
      · exact Or.inr (Or.inr (ofReal_kernel_le_tail hτ₂ hU4 hr h))
    · rw [tailTwo, indicator_of_notMem hN, mul_zero]
      exact bot_le

end KPZ.SHF.PiecesProof
