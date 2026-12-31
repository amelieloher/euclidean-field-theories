module

public import YMFlow.M3.Proofs.VacuumGraphs.LapSetup

/-!
# `LapData` on small regions

For `f, u, w` smooth at `0` with `f(0) = 0`, no linear term and a positive definite quadratic term, the hypotheses
`LapData` hold on the regions `{x | ‖x‖_∞ < ρ}` for all small `ρ > 0`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open MeasureTheory Finset Metric Filter Topology

variable {ι : Type} [Fintype ι]

/-- The region `{x | ‖x‖_∞ < ρ}`. -/
def RE (ρ : ℝ) : Set (EuclideanSpace ℝ ι) := {x | ‖x.ofLp‖ < ρ}

theorem isOpen_RE (ρ : ℝ) : IsOpen (RE (ι := ι) ρ) :=
  isOpen_lt (continuous_norm.comp (PiLp.continuous_ofLp 2 _)) continuous_const

theorem norm_ofLp_le (x : EuclideanSpace ℝ ι) : ‖x.ofLp‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun i => PiLp.norm_apply_le x i

theorem ball_subset_RE (ρ : ℝ) : ball 0 ρ ⊆ RE (ι := ι) ρ := fun x hx => by
  rw [mem_ball_zero_iff] at hx
  exact lt_of_le_of_lt (norm_ofLp_le x) hx

theorem RE_subset {ρ : ℝ} (hρ : 0 ≤ ρ) :
    RE (ι := ι) ρ ⊆ closedBall 0 (Real.sqrt (Fintype.card ι) * ρ) := fun x hx => by
  rw [mem_closedBall_zero_iff]
  have hx' : ∀ i, ‖x.ofLp i‖ ≤ ρ := fun i => (norm_le_pi_norm x.ofLp i).trans (le_of_lt hx)
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt (Fintype.card ι) * ρ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : ι, ρ ^ 2 := Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hx' i) 2
      _ = (Fintype.card ι : ℝ) * ρ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- **`LapData` on small regions.** -/
theorem lapData_of {f u w : EuclideanSpace ℝ ι → ℝ} (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f 0)
    (hu : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u 0) (hw : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w 0)
    (hf0 : f 0 = 0) (hf1 : ∀ y, tcoef f 1 y = 0) {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hf2 : ∀ y, c₂ * ‖y‖ ^ 2 ≤ tcoef f 2 y) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → LapData f u w (RE ρ) := by
  have hle : ∀ k : ℕ, ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun k =>
    WithTop.coe_le_coe.2 le_top
  obtain ⟨ρT, hρT, C, hC, hT⟩ := taylor_tcoef f 2 (hf.of_le (hle 3))
  have hev : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ ι), ContinuousAt f x ∧ ContinuousAt u x ∧ ContinuousAt w x := by
    filter_upwards [(hf.of_le (hle 1)).eventually (by simp), (hu.of_le (hle 1)).eventually (by simp),
      (hw.of_le (hle 1)).eventually (by simp)] with x a1 a2 a3
    exact ⟨a1.continuousAt, a2.continuousAt, a3.continuousAt⟩
  obtain ⟨ρc, hρc, hcball⟩ := Metric.eventually_nhds_iff.1 hev
  set s := Real.sqrt (Fintype.card ι) + 1 with hs
  have hs0 : 0 < s := by positivity
  set ρ₀ := min (ρT / s) (min (c₂ / (2 * C + 1) / s) (ρc / 2 / s))
  have hρ₀ : 0 < ρ₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρρ => ?_⟩
  have hsub : RE (ι := ι) ρ ⊆ closedBall 0 (s * ρ) := fun x hx => by
    have := RE_subset hρ.le hx
    rw [mem_closedBall_zero_iff] at this ⊢
    exact this.trans (by gcongr; linarith)
  have hsρ : s * ρ ≤ s * ρ₀ := by gcongr
  have h1 : s * ρ ≤ ρT := hsρ.trans (by
    calc s * ρ₀ ≤ s * (ρT / s) := by gcongr; exact min_le_left _ _
      _ = ρT := by field_simp)
  have h2 : s * ρ ≤ c₂ / (2 * C + 1) := hsρ.trans (by
    calc s * ρ₀ ≤ s * (c₂ / (2 * C + 1) / s) := by gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
      _ = c₂ / (2 * C + 1) := by field_simp)
  have h3 : s * ρ ≤ ρc / 2 := hsρ.trans (by
    calc s * ρ₀ ≤ s * (ρc / 2 / s) := by gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
      _ = ρc / 2 := by field_simp)
  have hK : closedBall (0 : EuclideanSpace ℝ ι) (ρc / 2) ⊆
      {x | ContinuousAt f x ∧ ContinuousAt u x ∧ ContinuousAt w x} := fun x hx => by
    apply hcball
    rw [mem_closedBall, dist_zero_right] at hx
    rw [dist_zero_right]; linarith
  have hRK : RE (ι := ι) ρ ⊆ closedBall 0 (ρc / 2) := fun x hx =>
    closedBall_subset_closedBall h3 (hsub hx)
  obtain ⟨Mu, hMu⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ ι) (ρc / 2)).exists_bound_of_continuousOn
    (f := u) fun x hx => (hK hx).2.1.continuousWithinAt
  obtain ⟨Mw, hMw⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ ι) (ρc / 2)).exists_bound_of_continuousOn
    (f := w) fun x hx => (hK hx).2.2.continuousWithinAt
  refine
    { meas := (isOpen_RE ρ).measurableSet
      cf := hf.of_le (hle 5)
      cu := hu.of_le (hle 3)
      cw := hw.of_le (hle 1)
      f0 := hf0
      f1 := hf1
      hess := ⟨c₂, hc₂, hf2⟩
      ball := ⟨ρ, hρ, ball_subset_RE ρ⟩
      coer := ⟨c₂ / 2, by positivity, fun x hx => ?_⟩
      bdd := ⟨max Mu Mw, fun x hx => ⟨(hMu x (hRK hx)).trans (le_max_left _ _),
        (hMw x (hRK hx)).trans (le_max_right _ _)⟩⟩
      contf := fun x hx => (hK (hRK hx)).1.continuousWithinAt
      contu := fun x hx => (hK (hRK hx)).2.1.continuousWithinAt
      contw := fun x hx => (hK (hRK hx)).2.2.continuousWithinAt }
  have hx1 : ‖x‖ ≤ s * ρ := by have := hsub hx; rwa [mem_closedBall_zero_iff] at this
  have hb := hT x (hx1.trans h1)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, tcoef_zero, hf0, hf1] at hb
  have hx2 : ‖x‖ ≤ c₂ / (2 * C + 1) := hx1.trans h2
  have hq := hf2 x
  have hcube : C * ‖x‖ ^ 3 ≤ c₂ / 2 * ‖x‖ ^ 2 := by
    have hn := norm_nonneg x
    have hCx : C * ‖x‖ ≤ c₂ / 2 := by
      calc C * ‖x‖ ≤ C * (c₂ / (2 * C + 1)) := by gcongr
        _ ≤ c₂ / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
    calc C * ‖x‖ ^ 3 = (C * ‖x‖) * ‖x‖ ^ 2 := by ring
      _ ≤ c₂ / 2 * ‖x‖ ^ 2 := by gcongr
  have := (abs_le.1 hb).1
  norm_num at this
  linarith

end YMFlow.M3.Proofs.VacuumGraphs
