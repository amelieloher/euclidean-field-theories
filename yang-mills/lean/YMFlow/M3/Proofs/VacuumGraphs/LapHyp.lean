module

public import YMFlow.M3.Proofs.VacuumGraphs.LapSetup
public import YMFlow.Lib.Taylor.Taylor26

/-!
# `LapHyp 2` for the scaled exponent

`lapHyp`: under `LapData f u w R` the scaled exponent `Yscal f u w`, the coefficients `Ylap f u w` and the scaled
regions `Sscal R` satisfy the hypotheses `LapHyp 2` of `Lib.Laplace.laplace_estimate` (with `s₁ = 1`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open MeasureTheory Finset YMFlow.Lib.Laplace

variable {ι : Type} [Fintype ι]

theorem Ylap_zero (f u w : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι) :
    Ylap f u w 0 y = tcoef f 2 y + u 0 := by simp [Ylap]

theorem Ylap_one (f u w : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι) :
    Ylap f u w 1 y = tcoef f 3 y + tcoef u 1 y := by simp [Ylap]

theorem Ylap_two (f u w : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι) :
    Ylap f u w 2 y = tcoef f 4 y + tcoef u 2 y + w 0 := by simp [Ylap]

/-- The exact form of the remainder of the expansion of the exponent. -/
theorem Yscal_sub (f u w : EuclideanSpace ℝ ι → ℝ) (hf0 : f 0 = 0) (hf1 : ∀ y, tcoef f 1 y = 0) {s : ℝ}
    (hs : s ≠ 0) (y : EuclideanSpace ℝ ι) :
    Yscal f u w s y - ∑ j ∈ range 3, s ^ j * Ylap f u w j y =
      (s ^ 2)⁻¹ * (f (s • y) - ∑ j ∈ range 5, tcoef f j (s • y)) +
        (u (s • y) - ∑ j ∈ range 3, tcoef u j (s • y)) + s ^ 2 * (w (s • y) - ∑ j ∈ range 1, tcoef w j (s • y)) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, tcoef_smul, tcoef_zero, hf0, hf1, Ylap_zero, Ylap_one,
    Ylap_two, Yscal]
  field_simp
  ring

/-- The bound of the remainder. -/
theorem abs_Yscal_sub (f u w : EuclideanSpace ℝ ι → ℝ) (hf0 : f 0 = 0) (hf1 : ∀ y, tcoef f 1 y = 0)
    {ρ Cf Cu Cw : ℝ} (hCf : 0 ≤ Cf) (hCu : 0 ≤ Cu) (hCw : 0 ≤ Cw)
    (hf : ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ ρ → |f x - ∑ j ∈ range 5, tcoef f j x| ≤ Cf * ‖x‖ ^ 5)
    (hu : ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ ρ → |u x - ∑ j ∈ range 3, tcoef u j x| ≤ Cu * ‖x‖ ^ 3)
    (hw : ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ ρ → |w x - ∑ j ∈ range 1, tcoef w j x| ≤ Cw * ‖x‖ ^ 1)
    {s : ℝ} (hs : 0 < s) (y : EuclideanSpace ℝ ι) (hy : s * ‖y‖ ≤ ρ) :
    |Yscal f u w s y - ∑ j ∈ range 3, s ^ j * Ylap f u w j y| ≤ (Cf + Cu + Cw) * s ^ 3 * (1 + ‖y‖) ^ 5 := by
  have hx : ‖s • y‖ = s * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  rw [Yscal_sub f u w hf0 hf1 hs.ne' y]
  have e1 := hf (s • y) (by rw [hx]; exact hy)
  have e2 := hu (s • y) (by rw [hx]; exact hy)
  have e3 := hw (s • y) (by rw [hx]; exact hy)
  rw [hx] at e1 e2 e3
  have hn := norm_nonneg y
  have p5 := Lib.Taylor.pow_le_one_add_pow hn (le_refl 5)
  have p3 := Lib.Taylor.pow_le_one_add_pow hn (by norm_num : 3 ≤ 5)
  have p1 := Lib.Taylor.pow_le_one_add_pow hn (by norm_num : 1 ≤ 5)
  have hs2 : 0 < s ^ 2 := by positivity
  calc _ ≤ |(s ^ 2)⁻¹ * (f (s • y) - ∑ j ∈ range 5, tcoef f j (s • y))| +
        |u (s • y) - ∑ j ∈ range 3, tcoef u j (s • y)| +
        |s ^ 2 * (w (s • y) - ∑ j ∈ range 1, tcoef w j (s • y))| := abs_add_three _ _ _
    _ ≤ (s ^ 2)⁻¹ * (Cf * (s * ‖y‖) ^ 5) + Cu * (s * ‖y‖) ^ 3 + s ^ 2 * (Cw * (s * ‖y‖) ^ 1) := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hs2), abs_of_pos hs2]
        gcongr
    _ = s ^ 3 * (Cf * ‖y‖ ^ 5 + Cu * ‖y‖ ^ 3 + Cw * ‖y‖ ^ 1) := by field_simp
    _ ≤ s ^ 3 * (Cf * (1 + ‖y‖) ^ 5 + Cu * (1 + ‖y‖) ^ 5 + Cw * (1 + ‖y‖) ^ 5) := by gcongr
    _ = (Cf + Cu + Cw) * s ^ 3 * (1 + ‖y‖) ^ 5 := by ring

theorem continuous_Ylap (f u w : EuclideanSpace ℝ ι → ℝ) (j : ℕ) : Continuous (Ylap f u w j) := by
  unfold Ylap
  split_ifs
  · exact (continuous_tcoef f 2).add continuous_const
  · exact (continuous_tcoef f 3).add (continuous_tcoef u 1)
  · exact ((continuous_tcoef f 4).add (continuous_tcoef u 2)).add continuous_const
  · exact continuous_const

theorem measurableSet_Sscal {R : Set (EuclideanSpace ℝ ι)} (hR : MeasurableSet R) (s : ℝ) :
    MeasurableSet (Sscal R s) :=
  hR.preimage (continuous_const_smul s).measurable

theorem aesm_Yscal {f u w : EuclideanSpace ℝ ι → ℝ} {R : Set (EuclideanSpace ℝ ι)} (h : LapData f u w R) (s : ℝ) :
    AEStronglyMeasurable ((Sscal R s).indicator fun y => Real.exp (-Yscal f u w s y)) volume := by
  have hS := measurableSet_Sscal h.meas s
  have hm : Set.MapsTo (fun y : EuclideanSpace ℝ ι => s • y) (Sscal R s) R := fun y hy => hy
  have hc0 : ContinuousOn (fun y : EuclideanSpace ℝ ι => s • y) (Sscal R s) :=
    (continuous_const_smul s).continuousOn
  have hc : ContinuousOn (fun y => Real.exp (-Yscal f u w s y)) (Sscal R s) := by
    unfold Yscal
    exact Real.continuous_exp.comp_continuousOn
      ((((continuousOn_const.mul (h.contf.comp hc0 hm)).add (h.contu.comp hc0 hm)).add
        (continuousOn_const.mul (h.contw.comp hc0 hm)))).neg
  exact (aestronglyMeasurable_indicator_iff hS).2 (hc.aestronglyMeasurable hS)

theorem Yscal_coer {f u w : EuclideanSpace ℝ ι → ℝ} {R : Set (EuclideanSpace ℝ ι)} {cR M : ℝ}
    (hC : ∀ x ∈ R, cR * ‖x‖ ^ 2 ≤ f x) (hM : ∀ x ∈ R, |u x| ≤ M ∧ |w x| ≤ M) (hM0 : 0 ≤ M)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {y : EuclideanSpace ℝ ι} (hy : y ∈ Sscal R s) :
    cR * ‖y‖ ^ 2 - 2 * M ≤ Yscal f u w s y := by
  have hx : ‖s • y‖ = s * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have h1 := hC _ hy
  rw [hx] at h1
  have h2 := (abs_le.1 (hM _ hy).1).1
  have h3 := (abs_le.1 (hM _ hy).2).1
  have hs2 : 0 < s ^ 2 := by positivity
  have hs21 : s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs1
  have e : (s ^ 2)⁻¹ * (cR * (s * ‖y‖) ^ 2) = cR * ‖y‖ ^ 2 := by field_simp
  have h4 : cR * ‖y‖ ^ 2 ≤ (s ^ 2)⁻¹ * f (s • y) := by
    rw [← e]; exact mul_le_mul_of_nonneg_left h1 (inv_pos.2 hs2).le
  have h5 : -M ≤ s ^ 2 * w (s • y) := by nlinarith
  unfold Yscal
  linarith

theorem Ylap_bound_one (f u w : EuclideanSpace ℝ ι → ℝ) {A3 B1 : ℝ} (hA3 : 0 ≤ A3) (hB1 : 0 ≤ B1)
    (h3 : ∀ y, |tcoef f 3 y| ≤ A3 * ‖y‖ ^ 3) (g1 : ∀ y, |tcoef u 1 y| ≤ B1 * ‖y‖ ^ 1) {C₁ : ℝ}
    (hC : A3 + B1 ≤ C₁) (y : EuclideanSpace ℝ ι) : |Ylap f u w 1 y| ≤ C₁ * (1 + ‖y‖) ^ (1 + 2) := by
  rw [Ylap_one]
  have hn := norm_nonneg y
  have p3 := Lib.Taylor.pow_le_one_add_pow hn (le_refl 3)
  have p1 := Lib.Taylor.pow_le_one_add_pow hn (by norm_num : 1 ≤ 3)
  have hp : 0 ≤ (1 + ‖y‖) ^ 3 := by positivity
  calc |tcoef f 3 y + tcoef u 1 y| ≤ A3 * ‖y‖ ^ 3 + B1 * ‖y‖ ^ 1 := (abs_add_le _ _).trans (add_le_add (h3 y) (g1 y))
    _ ≤ A3 * (1 + ‖y‖) ^ 3 + B1 * (1 + ‖y‖) ^ 3 := by gcongr
    _ = (A3 + B1) * (1 + ‖y‖) ^ 3 := by ring
    _ ≤ C₁ * (1 + ‖y‖) ^ (1 + 2) := by gcongr

theorem Ylap_bound_two (f u w : EuclideanSpace ℝ ι → ℝ) {A4 B2 : ℝ} (hA4 : 0 ≤ A4) (hB2 : 0 ≤ B2)
    (h4 : ∀ y, |tcoef f 4 y| ≤ A4 * ‖y‖ ^ 4) (g2 : ∀ y, |tcoef u 2 y| ≤ B2 * ‖y‖ ^ 2) {C₁ : ℝ}
    (hC : A4 + B2 + |w 0| ≤ C₁) (y : EuclideanSpace ℝ ι) : |Ylap f u w 2 y| ≤ C₁ * (1 + ‖y‖) ^ (2 + 2) := by
  rw [Ylap_two]
  have hn := norm_nonneg y
  have p4 := Lib.Taylor.pow_le_one_add_pow hn (le_refl 4)
  have p2 := Lib.Taylor.pow_le_one_add_pow hn (by norm_num : 2 ≤ 4)
  have p0 := Lib.Taylor.pow_le_one_add_pow hn (by norm_num : 0 ≤ 4)
  rw [pow_zero] at p0
  have hp : 0 ≤ (1 + ‖y‖) ^ 4 := by positivity
  calc |tcoef f 4 y + tcoef u 2 y + w 0| ≤ A4 * ‖y‖ ^ 4 + B2 * ‖y‖ ^ 2 + |w 0| :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (h4 y) (g2 y))) le_rfl)
    _ ≤ A4 * (1 + ‖y‖) ^ 4 + B2 * (1 + ‖y‖) ^ 4 + |w 0| * (1 + ‖y‖) ^ 4 := by
        gcongr; exact le_mul_of_one_le_right (abs_nonneg _) p0
    _ = (A4 + B2 + |w 0|) * (1 + ‖y‖) ^ 4 := by ring
    _ ≤ C₁ * (1 + ‖y‖) ^ (2 + 2) := by gcongr

/-- **`LapHyp 2`** for the scaled exponent, with `s₁ = 1`. -/
theorem lapHyp {f u w : EuclideanSpace ℝ ι → ℝ} {R : Set (EuclideanSpace ℝ ι)} (h : LapData f u w R) :
    ∃ c₀ C₀ C₁ C₂ ρ : ℝ, 0 < c₀ ∧ 0 < ρ ∧
      LapHyp 2 c₀ C₀ C₁ C₂ ρ 1 (Yscal f u w) (Ylap f u w) (Sscal R) := by
  obtain ⟨ρf, hρf, Cf, hCf, hf⟩ := taylor_tcoef f 4 (by exact_mod_cast h.cf)
  obtain ⟨ρu, hρu, Cu, hCu, hu⟩ := taylor_tcoef u 2 (by exact_mod_cast h.cu)
  obtain ⟨ρw, hρw, Cw, hCw, hw⟩ := taylor_tcoef w 0 (by exact_mod_cast h.cw)
  obtain ⟨ch, hch, hH⟩ := h.hess
  obtain ⟨ρR, hρR, hB⟩ := h.ball
  obtain ⟨cR, hcR, hC⟩ := h.coer
  obtain ⟨M, hM⟩ := h.bdd
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (hB (Metric.mem_ball_self hρR))).1
  obtain ⟨A3, hA3, h3⟩ := abs_tcoef_le f 3
  obtain ⟨A4, hA4, h4⟩ := abs_tcoef_le f 4
  obtain ⟨B1, hB1, g1⟩ := abs_tcoef_le u 1
  obtain ⟨B2, hB2, g2⟩ := abs_tcoef_le u 2
  set ρ := min (min ρf ρu) (min ρw ρR) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hρf hρu) (lt_min hρw hρR)
  have hρf' : ρ ≤ ρf := (min_le_left _ _).trans (min_le_left _ _)
  have hρu' : ρ ≤ ρu := (min_le_left _ _).trans (min_le_right _ _)
  have hρw' : ρ ≤ ρw := (min_le_right _ _).trans (min_le_left _ _)
  have hρR' : ρ ≤ ρR := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min ch cR, |u 0| + 2 * M, A3 + B1 + (A4 + B2 + |w 0|), Cf + Cu + Cw, ρ, lt_min hch hcR, hρ0,
    ?_, fun j _ => continuous_Ylap f u w j, ?_, ?_, ?_, fun s _ _ => aesm_Yscal h s⟩
  · intro y
    rw [Ylap_zero]
    have h1 := hH y
    have h2 := neg_abs_le (u 0)
    have h3 : min ch cR * ‖y‖ ^ 2 ≤ ch * ‖y‖ ^ 2 := by gcongr; exact min_le_left _ _
    linarith
  · intro j hj1 hj2 y
    interval_cases j
    · exact Ylap_bound_one f u w hA3 hB1 h3 g1 (by linarith [abs_nonneg (w 0)]) y
    · exact Ylap_bound_two f u w hA4 hB2 h4 g2 (by linarith) y
  · intro s hs _ y hy
    have hsy : s * ‖y‖ ≤ ρ := by nlinarith
    refine ⟨?_, abs_Yscal_sub f u w h.f0 h.f1 hCf hCu hCw (fun x hx => hf x (hx.trans hρf'))
      (fun x hx => hu x (hx.trans hρu')) (fun x hx => hw x (hx.trans hρw')) hs y hsy⟩
    apply hB
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    nlinarith
  · intro s hs hs1 y hy
    have := Yscal_coer hC hM hM0 hs hs1 hy
    have h3 : min ch cR * ‖y‖ ^ 2 ≤ cR * ‖y‖ ^ 2 := by gcongr; exact min_le_right _ _
    linarith [abs_nonneg (u 0)]

end YMFlow.M3.Proofs.VacuumGraphs
