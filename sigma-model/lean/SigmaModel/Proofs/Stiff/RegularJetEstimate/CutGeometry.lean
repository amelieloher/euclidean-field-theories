module

public import SigmaModel.Proofs.Stiff.RegularJetEstimate.Bounds

/-!
# `RegularJetEstimate`: the cut region in shifted and scaled tangent coordinates

P2:L2708–2712 and L2731. Inside the cut the scaled fine field is small, outside the fluctuation
is of order the inverse scale, and inside the cut the exponent is the action up to the fifth
order of the scale.
-/

public section

open MeasureTheory Filter Set SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open scoped Topology Matrix

namespace SigmaModel.RegularJetEstimate

variable {g : Grid} {d : ℕ}

/-- The cut of the sphere integral in the shifted and scaled coordinates. -/
@[expose] noncomputable def cutSet (M : (g.Y → Amb d) → g.X → Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1))
    (v : g.Y → Amb d) (w0 : g.X × Fin d → ℝ) (r s : ℝ) : Set (g.X × Fin d → ℝ) :=
  {y | ∀ x, ‖M (s • v) x (driftChart (s • fieldEquiv g.X d (w0 + y) x)) - pole d‖ < r}

/-- The exponent which remains after the Gaussian factor is removed. -/
@[expose] noncomputable def cutExp (D : ConditionalData g d)
    (Φ : (g.Y → Amb d) × (g.X × Fin d → ℝ) → ℝ) (v : g.Y → Amb d) (w0 : g.X × Fin d → ℝ)
    (σ s : ℝ) (y : g.X × Fin d → ℝ) : ℝ :=
  (Φ (s • (v, w0 + y)) - Φ 0) / s^2 - (y ⬝ᵥ (D.stiffness *ᵥ y)) / 2 - σ +
    (∑ x, Real.log (1 - ‖s • fieldEquiv g.X d (w0 + y) x‖^2)) / 2

/-- A scale which is small compared with the radius of the cut. -/
@[expose] def SmallScale (M : (g.Y → Amb d) → g.X → Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1))
    (v : g.Y → Amb d) (w0 : g.X × Fin d → ℝ) (r s : ℝ) : Prop :=
  0 < s ∧ s ≤ 1 ∧ s * (1 + ‖w0‖) < r ∧ s * ‖v‖ < r ∧
    ∀ x, ‖M (s • v) x (pole d) - pole d‖ < r/2

theorem eventually_smallScale (M : (g.Y → Amb d) → g.X → Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1))
    (hM : ∀ x, Tendsto (fun v => M v x (pole d)) (𝓝 0) (𝓝 (pole d)))
    (v : g.Y → Amb d) (w0 : g.X × Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), SmallScale M v w0 r s := by
  have hs0 : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have hlt (c : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ s in 𝓝[>] (0:ℝ), s * c < b := by
    have h : Tendsto (fun s : ℝ => s * c) (𝓝[>] 0) (𝓝 0) := by
      have := (tendsto_id (x := 𝓝 (0:ℝ))).mul_const c
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact h.eventually_lt_const hb
  have hMs : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x, ‖M (s • v) x (pole d) - pole d‖ < r/2 := by
    refine eventually_all.mpr fun x => ?_
    have h1 : Tendsto (fun s : ℝ => s • v) (𝓝[>] 0) (𝓝 0) := by
      have := (tendsto_id (x := 𝓝 (0:ℝ))).smul_const v
      rw [zero_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 := tendsto_iff_norm_sub_tendsto_zero.mp ((hM x).comp h1)
    exact h2.eventually_lt_const (half_pos hr)
  filter_upwards [hs0, hlt 1 one_pos, hlt (1 + ‖w0‖) hr, hlt ‖v‖ hr, hMs]
    with s h1 h2 h3 h4 h5
  exact ⟨h1, by linarith, h3, h4, h5⟩

variable {M : (g.Y → Amb d) → g.X → Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1)}
  {v : g.Y → Amb d} {w0 : g.X × Fin d → ℝ} {r s : ℝ}

/-- Inside the cut the scaled fine field is small. -/
theorem cut_inner (h : SmallScale M v w0 r s) {y : g.X × Fin d → ℝ}
    (hy : y ∈ cutSet M v w0 r s) :
    (∀ x, ‖s • fieldEquiv g.X d (w0 + y) x‖ ≤ 3*r/2) ∧ s * (1+‖y‖) ≤ 3*r ∧
      ‖s • ((v, w0 + y) : (g.Y → Amb d) × (g.X × Fin d → ℝ))‖ ≤ 3*r/2 := by
  obtain ⟨h1, _, h3, h4, h5⟩ := h
  have hr : 0 ≤ r := (mul_nonneg h1.le (norm_nonneg v)).trans h4.le
  have h6 (x : g.X) : ‖s • fieldEquiv g.X d (w0 + y) x‖ ≤ 3*r/2 := by
    refine (le_norm_driftChart_sub _).trans ?_
    obtain ⟨a, ha⟩ : ∃ a, a = s • fieldEquiv g.X d (w0 + y) x := ⟨_, rfl⟩
    have h8 : ‖M (s • v) x (driftChart a) - pole d‖ < r := ha ▸ hy x
    rw [← ha]
    have h7 := norm_sub_le_norm_sub_add_norm_sub (M (s • v) x (driftChart a))
      (pole d) (M (s • v) x (pole d))
    rw [norm_sub_rev (pole d), ← map_sub, (M (s • v) x).norm_map] at h7
    linarith only [h7, h8, h5 x]
  have h9 : s * ‖w0 + y‖ ≤ 3*r/2 := by
    have h10 : ‖w0 + y‖ ≤ 3*r/2/s := by
      refine (pi_norm_le_iff_of_nonneg (div_nonneg (by linarith only [hr]) h1.le)).mpr
        fun c => ?_
      rw [le_div_iff₀ h1, mul_comm]
      have h11 : ‖(w0 + y) c‖ ≤ ‖fieldEquiv g.X d (w0 + y) c.1‖ :=
        PiLp.norm_apply_le (fieldEquiv g.X d (w0 + y) c.1) c.2
      have h12 := h6 c.1
      rw [norm_smul, Real.norm_of_nonneg h1.le] at h12
      exact (mul_le_mul_of_nonneg_left h11 h1.le).trans h12
    rw [le_div_iff₀ h1, mul_comm] at h10
    exact h10
  refine ⟨h6, ?_, ?_⟩
  · have h10 : ‖y‖ ≤ ‖w0 + y‖ + ‖w0‖ := by
      have := norm_sub_le (w0 + y) w0
      rwa [add_sub_cancel_left] at this
    have h11 := mul_le_mul_of_nonneg_left h10 h1.le
    rw [mul_add] at h11 h3 ⊢
    linarith only [h9, h11, h3, hr]
  · rw [norm_smul, Real.norm_of_nonneg h1.le, Prod.norm_mk, mul_max_of_nonneg _ _ h1.le]
    exact max_le (by linarith only [h4, hr]) h9

/-- Outside the cut the fluctuation is of the order of the inverse scale. -/
theorem cut_outer (h : SmallScale M v w0 r s) (hr4 : r ≤ 1/4) {y : g.X × Fin d → ℝ}
    (hy : y ∉ cutSet M v w0 r s) : r/(4*(fieldW g d w0+1)) ≤ s * (1+‖y‖) := by
  obtain ⟨h1, _, _, _, h5⟩ := h
  obtain ⟨x, hx⟩ := not_forall.mp hy
  rw [not_lt] at hx
  obtain ⟨a, ha⟩ : ∃ a, a = s • fieldEquiv g.X d (w0 + y) x := ⟨_, rfl⟩
  rw [← ha] at hx
  have h6 : r/4 ≤ ‖a‖ := by
    by_cases h7 : ‖a‖ ≤ 1
    · have h8 := norm_driftChart_sub_le h7
      have h9 := norm_sub_le_norm_sub_add_norm_sub (M (s • v) x (driftChart a))
        (M (s • v) x (pole d)) (pole d)
      rw [← map_sub, (M (s • v) x).norm_map] at h9
      linarith only [h8, h9, hx, h5 x]
    · linarith only [h7, hr4]
  have hW := fieldW_nonneg (g := g) w0
  have h10 : ‖a‖ ≤ s * (fieldW g d w0 * (1+‖y‖)) := by
    rw [ha, norm_smul, Real.norm_of_nonneg h1.le]
    exact mul_le_mul_of_nonneg_left (norm_field_le w0 y x) h1.le
  have h11 : 0 ≤ s * (1+‖y‖) := mul_nonneg h1.le (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [h6, h10, h11, hW]

theorem isOpen_cutSet (M : (g.Y → Amb d) → g.X → Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1))
    (v : g.Y → Amb d) (w0 : g.X × Fin d → ℝ) (r s : ℝ) : IsOpen (cutSet M v w0 r s) := by
  have h : cutSet M v w0 r s = ⋂ x, {y | ‖M (s • v) x
      (driftChart (s • fieldEquiv g.X d (w0 + y) x)) - pole d‖ < r} := by
    ext y
    simp [cutSet]
  rw [h]
  refine isOpen_iInter_of_finite fun x => isOpen_lt ?_ continuous_const
  exact (((M (s • v) x).continuous.comp (continuous_driftChart.comp
    ((continuous_field w0 x).const_smul s))).sub continuous_const).norm

/-- The integrand is measurable inside the cut. -/
theorem aestronglyMeasurable_cut (D : ConditionalData g d)
    (Φ : (g.Y → Amb d) × (g.X × Fin d → ℝ) → ℝ) {rc : ℝ}
    (hcont : ContinuousOn Φ (Metric.ball 0 rc)) (σ : ℝ) (h : SmallScale M v w0 r s)
    (hr4 : r ≤ 1/4) (hrc : r ≤ rc/2) (μ : Measure (g.X × Fin d → ℝ)) :
    AEStronglyMeasurable
      ((cutSet M v w0 r s).indicator fun y => Real.exp (-cutExp D Φ v w0 σ s y)) μ := by
  have hopen := isOpen_cutSet M v w0 r s
  rw [aestronglyMeasurable_indicator_iff hopen.measurableSet]
  refine ContinuousOn.aestronglyMeasurable ?_ hopen.measurableSet
  refine ContinuousOn.rexp (ContinuousOn.neg ?_)
  have h1 : ContinuousOn (fun y : g.X × Fin d → ℝ => Φ (s • (v, w0 + y)))
      (cutSet M v w0 r s) := by
    refine hcont.comp ((continuous_line v w0).const_smul s).continuousOn fun y hy => ?_
    rw [mem_ball_zero_iff]
    have h2 := (cut_inner h hy).2.2
    have h3 : 0 ≤ r := (mul_nonneg h.1.le (norm_nonneg v)).trans h.2.2.2.1.le
    have h4 : 0 < r := by
      refine lt_of_le_of_lt (mul_nonneg h.1.le (add_nonneg zero_le_one (norm_nonneg w0))) h.2.2.1
    exact h2.trans_lt (by linarith only [h4, hrc])
  have h2 : Continuous fun y : g.X × Fin d → ℝ => y ⬝ᵥ (D.stiffness *ᵥ y) :=
    Continuous.dotProduct continuous_id (Continuous.matrix_mulVec continuous_const continuous_id)
  have h3 : ContinuousOn (fun y : g.X × Fin d → ℝ =>
      ∑ x, Real.log (1 - ‖s • fieldEquiv g.X d (w0 + y) x‖^2)) (cutSet M v w0 r s) := by
    refine continuousOn_finsetSum _ fun x _ => ContinuousOn.log ?_ fun y hy => ?_
    · exact (continuous_const.sub
        (((continuous_field w0 x).const_smul s).norm.pow 2)).continuousOn
    · have h4 := (cut_inner h hy).1 x
      have h5 := norm_nonneg (s • fieldEquiv g.X d (w0 + y) x)
      have h6 : ‖s • fieldEquiv g.X d (w0 + y) x‖^2 < 1 := by nlinarith only [h4, h5, hr4]
      linarith only [h6]
  unfold cutExp
  exact ((((h1.sub continuousOn_const).div_const _).sub (h2.continuousOn.div_const 2)).sub
    continuousOn_const).add (h3.div_const 2)

/-- The logarithm of the area factor to third order. -/
theorem abs_log_area_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1/2) :
    |Real.log (1 - a) / 2 + a/2 + a^2/4| ≤ a^3 := by
  have ha : |a| < 1 := by
    rw [abs_of_nonneg h0]
    linarith only [h1]
  have h := Real.abs_log_sub_add_sum_range_le ha 2
  have h2 : ∑ i ∈ Finset.range 2, a ^ (i + 1) / ((i:ℝ) + 1) = a + a^2/2 := by
    norm_num [Finset.sum_range_succ]
  rw [h2, abs_of_nonneg h0] at h
  have h3 : a ^ (2 + 1) / (1 - a) ≤ 2 * a^3 := by
    rw [div_le_iff₀ (by linarith only [h1])]
    have h5 := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1 - a by linarith only [h1])
      (pow_nonneg h0 3)
    have h6 : a ^ (2 + 1) = a^3 := rfl
    linarith only [h5, h6]
  have h4 : Real.log (1 - a) / 2 + a/2 + a^2/4 = (a + a^2/2 + Real.log (1 - a)) / 2 := by ring
  rw [h4, abs_div, abs_two]
  linarith only [h, h3]

/-- The sum of the area corrections inside the cut. -/
theorem abs_area_sum_le (h : SmallScale M v w0 r s) (hr4 : r ≤ 1/4) {y : g.X × Fin d → ℝ}
    (hy : y ∈ cutSet M v w0 r s) :
    |(∑ x, Real.log (1 - ‖s • fieldEquiv g.X d (w0 + y) x‖^2)) / 2 +
        s^2 * (∑ x, ‖fieldEquiv g.X d (w0 + y) x‖^2) / 2 +
        s^4 * (∑ x, ‖fieldEquiv g.X d (w0 + y) x‖^4) / 4| ≤
      (Fintype.card g.X : ℝ) * fieldW g d w0^6 * s^5 * (1+‖y‖)^7 := by
  have h1 := h.1
  set a := fun x => ‖s • fieldEquiv g.X d (w0 + y) x‖^2 with ha
  have hax (x : g.X) : a x = s^2 * ‖fieldEquiv g.X d (w0 + y) x‖^2 := by
    simp only [ha]
    rw [norm_smul, Real.norm_of_nonneg h1.le, mul_pow]
  have h2 : (∑ x, (Real.log (1 - a x) / 2 + a x/2 + (a x)^2/4)) =
      (∑ x, Real.log (1 - a x)) / 2 +
        s^2 * (∑ x, ‖fieldEquiv g.X d (w0 + y) x‖^2) / 2 +
        s^4 * (∑ x, ‖fieldEquiv g.X d (w0 + y) x‖^4) / 4 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_div, Finset.sum_div, Finset.sum_div]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
    · exact Finset.sum_congr rfl fun x _ => by rw [hax]
    · exact Finset.sum_congr rfl fun x _ => by rw [hax]; ring
  change |(∑ x, Real.log (1 - a x)) / 2 + _ + _| ≤ _
  rw [← h2]
  have h3 (x : g.X) : |Real.log (1 - a x) / 2 + a x/2 + (a x)^2/4| ≤ (a x)^3 := by
    refine abs_log_area_le (sq_nonneg _) ?_
    have h4 := (cut_inner h hy).1 x
    have h5 := norm_nonneg (s • fieldEquiv g.X d (w0 + y) x)
    change ‖s • fieldEquiv g.X d (w0 + y) x‖^2 ≤ 1/2
    nlinarith only [h4, h5, hr4]
  have h4 : (∑ x, (a x)^3) = s^6 * ∑ x, ‖fieldEquiv g.X d (w0 + y) x‖^6 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [hax]; ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => h3 x).trans ?_)
  rw [h4]
  have h6 : s^6 ≤ s^5 := pow_le_pow_of_le_one h1.le h.2.1 (by norm_num)
  refine (mul_le_mul h6 (sum_field_le 6 7 (by norm_num) w0 y) (sum_field_nonneg 6 w0 y)
    (pow_nonneg h1.le _)).trans_eq ?_
  ring

/-- Inside the cut the exponent is the action up to the fifth order. -/
theorem cut_remainder (D : ConditionalData g d)
    (Φ : (g.Y → Amb d) × (g.X × Fin d → ℝ) → ℝ) {CT rT : ℝ} (hCT : 0 ≤ CT)
    (hT : ∀ p, ‖p‖ ≤ rT → |Φ p - Φ 0 - taylorTerm Φ 2 p - taylorTerm Φ 4 p -
      taylorTerm Φ 6 p| ≤ CT * ‖p‖^7)
    (σ : ℝ) (hσ : ∀ y, taylorTerm Φ 2 (v, w0 + y) = (y ⬝ᵥ (D.stiffness *ᵥ y)) / 2 + σ)
    (h : SmallScale M v w0 r s) (hr4 : r ≤ 1/4) (hrT : r ≤ rT/2) {y : g.X × Fin d → ℝ}
    (hy : y ∈ cutSet M v w0 r s) :
    |cutExp D Φ v w0 σ s y - s^2 * act2 Φ v w0 y - s^4 * act4 Φ v w0 y| ≤
      repConst Φ CT v w0 * s^5 * (1+‖y‖)^7 := by
  have h1 := h.1
  have hr0 : 0 < r :=
    lt_of_le_of_lt (mul_nonneg h1.le (add_nonneg zero_le_one (norm_nonneg w0))) h.2.2.1
  have ht : (1:ℝ) ≤ 1+‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  have hTs := hT _ ((cut_inner h hy).2.2.trans (by linarith only [hrT, hr0]))
  rw [taylorTerm_smul, taylorTerm_smul, taylorTerm_smul, hσ] at hTs
  set e1 := (Φ (s • (v, w0 + y)) - Φ 0 -
    s^2 * ((y ⬝ᵥ (D.stiffness *ᵥ y)) / 2 + σ) - s^4 * taylorTerm Φ 4 (v, w0 + y) -
    s^6 * taylorTerm Φ 6 (v, w0 + y)) / s^2 with he1
  have b1 : |e1| ≤ CT * lineN v w0^7 * s^5 * (1+‖y‖)^7 := by
    have h2 : ‖s • ((v, w0 + y) : (g.Y → Amb d) × (g.X × Fin d → ℝ))‖^7 ≤
        s^7 * (lineN v w0^7 * (1+‖y‖)^7) := by
      rw [norm_smul, Real.norm_of_nonneg h1.le, mul_pow, ← mul_pow (lineN v w0)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_line_le v w0 y) 7)
        (pow_nonneg h1.le _)
    rw [he1, abs_div, abs_of_pos (pow_pos h1 2), div_le_iff₀ (pow_pos h1 2)]
    exact (hTs.trans (mul_le_mul_of_nonneg_left h2 hCT)).trans_eq (by ring)
  have b2 := abs_area_sum_le h hr4 hy
  set e2 := (∑ x, Real.log (1 - ‖s • fieldEquiv g.X d (w0 + y) x‖^2)) / 2 +
    s^2 * (∑ x, ‖fieldEquiv g.X d (w0 + y) x‖^2) / 2 +
    s^4 * (∑ x, ‖fieldEquiv g.X d (w0 + y) x‖^4) / 4 with he2
  have hsplit : cutExp D Φ v w0 σ s y - s^2 * act2 Φ v w0 y - s^4 * act4 Φ v w0 y =
      e1 + e2 := by
    have hs0 : s ≠ 0 := h1.ne'
    unfold cutExp act2 act4
    rw [he1, he2]
    field_simp
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
  have h6 := (repConst_parts Φ hCT v w0).2.2.2
  have h7 : 0 ≤ s^5 * (1+‖y‖)^7 :=
    mul_nonneg (pow_nonneg h1.le _) (pow_nonneg (zero_le_one.trans ht) _)
  have h8 := mul_le_mul_of_nonneg_right h6 h7
  refine le_of_eq_of_le (by ring) (h8.trans_eq (by ring))

/-- The integrand in tangent coordinates at the shifted and scaled field. -/
theorem coordTest_eq (D : ConditionalData g d)
    (Φ : (g.Y → Amb d) × (g.X × Fin d → ℝ) → ℝ) {rp : ℝ}
    (hpot : ∀ p, ‖p‖ < rp → Φ p = sphEnergy D (spinV p.1) (rotField (M p.1) p.2))
    (σ : ℝ) (h : SmallScale M v w0 r s) (hr4 : r ≤ 1/4) (hrp : r ≤ rp/2)
    (y : g.X × Fin d → ℝ) :
    coordTest D (Φ 0) (spinV (s • v)) r s (M (s • v)) (s • (w0 + y)) =
      Real.exp (-σ) * (Real.exp (-((y ⬝ᵥ (D.stiffness *ᵥ y)) / 2)) *
        (cutSet M v w0 r s).indicator (fun y => Real.exp (-cutExp D Φ v w0 σ s y)) y) := by
  have hr0 : 0 < r :=
    lt_of_le_of_lt (mul_nonneg h.1.le (add_nonneg zero_le_one (norm_nonneg w0))) h.2.2.1
  have hz (x : g.X) : fieldEquiv g.X d (s • (w0 + y)) x =
      s • fieldEquiv g.X d (w0 + y) x := by
    rw [map_smul]
    rfl
  unfold coordTest
  simp only [hz]
  by_cases hy : y ∈ cutSet M v w0 r s
  · have h6 (x : g.X) : ‖s • fieldEquiv g.X d (w0 + y) x‖ < 1 :=
      ((cut_inner h hy).1 x).trans_lt (by linarith only [hr4])
    rw [ite_eq_left ⟨h6, hy⟩, indicator_of_mem hy]
    have h7 : Φ (s • (v, w0 + y)) =
        sphEnergy D (spinV (s • v)) (rotField (M (s • v)) (s • (w0 + y))) :=
      hpot (s • (v, w0 + y)) ((cut_inner h hy).2.2.trans_lt (by linarith only [hrp, hr0]))
    have h8 : (∏ x, (Real.sqrt (1 - ‖s • fieldEquiv g.X d (w0 + y) x‖^2))⁻¹) =
        Real.exp (-((∑ x, Real.log (1 - ‖s • fieldEquiv g.X d (w0 + y) x‖^2)) / 2)) := by
      rw [Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun x _ => ?_
      have h9 : 0 < 1 - ‖s • fieldEquiv g.X d (w0 + y) x‖^2 := by
        have h10 := h6 x
        have h11 := norm_nonneg (s • fieldEquiv g.X d (w0 + y) x)
        nlinarith only [h10, h11]
      rw [Real.exp_neg, ← Real.log_sqrt h9.le, Real.exp_log (Real.sqrt_pos.mpr h9)]
    rw [← h7, h8, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine congrArg Real.exp ?_
    unfold cutExp
    ring
  · rw [indicator_of_notMem hy, mul_zero, mul_zero]
    exact ite_eq_right fun h => hy h.2

end SigmaModel.RegularJetEstimate
