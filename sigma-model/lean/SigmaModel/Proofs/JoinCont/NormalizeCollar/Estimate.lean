module

public import SigmaModel.Proofs.JoinCont.NormalizeCollar.Field
public import SigmaModel.Proofs.JoinCont.NormalizeCollar.PolarEnergy

/-! # The energy of the normalized strip (C2, P2:L4217–4219) -/

public section

open Set MeasureTheory Filter
open scoped Topology Interval

namespace SigmaModel.JoinContNormalizeCollar

noncomputable section

variable {R ρ s ε M t : ℝ} {w : JoinContField} {c : Sph 3}

private def polarRaw (ρ s : ℝ) (w : JoinContField) (c : Sph 3) (t u θ : ℝ) : Amb 3 :=
  w (joinPolar ρ θ) + (t * beta ((u - ρ) / s)) • ((c : Amb 3) - w (joinPolar ρ θ))

private theorem polarRaw_norm (h : CollarData R ρ s ε w c) (ht : t ∈ Icc 0 1)
    {u : ℝ} (hu : u ∈ Icc (ρ - s) (ρ + s)) (θ : ℝ) :
    1 / 2 < ‖polarRaw ρ s w c t u θ‖ := by
  rw [polarRaw, ← raw_on_polar_strip h hu]
  exact raw_norm h ht (h.polar_mem_region hu.2 θ)

private theorem norm_deriv_normalized {f : ℝ → Amb 3} {x : ℝ} {a : Amb 3}
    (h : HasDerivAt f a x) (hn : 1 / 2 < ‖f x‖) :
    ‖deriv (fun y => NormedSpace.normalize (f y)) x‖ ≤ 4 * ‖a‖ := by
  have hn' : f x ≠ 0 := norm_pos_iff.mp (by linarith)
  have hd : DifferentiableAt ℝ (NormedSpace.normalize (V := Amb 3)) (f x) :=
    (CompactMinimumTools.hat_contDiffAt hn').differentiableAt (by simp)
  change ‖deriv (NormedSpace.normalize ∘ f) x‖ ≤ _
  rw [(hd.hasFDerivAt.comp_hasDerivAt x h).deriv]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (norm_fderiv_normalize_le (r := 1 / 2) (by norm_num) hn).trans (by norm_num)

private theorem angular_bound (h : CollarData R ρ s ε w c) (ht : t ∈ Icc 0 1)
    {u : ℝ} (hu : u ∈ Icc (ρ - s) (ρ + s)) (θ : ℝ) :
    ‖joinAngularDeriv (path R ρ s w c t) u θ‖ ≤ 4 * ‖joinAngularDeriv w ρ θ‖ := by
  let k := t * beta ((u - ρ) / s)
  have hk : k ∈ Icc 0 1 := by
    have hβ := beta_mem ((u - ρ) / s)
    exact ⟨mul_nonneg ht.1 hβ.1,
      (mul_le_mul_of_nonneg_right ht.2 hβ.1).trans (by simpa using hβ.2)⟩
  have hm := h.polar_mem_region (by linarith [h.width] : ρ ≤ ρ + s) θ
  have hf : HasDerivAt (fun a => w (joinPolar ρ a)) (joinAngularDeriv w ρ θ) θ :=
    (((h.regular.1.contDiffAt (Metric.isOpen_ball.mem_nhds hm)).comp θ
      (JoinContMean.polar_cont ρ).contDiffAt).differentiableAt (by norm_num)).hasDerivAt
  have hd : HasDerivAt (polarRaw ρ s w c t u) ((1 - k) • joinAngularDeriv w ρ θ) θ := by
    convert hf.add ((hasDerivAt_const θ (c : Amb 3)).sub hf |>.const_smul k) using 1
    · rfl
    · rw [zero_sub, smul_neg, sub_smul, one_smul, sub_eq_add_neg]
  change ‖deriv (fun a => path R ρ s w c t (joinPolar u a)) θ‖ ≤ _
  simp only [path_on_polar_strip h hu t]
  change ‖deriv (fun a => NormedSpace.normalize (polarRaw ρ s w c t u a)) θ‖ ≤ _
  refine (norm_deriv_normalized hd (polarRaw_norm h ht hu θ)).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hk.2)]
  exact mul_le_mul_of_nonneg_left (by
    simpa using mul_le_mul_of_nonneg_right (sub_le_self 1 hk.1)
      (norm_nonneg (joinAngularDeriv w ρ θ))) (by norm_num)

private theorem radial_bound (h : CollarData R ρ s ε w c) (ht : t ∈ Icc 0 1)
    (hM : ∀ y, |deriv beta y| ≤ M)
    {u : ℝ} (hu : u ∈ Ioo (ρ - s) (ρ + s)) (θ : ℝ) :
    ‖joinRadialDeriv (path R ρ s w c t) u θ‖ ≤ 12 * M * ε / s := by
  let d := deriv beta ((u - ρ) / s)
  have hd : HasDerivAt (fun v => polarRaw ρ s w c t v θ)
      ((t * (d / s)) • ((c : Amb 3) - w (joinPolar ρ θ))) u := by
    have hβ := (beta_smooth.differentiable (by norm_num) ((u - ρ) / s)).hasDerivAt
    have hf := hβ.scomp u (((hasDerivAt_id u).sub_const ρ).div_const s)
    have hg : HasDerivAt (fun v => t * beta ((v - ρ) / s)) (t * (d / s)) u := by
      simpa only [Function.comp_apply, id_eq, smul_eq_mul, div_eq_mul_inv, one_mul, d,
        mul_comm s⁻¹] using hf.const_mul t
    exact (hg.smul_const _).const_add _
  have he : (fun v => path R ρ s w c t (joinPolar v θ)) =ᶠ[𝓝 u]
      fun v => NormedSpace.normalize (polarRaw ρ s w c t v θ) :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hu) fun _ hv =>
      path_on_polar_strip h ⟨hv.1.le, hv.2.le⟩ t θ
  unfold joinRadialDeriv
  rw [he.deriv_eq]
  refine (norm_deriv_normalized hd (polarRaw_norm h ht ⟨hu.1.le, hu.2.le⟩ θ)).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_nonneg ht.1, abs_of_pos h.width, norm_sub_rev]
  calc
    _ ≤ 4 * ((1 * (M / s)) * (3 * ε)) := by
      have hdM : |d| ≤ M := hM _
      have hm := (abs_nonneg d).trans hdM
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul ht.2 (div_le_div_of_nonneg_right hdM h.width.le)
          (div_nonneg (abs_nonneg _) h.width.le) zero_le_one)
          (h.trace_bound θ) (norm_nonneg _) (mul_nonneg zero_le_one (div_nonneg hm h.width.le)))
        (by norm_num)
    _ = _ := by ring

private def polarDensity (p : JoinContField) (u θ : ℝ) : ℝ :=
  ‖joinRadialDeriv p u θ‖ ^ 2 + ‖joinAngularDeriv p u θ‖ ^ 2

private def traceMajorant (w : JoinContField) (ρ k θ : ℝ) : ℝ :=
  k ^ 2 + 16 * ‖joinAngularDeriv w ρ θ‖ ^ 2

private theorem polarDensity_slice_continuous {b u : ℝ} {p : JoinContField}
    (hb : Real.exp b < R + 2) (hp : JoinContRegular R p) (hu : u ≤ b) :
    Continuous (polarDensity p u) := by
  have hF : Continuous (fun p' : ℝ × ℝ => polarDensity p (min p'.1 b) p'.2) :=
    continuous_polar_integrand hb hp.1
  have hc := hF.comp (Continuous.prodMk_right (Y := ℝ) u)
  change Continuous (fun θ : ℝ => polarDensity p (min u b) θ) at hc
  rwa [min_eq_left hu] at hc

private theorem polarDensity_intervalIntegrable {a b : ℝ} {p : JoinContField}
    (hab : a ≤ b) (hb : Real.exp b < R + 2) (hp : JoinContRegular R p) :
    IntervalIntegrable (fun u => ∫ θ in (0 : ℝ)..(2 * Real.pi), polarDensity p u θ)
      volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  have hF : Continuous (Function.uncurry fun u θ => polarDensity p (min u b) θ) :=
    continuous_polar_integrand hb hp.1
  have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hF 0 (2 * Real.pi)
  refine hc.continuousOn.congr ?_
  intro u hu
  simp only [min_eq_left hu.2]

private theorem traceMajorant_integral {k : ℝ} (hρ : Real.exp ρ < R + 2)
    (hw : JoinContRegular R w) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), traceMajorant w ρ k θ) =
      2 * Real.pi * k ^ 2 + 16 * joinTraceEnergy w ρ := by
  have hg : Continuous (fun θ => 16 * ‖joinAngularDeriv w ρ θ‖ ^ 2) :=
    continuous_const.mul ((JoinContMean.angular_cont hρ hw).norm.pow 2)
  simp only [traceMajorant]
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul]
  rfl

private theorem slice_energy_bound (h : CollarData R ρ s ε w c)
    (hβ : ∀ y, |deriv beta y| ≤ M) (ht : t ∈ Icc 0 1) {u : ℝ}
    (hu : u ∈ Ioo (ρ - s) (ρ + s)) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), polarDensity (path R ρ s w c t) u θ) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), traceMajorant w ρ (12 * M * ε / s) θ := by
  let p := path R ρ s w c t
  have hb : Real.exp (ρ + s) < R + 2 := by
    linarith [(Real.exp_le_exp.mpr (by linarith [h.width]) :
      Real.exp (ρ + s) ≤ Real.exp (ρ + 4 * s)), h.room]
  have hρ : Real.exp ρ < R + 2 := by
    exact (Real.exp_le_exp.mpr (by linarith [h.width] : ρ ≤ ρ + s)).trans_lt hb
  have hg : Continuous (traceMajorant w ρ (12 * M * ε / s)) :=
    continuous_const.add
      (continuous_const.mul ((JoinContMean.angular_cont hρ h.regular).norm.pow 2))
  refine intervalIntegral.integral_mono_on (by positivity)
    ((polarDensity_slice_continuous hb (path_regular h ht) hu.2.le).intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) fun θ _ => ?_
  have hr := radial_bound h ht hβ hu θ
  have ha := angular_bound h ht ⟨hu.1.le, hu.2.le⟩ θ
  calc
    polarDensity p u θ ≤ (12 * M * ε / s) ^ 2 + (4 * ‖joinAngularDeriv w ρ θ‖) ^ 2 :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) hr 2)
        (pow_le_pow_left₀ (norm_nonneg _) ha 2)
    _ = _ := by unfold traceMajorant; ring

/-- Energy of the strip in polar coordinates, using the trace energy from its middle circle. -/
theorem strip_energy (h : CollarData R ρ s ε w c)
    (hβ : ∀ y, |deriv beta y| ≤ M) {B : ℝ}
    (htrace : joinTraceEnergy w ρ ≤ 256 * B) (ht : t ∈ Icc 0 1) :
    joinContEnergy (path R ρ s w c t) (joinContAnnulus (Real.exp (ρ - s)) (Real.exp (ρ + s))) ≤
      4096 * (s * B) + (2 * Real.pi * (12 * M) ^ 2) * (ε ^ 2 / s) := by
  let p := path R ρ s w c t
  let a := ρ - s
  let b := ρ + s
  let k := 12 * M * ε / s
  have hab : a ≤ b := by dsimp [a, b]; linarith [h.width]
  have hb : Real.exp b ≤ R :=
    (Real.exp_le_exp.mpr (by dsimp [b]; linarith [h.width])).trans h.room.le
  have hb' : Real.exp b < R + 2 := by linarith
  have hρ : Real.exp ρ < R + 2 :=
    (Real.exp_le_exp.mpr (by dsimp [b]; linarith [h.width])).trans_lt hb'
  have hFi := polarDensity_intervalIntegrable hab hb' (path_regular h ht)
  have hI := intervalIntegral.integral_mono_on_of_le_Ioo hab hFi
    (continuous_const.intervalIntegrable _ _) (fun _ hu => slice_energy_bound h hβ ht hu)
  rw [polar_energy_eq hab hb' ((path_regular h ht).1.of_le (by norm_num))]
  change (∫ u in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi), polarDensity p u θ) / 2 ≤ _
  refine (div_le_div_of_nonneg_right hI (by norm_num)).trans ?_
  rw [intervalIntegral.integral_const, traceMajorant_integral hρ h.regular, smul_eq_mul]
  have he : b - a = 2 * s := by dsimp [a, b]; ring
  change (b - a) * (2 * Real.pi * k ^ 2 + 16 * joinTraceEnergy w ρ) / 2 ≤ _
  rw [he, show 2 * s * (2 * Real.pi * k ^ 2 + 16 * joinTraceEnergy w ρ) / 2 =
    s * (2 * Real.pi * k ^ 2) + s * 16 * joinTraceEnergy w ρ by ring]
  refine (add_le_add ?_ ?_).trans_eq (add_comm _ _)
  · apply le_of_eq
    dsimp [k]
    field_simp [h.width.ne']
  · calc
      _ ≤ s * 16 * (256 * B) := mul_le_mul_of_nonneg_left htrace (by positivity [h.width])
      _ = _ := by ring

end

end SigmaModel.JoinContNormalizeCollar
