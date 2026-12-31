module

public import KPZ.Proofs.DiskProblem.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Smooth zero-boundary functions in the disk jet closure

A smooth zero-boundary function vanishes linearly at the boundary. Multiplying
it by smooth cutoffs in the squared radius therefore gives uniformly bounded
gradients on the shrinking boundary layers. This gives convergence in both
parts of the jet, as required for the density argument in the proof of Proposition 5.4.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace KPZ.DiskProblem

public noncomputable section

private instance : IsFiniteMeasure diskVolume :=
  ⟨by simpa [diskVolume] using (isBounded_ball (x := (0 : Plane)) (r := 1)).measure_lt_top⟩

/-- A continuous function is bounded almost everywhere for disk volume. -/
theorem memLp_disk_of_continuous {F : Type*} [NormedAddCommGroup F] {f : Plane → F}
    (hf : Continuous f) (p : ℝ≥0∞) : MemLp f p diskVolume := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Plane) 1).exists_bound_of_continuousOn
    hf.continuousOn
  have ht : MemLp f ⊤ diskVolume := memLp_top_of_bound hf.aestronglyMeasurable C (by
    filter_upwards [ae_restrict_mem (μ := volume) (isOpen_ball (x := (0 : Plane))
      (ε := 1)).measurableSet] with x hx
    exact hC x (ball_subset_closedBall hx))
  exact ht.mono_exponent le_top

/-- The jet of a globally continuously differentiable function, restricted to the disk. -/
def smoothJet (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) : DiskJet :=
  ((memLp_disk_of_continuous hf.continuous 2).toLp f,
    (memLp_disk_of_continuous (continuous_diskGradient hf) 2).toLp (gradient f))

theorem smoothJet_fst (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) :
    ((smoothJet f hf).1 : Plane → ℝ) =ᵐ[diskVolume] f := by
  exact (memLp_disk_of_continuous hf.continuous 2).coeFn_toLp

theorem smoothJet_snd (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) :
    ((smoothJet f hf).2 : Plane → Plane) =ᵐ[diskVolume] gradient f := by
  exact (memLp_disk_of_continuous (continuous_diskGradient hf) 2).coeFn_toLp

private def layerSize (n : ℕ) : ℝ := (n : ℝ) + 3

private def layerParam (n : ℕ) (x : Plane) : ℝ := layerSize n * (1 - ‖x‖ ^ 2) - 1

private def layerCutoff (n : ℕ) (x : Plane) : ℝ := Real.smoothTransition (layerParam n x)

private theorem contDiff_layerParam (n : ℕ) : ContDiff ℝ ∞ (layerParam n) :=
  (contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ))).sub contDiff_const

private theorem contDiff_layerCutoff (n : ℕ) : ContDiff ℝ ∞ (layerCutoff n) :=
  Real.smoothTransition.contDiff.comp (contDiff_layerParam n)

private theorem layerSize_pos (n : ℕ) : 0 < layerSize n := by
  unfold layerSize
  positivity

private theorem layerCutoff_support (n : ℕ) : tsupport (layerCutoff n) ⊆ ball (0 : Plane) 1 := by
  have hs : tsupport (layerCutoff n) ⊆ {x | 0 ≤ layerParam n x} := by
    refine closure_minimal ?_ (isClosed_le continuous_const (contDiff_layerParam n).continuous)
    intro x hx
    by_contra hn
    exact hx (Real.smoothTransition.zero_of_nonpos (not_le.mp hn).le)
  intro x hx
  have hh : 0 ≤ layerParam n x := hs hx
  unfold layerParam at hh
  have hn := layerSize_pos n
  have hp : 0 < 1 - ‖x‖ ^ 2 := by
    by_contra h
    linarith only [hh, mul_nonpos_of_nonneg_of_nonpos hn.le (not_lt.mp h)]
  rw [mem_ball, dist_zero_right]
  nlinarith only [hp, sq_nonneg (‖x‖ - 1), norm_nonneg x]

private theorem gradient_layerCutoff (n : ℕ) (x : Plane) :
    gradient (layerCutoff n) x =
      (-(2 * layerSize n * deriv Real.smoothTransition (layerParam n x))) • x := by
  have hd := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    (layerParam n x)).hasDerivAt
  have hnorm := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hp := (((hnorm.const_sub 1).const_mul (layerSize n)).sub_const 1)
  have hc := hd.comp_hasFDerivAt x hp
  apply (InnerProductSpace.toDual ℝ Plane).injective
  rw [toDual_gradient]
  change fderiv ℝ (Real.smoothTransition ∘ layerParam n) x = _
  rw [hc.fderiv]
  ext y
  simp only [map_smul, smul_apply, smul_eq_mul, neg_apply, add_apply, two_nsmul, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply]
  ring

private theorem smoothTransition_deriv_support {r : ℝ}
    (hr : deriv Real.smoothTransition r ≠ 0) : r ∈ Icc 0 1 := by
  constructor
  · by_contra! h
    have he : Real.smoothTransition =ᶠ[𝓝 r] fun _ => 0 :=
      (show ∀ᶠ t in 𝓝 r, t < 0 from Iio_mem_nhds h).mono fun _ hz => Real.smoothTransition.zero_of_nonpos hz.le
    exact hr (by rw [he.deriv_eq, deriv_const])
  · by_contra! h
    have he : Real.smoothTransition =ᶠ[𝓝 r] fun _ => 1 :=
      (show ∀ᶠ t in 𝓝 r, 1 < t from Ioi_mem_nhds h).mono fun _ hz => Real.smoothTransition.one_of_one_le hz.le
    exact hr (by rw [he.deriv_eq, deriv_const])

private theorem exists_bound_smoothTransition_deriv :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, ‖deriv Real.smoothTransition t‖ ≤ B := by
  have hc := (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : deriv Real.smoothTransition t = 0
  · simpa only [ht, norm_zero] using le_max_right B 0
  · exact (hB t (smoothTransition_deriv_support ht)).trans (le_max_left _ _)

private theorem exists_boundary_bound {f : Plane → ℝ} (hf : ContDiff ℝ 1 f)
    (hb : ∀ x : Plane, ‖x‖ = 1 → f x = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Plane, ‖x‖ ≤ 1 → ‖f x‖ ≤ M * (1 - ‖x‖ ^ 2) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Plane) 1).exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  let M := max C 0
  have hM : 0 ≤ M := le_max_right _ _
  refine ⟨M, hM, fun x hx => ?_⟩
  have hex : ∃ y : Plane, ‖y‖ = 1 ∧ x = ‖x‖ • y := by
    by_cases hz : x = 0
    · refine ⟨EuclideanSpace.single 0 1, ?_, ?_⟩
      · simp
      · simp [hz]
    · refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
      · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
  obtain ⟨y, hy, he⟩ := hex
  have he' : ‖x - y‖ = 1 - ‖x‖ := by
    have h : x - y = (‖x‖ - 1) • y := by rw [sub_smul, one_smul, ← he]
    rw [h, norm_smul, hy, mul_one, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hx), neg_sub]
  have hle := (convex_closedBall (0 : Plane) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable one_ne_zero z) (fun z hz => (hC z hz).trans (le_max_left C 0))
    (show y ∈ closedBall 0 1 by simp [mem_closedBall, dist_zero_right, hy])
    (show x ∈ closedBall 0 1 by simpa [mem_closedBall, dist_zero_right] using hx)
  rw [hb y hy, sub_zero, he'] at hle
  apply hle.trans
  apply mul_le_mul_of_nonneg_left _ hM
  nlinarith only [mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hx)]

private def truncate (f : Plane → ℝ) (n : ℕ) (x : Plane) : ℝ :=
  layerCutoff n x * f x

private theorem truncate_mem {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    truncate f n ∈ smoothDiskVariations := by
  refine ⟨(contDiff_layerCutoff n).mul hf, ?_⟩
  have hs : Function.support (truncate f n) ⊆ Function.support (layerCutoff n) := by
    intro x hx hz
    exact hx (by simp only [truncate, hz, zero_mul])
  exact (closure_mono hs).trans (layerCutoff_support n)

private theorem truncate_eventually_eq {f : Plane → ℝ} {x : Plane} (hx : ‖x‖ < 1) :
    ∀ᶠ n in atTop, truncate f n =ᶠ[𝓝 x] f := by
  have hr : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (1 - ‖x‖ ^ 2))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : 2 / (1 - ‖x‖ ^ 2) < layerSize n := by
    unfold layerSize
    exact hN.trans_le (by exact_mod_cast hn.trans (Nat.le_add_right n 3))
  have hp : 1 < layerParam n x := by
    have h := (div_lt_iff₀ hr).mp hn'
    unfold layerParam
    linarith only [h]
  have hh : ∀ᶠ y in 𝓝 x, 1 < layerParam n y :=
    (contDiff_layerParam n).continuous.continuousAt (Ioi_mem_nhds hp)
  filter_upwards [hh] with y hy
  rw [truncate, layerCutoff, Real.smoothTransition.one_of_one_le hy.le, one_mul]

private theorem truncate_gradient_bound {f : Plane → ℝ} (hf : ContDiff ℝ 1 f)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hval : ∀ x : Plane, ‖x‖ ≤ 1 → ‖f x‖ ≤ M * (1 - ‖x‖ ^ 2))
    (hder : ∀ r, ‖deriv Real.smoothTransition r‖ ≤ B)
    (n : ℕ) (x : Plane) (hx : ‖x‖ ≤ 1) :
    ‖gradient (truncate f n) x - gradient f x‖ ≤ ‖gradient f x‖ + 4 * M * B := by
  have hk := contDiff_infty.mp (contDiff_layerCutoff n) 1
  have he := diskGradient_mul (hk.differentiable one_ne_zero x)
    (hf.differentiable one_ne_zero x)
  unfold truncate
  rw [he]
  have he' : layerCutoff n x • gradient f x + f x • gradient (layerCutoff n) x -
      gradient f x = (layerCutoff n x - 1) • gradient f x +
        f x • gradient (layerCutoff n) x := by rw [sub_smul, one_smul]; abel
  rw [he']
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos]
    · exact mul_le_of_le_one_left (norm_nonneg _) (by
        have := Real.smoothTransition.nonneg (layerParam n x)
        unfold layerCutoff
        linarith)
    · exact sub_nonpos.mpr (Real.smoothTransition.le_one _)
  · rw [gradient_layerCutoff, norm_smul, norm_smul, norm_neg, norm_mul, norm_mul,
      Real.norm_of_nonneg (layerSize_pos n).le, Real.norm_of_nonneg zero_le_two]
    by_cases hz : deriv Real.smoothTransition (layerParam n x) = 0
    · simp only [hz, norm_zero, mul_zero, zero_mul]
      positivity
    · have hp := (smoothTransition_deriv_support hz).2
      have hks : layerSize n * (1 - ‖x‖ ^ 2) ≤ 2 := by
        unfold layerParam at hp
        linarith only [hp]
      have hnon : 0 ≤ 1 - ‖x‖ ^ 2 :=
        sub_nonneg.mpr (pow_le_one₀ (norm_nonneg x) hx)
      have hd' := hder (layerParam n x)
      calc
        ‖f x‖ * (2 * layerSize n * ‖deriv Real.smoothTransition (layerParam n x)‖ * ‖x‖)
            ≤ (M * (1 - ‖x‖ ^ 2)) * (2 * layerSize n * B * 1) := by
          have hk₀ := (layerSize_pos n).le
          have hd₀ := norm_nonneg (deriv Real.smoothTransition (layerParam n x))
          have h₂ : 0 ≤ 2 * layerSize n := mul_nonneg zero_le_two hk₀
          exact mul_le_mul (hval x hx)
            (mul_le_mul (mul_le_mul_of_nonneg_left hd' h₂) hx (norm_nonneg _)
              (mul_nonneg h₂ hB)) (mul_nonneg (mul_nonneg h₂ hd₀) (norm_nonneg _))
            (mul_nonneg hM hnon)
        _ = 2 * M * B * (layerSize n * (1 - ‖x‖ ^ 2)) := by ring
        _ ≤ 4 * M * B := by
          nlinarith only [mul_le_mul_of_nonneg_left hks (show 0 ≤ 2 * M * B by positivity)]

private theorem tendsto_toLp_disk {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : ℕ → Plane → F} {g : Plane → F}
    (hf : ∀ n, Continuous (f n)) (hg : Continuous g) {C : ℝ}
    (hb : ∀ n, ∀ x : Plane, ‖x‖ < 1 → ‖f n x - g x‖ ≤ C)
    (he : ∀ x : Plane, ‖x‖ < 1 → ∀ᶠ n in atTop, f n x = g x) :
    Tendsto (fun n => (memLp_disk_of_continuous (hf n) 2).toLp (f n)) atTop
      (𝓝 ((memLp_disk_of_continuous hg 2).toLp g)) := by
  let q (n : ℕ) := (memLp_disk_of_continuous (hf n) 2).toLp (f n)
  let q₀ := (memLp_disk_of_continuous hg 2).toLp g
  have hsq (n : ℕ) : ‖q n - q₀‖ ^ 2 = ∫ x, ‖f n x - g x‖ ^ 2 ∂diskVolume := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (q n) q₀,
      (memLp_disk_of_continuous (hf n) 2).coeFn_toLp,
      (memLp_disk_of_continuous hg 2).coeFn_toLp] with x h₁ h₂ h₃
    change (q n : Plane → F) x = f n x at h₂
    change (q₀ : Plane → F) x = g x at h₃
    simp only [h₁, Pi.sub_apply, h₂, h₃, real_inner_self_eq_norm_sq]
  have hlim : Tendsto (fun n => ∫ x, ‖f n x - g x‖ ^ 2 ∂diskVolume) atTop (𝓝 0) := by
    rw [← integral_zero (μ := diskVolume) (G := ℝ)]
    apply tendsto_integral_of_dominated_convergence (fun _ => C ^ 2)
    · intro n
      exact (((hf n).sub hg).norm.pow 2).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      filter_upwards [ae_restrict_mem (μ := volume)
        (isOpen_ball (x := (0 : Plane)) (ε := 1)).measurableSet] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb n x (by simpa [mem_ball, dist_zero_right] using hx)) 2
    · filter_upwards [ae_restrict_mem (μ := volume)
        (isOpen_ball (x := (0 : Plane)) (ε := 1)).measurableSet] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [he x (by simpa [mem_ball, dist_zero_right] using hx)] with n hn
      simp only [hn, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hs : Tendsto (fun n => ‖q n - q₀‖ ^ 2) atTop (𝓝 0) := by
    simpa only [hsq] using hlim
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  rw [Real.sqrt_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  change Tendsto (fun n => ‖q n - q₀‖) atTop (𝓝 0)
  exact ht.congr (fun n => Real.sqrt_sq (norm_nonneg (q n - q₀)))

/-- The jet of a smooth function vanishing on the unit circle is a limit of smooth disk jets. -/
theorem smoothJet_mem_closure {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hb : ∀ x : Plane, ‖x‖ = 1 → f x = 0) :
    smoothJet f ((contDiff_infty.mp hf) 1) ∈ closure smoothDiskJets := by
  have hf₁ := (contDiff_infty.mp hf) 1
  obtain ⟨M, hM, hval⟩ := exists_boundary_bound hf₁ hb
  obtain ⟨B, hB, hder⟩ := exists_bound_smoothTransition_deriv
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Plane) 1).exists_bound_of_continuousOn
    (continuous_diskGradient hf₁).continuousOn
  have hsn (n : ℕ) : ContDiff ℝ 1 (truncate f n) :=
    (contDiff_infty.mp (truncate_mem hf n).1) 1
  let q (n : ℕ) := smoothJet (truncate f n) (hsn n)
  have hq (n : ℕ) : q n ∈ smoothDiskJets :=
    ⟨truncate f n, truncate_mem hf n, smoothJet_fst _ _, smoothJet_snd _ _⟩
  have hv : Tendsto (fun n => (q n).1) atTop (𝓝 (smoothJet f hf₁).1) := by
    apply tendsto_toLp_disk (C := M) (fun n => (hsn n).continuous) hf₁.continuous
    · intro n x hx
      have he : truncate f n x - f x = (layerCutoff n x - 1) * f x := by unfold truncate; ring
      have hb₁ : layerCutoff n x ≤ 1 := Real.smoothTransition.le_one _
      rw [he, norm_mul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hb₁)]
      have hn : -(layerCutoff n x - 1) ≤ 1 := by
        have := Real.smoothTransition.nonneg (layerParam n x)
        unfold layerCutoff
        linarith
      exact (mul_le_of_le_one_left (norm_nonneg _) hn).trans ((hval x hx.le).trans (by
        nlinarith only [mul_nonneg hM (sq_nonneg ‖x‖)]))
    · intro x hx
      filter_upwards [truncate_eventually_eq (f := f) hx] with n hn
      exact hn.eq_of_nhds
  have hg : Tendsto (fun n => (q n).2) atTop (𝓝 (smoothJet f hf₁).2) := by
    apply tendsto_toLp_disk (C := max C 0 + 4 * M * B)
      (fun n => continuous_diskGradient (hsn n)) (continuous_diskGradient hf₁)
    · intro n x hx
      exact (truncate_gradient_bound hf₁ hM hB hval hder n x hx.le).trans
        (add_le_add_left ((hC x (by simpa [mem_closedBall, dist_zero_right] using hx.le)).trans
          (le_max_left C 0)) _)
    · intro x hx
      filter_upwards [truncate_eventually_eq (f := f) hx] with n hn
      exact hn.gradient_eq
  exact mem_closure_of_tendsto (hv.prodMk_nhds hg) (Eventually.of_forall hq)

end

end KPZ.DiskProblem
