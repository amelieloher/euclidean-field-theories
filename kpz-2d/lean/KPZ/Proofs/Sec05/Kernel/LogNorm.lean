module

public import KPZ.Proofs.Sec05.Kernel.BridgeEquation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Logarithmic Gaussian norm of the bridge ratio

The uniform spatial bounds justify differentiating the squared Gaussian norm on
the open time interval. The integrable envelope for differentiation is affine in
the norm of the Gaussian configuration. Gaussian integration by parts gives
Step 1 of the proof of Proposition 5.6.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff Topology

namespace KPZ.Kernel

@[expose] public noncomputable def gaussianMass {n : ℕ} (f : (Fin n → Plane) → ℝ) : ℝ :=
  ∫ y, f y ^ 2 ∂stdGaussianConfig n

@[expose] public noncomputable def logGaussianNorm {n : ℕ} (f : (Fin n → Plane) → ℝ) : ℝ :=
  Real.log (gaussianMass f) / 2

public theorem integrable_gaussian_of_bound {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : Continuous f) {B : ℝ} (hb : ∀ y, ‖f y‖ ≤ B) :
    Integrable f (stdGaussianConfig n) := by
  let : IsProbabilityMeasure (stdGaussianConfig n) := stdGaussianConfig_probability n
  exact Integrable.mono' (integrable_const B) hf.aestronglyMeasurable (ae_of_all _ hb)

public theorem gaussianMass_one_le {n : ℕ} {f : (Fin n → Plane) → ℝ} (hf : Continuous f)
    {B : ℝ} (hb : ∀ y, ‖f y‖ ≤ B) (h₁ : ∀ y, 1 ≤ f y) :
    1 ≤ gaussianMass f := by
  let : IsProbabilityMeasure (stdGaussianConfig n) := stdGaussianConfig_probability n
  have hi : Integrable (fun y => f y ^ 2) (stdGaussianConfig n) := by
    apply integrable_gaussian_of_bound (hf.pow 2) (B := B ^ 2)
    intro y
    change ‖f y ^ 2‖ ≤ _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb y) 2
  calc
    1 = ∫ _y, (1 : ℝ) ∂stdGaussianConfig n := by simp
    _ ≤ _ := integral_mono (integrable_const _) hi (fun y => by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one (h₁ y) 2)

public theorem logGaussianNorm_const (n : ℕ) (c : ℝ) :
    logGaussianNorm (fun _ : Fin n → Plane => c) = Real.log c := by
  let : IsProbabilityMeasure (stdGaussianConfig n) := stdGaussianConfig_probability n
  simp only [logGaussianNorm, gaussianMass, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
    Real.log_pow, Nat.cast_ofNat]
  ring

public theorem continuousOn_logGaussianNorm {n : ℕ} {g : ℝ → (Fin n → Plane) → ℝ}
    {T B₀ : ℝ} (hc : ∀ y, ContinuousOn (fun s => g s y) (Icc 0 T))
    (hf : ∀ s ∈ Icc 0 T, Continuous (g s)) (hb : ∀ s ∈ Icc 0 T, ∀ y, ‖g s y‖ ≤ B₀)
    (h₁ : ∀ s ∈ Icc 0 T, ∀ y, 1 ≤ g s y) :
    ContinuousOn (fun s => logGaussianNorm (g s)) (Icc 0 T) := by
  let : IsProbabilityMeasure (stdGaussianConfig n) := stdGaussianConfig_probability n
  have hmass : ContinuousOn (fun s => gaussianMass (g s)) (Icc 0 T) := by
    intro s hs
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => B₀ ^ 2)
    · filter_upwards [self_mem_nhdsWithin (s := Icc 0 T) (a := s)] with t ht
      exact ((hf t ht).pow 2).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin (s := Icc 0 T) (a := s)] with t ht
      exact ae_of_all _ fun y => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb t ht y) 2
    · exact integrable_const _
    · exact ae_of_all _ fun y => ((hc y).continuousWithinAt hs).tendsto.pow 2
  exact (hmass.log (fun s hs =>
    (zero_lt_one.trans_le (gaussianMass_one_le (hf s hs) (hb s hs) (h₁ s hs))).ne')).div_const _

private theorem norm_particleLaplacian_le {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : ContDiff ℝ 2 f) {B : ℝ} (hB : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ B)
    (y : Fin n → Plane) : ‖particleLaplacian f y‖ ≤ (n : ℝ) * (2 * B) := by
  unfold particleLaplacian
  simp_rw [particle_laplacian_eq hf]
  apply (norm_sum_le _ _).trans
  have hb (i : Fin n) (j : Fin 2) :
      ‖iteratedFDeriv ℝ 2 f y ![particleAxis i j, particleAxis i j]‖ ≤ B := by
    have hg := (iteratedFDeriv ℝ 2 f y).le_opNorm ![particleAxis i j, particleAxis i j]
    exact (by simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_particleAxis, mul_one] using hg : _ ≤ ‖iteratedFDeriv ℝ 2 f y‖).trans (hB y)
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin 2, B := Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hb i j)
    _ = _ := by simp [nsmul_eq_mul]

private theorem continuous_particleLaplacian {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (particleLaplacian f) := by
  unfold particleLaplacian
  simp_rw [particle_laplacian_eq hf]
  refine continuous_finsetSum _ (fun i _ => continuous_finsetSum _ fun j _ => ?_)
  exact continuous_eval.comp (hf.continuous_iteratedFDeriv (m := 2) le_rfl |>.prodMk
    (continuous_const (y := ![particleAxis i j, particleAxis i j])))

private theorem hasDerivAt_gaussianMass {n : ℕ}
    (g V : ℝ → (Fin n → Plane) → ℝ) {r : ℝ → ℝ} {a b s : ℝ} (hs : s ∈ Ioo a b)
    (hrc : Continuous r) (hr : ∀ t ∈ Ioo a b, 0 < r t) {B₀ B₁ B₂ K : ℝ}
    (gC : ∀ t ∈ Ioo a b, ContDiff ℝ 2 (g t))
    (g₀ : ∀ t ∈ Ioo a b, ∀ y, ‖g t y‖ ≤ B₀)
    (g₁ : ∀ t ∈ Ioo a b, ∀ y, ‖fderiv ℝ (g t) y‖ ≤ B₁)
    (g₂ : ∀ t ∈ Ioo a b, ∀ y, ‖iteratedFDeriv ℝ 2 (g t) y‖ ≤ B₂)
    (Vc : ∀ t ∈ Ioo a b, Continuous (V t)) (Vb : ∀ t ∈ Ioo a b, ∀ y, ‖V t y‖ ≤ K)
    (hEq : ∀ t ∈ Ioo a b, ∀ y, HasDerivAt (fun τ => g τ y)
      ((particleLaplacian (g t) y - fderiv ℝ (g t) y y) / (2 * r t ^ 2) + V t y * g t y) t) :
    HasDerivAt (fun τ => gaussianMass (g τ))
      ((∫ y, (2 * r s ^ 2 * V s y * g s y ^ 2 - ∑ i, ‖particleGradient (g s) y i‖ ^ 2)
        ∂stdGaussianConfig n) / r s ^ 2) s := by
  let μ := stdGaussianConfig n
  let : IsProbabilityMeasure μ := stdGaussianConfig_probability n
  let F (t : ℝ) (y : Fin n → Plane) := g t y ^ 2
  let D (t : ℝ) (y : Fin n → Plane) :=
    (particleLaplacian (g t) y - fderiv ℝ (g t) y y) / (2 * r t ^ 2) + V t y * g t y
  let F' (t : ℝ) (y : Fin n → Plane) := 2 * g t y * D t y
  let m := r s / 2
  have hm : 0 < m := half_pos (hr s hs)
  let J := Ioo a b ∩ r ⁻¹' Ioi m
  have hJ : J ∈ 𝓝 s := inter_mem (Ioo_mem_nhds hs.1 hs.2)
    (hrc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self (hr s hs))))
  have h₀ : 0 ≤ B₀ := (norm_nonneg _).trans (g₀ s hs 0)
  have h₁ : 0 ≤ B₁ := (norm_nonneg _).trans (g₁ s hs 0)
  have h₂ : 0 ≤ B₂ := (norm_nonneg _).trans (g₂ s hs 0)
  have hK : 0 ≤ K := (norm_nonneg _).trans (Vb s hs 0)
  have hc' (t : ℝ) (ht : t ∈ Ioo a b) : Continuous (F' t) := by
    have hD : Continuous (D t) := by
      apply Continuous.add _ ((Vc t ht).mul (gC t ht).continuous)
      exact ((continuous_particleLaplacian (gC t ht)).sub
        (((gC t ht).continuous_fderiv (by norm_num)).clm_apply continuous_id)).div_const _
    exact (continuous_const.mul (gC t ht).continuous).mul hD
  have hFb (y : Fin n → Plane) (t : ℝ) (ht : t ∈ J) :
      ‖F' t y‖ ≤ 2 * B₀ * (((n : ℝ) * (2 * B₂) + B₁ * ‖y‖) / (2 * m ^ 2) + K * B₀) := by
    have htI : t ∈ Ioo a b := ht.1
    have hrt : 0 < r t := hr t htI
    have hrt' : m < r t := ht.2
    have hD : ‖D t y‖ ≤ ((n : ℝ) * (2 * B₂) + B₁ * ‖y‖) / (2 * m ^ 2) + K * B₀ := by
      apply (norm_add_le _ _).trans
      rw [norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * r t ^ 2), norm_mul]
      refine add_le_add ?_ (mul_le_mul (Vb t htI y) (g₀ t htI y) (norm_nonneg _) hK)
      have hdL := (norm_sub_le _ _).trans (add_le_add (norm_particleLaplacian_le (gC t htI) (g₂ t htI) y)
        (((fderiv ℝ (g t) y).le_opNorm y).trans
          (mul_le_mul_of_nonneg_right (g₁ t htI y) (norm_nonneg _))))
      exact div_le_div₀ (by positivity) hdL (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hrt'.le 2) (by norm_num))
    unfold F'
    simp only [norm_mul, Real.norm_ofNat]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (g₀ t htI y) (by norm_num)) hD
      (norm_nonneg _) (by positivity)
  have hbound : Integrable (fun y : Fin n → Plane =>
      2 * B₀ * (((n : ℝ) * (2 * B₂) + B₁ * ‖y‖) / (2 * m ^ 2) + K * B₀)) μ :=
    (((integrable_const _).add ((integrable_config_norm n).const_mul B₁)).div_const _
      |>.add (integrable_const _)).const_mul _
  have hF : Integrable (F s) μ := integrable_gaussian_of_bound ((gC s hs).continuous.pow 2)
    (fun y => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (g₀ s hs y) 2)
  have hda (t : ℝ) (ht : t ∈ J) (y : Fin n → Plane) : HasDerivAt (fun τ => F τ y) (F' t y) t := by
    convert (hEq t ht.1 y).pow 2 using 1
    simp only [F', D, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hFmeas : ∀ᶠ t in 𝓝 s, AEStronglyMeasurable (F t) μ := by
    filter_upwards [hJ] with t ht
    exact ((gC t ht.1).continuous.pow 2).aestronglyMeasurable
  have htend := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hJ
    hFmeas hF (hc' s hs).aestronglyMeasurable (ae_of_all _ hFb) hbound
    (ae_of_all _ fun y t ht => hda t ht y)).2
  change HasDerivAt (fun τ => ∫ y, F τ y ∂μ) _ s
  apply htend.congr_deriv
  obtain ⟨hO, hgrad, hIBP⟩ := gaussian_energy (gC s hs) (g₀ s hs) (g₁ s hs) (g₂ s hs)
  have hV : Integrable (fun y => V s y * g s y ^ 2) μ := by
    apply integrable_gaussian_of_bound ((Vc s hs).mul ((gC s hs).continuous.pow 2)) (B := K * B₀ ^ 2)
    intro y
    change ‖V s y * g s y ^ 2‖ ≤ _
    rw [norm_mul, norm_pow]
    exact mul_le_mul (Vb s hs y) (pow_le_pow_left₀ (norm_nonneg _) (g₀ s hs y) 2)
      (by positivity) hK
  have he (y : Fin n → Plane) : F' s y =
      (r s ^ 2)⁻¹ * (g s y * (particleLaplacian (g s) y - fderiv ℝ (g s) y y)) +
        2 * (V s y * g s y ^ 2) := by
    dsimp only [F', D]
    field_simp [(hr s hs).ne']
  have hO' : Integrable (fun y => g s y * (particleLaplacian (g s) y - fderiv ℝ (g s) y y)) μ := hO
  change (∫ y, F' s y ∂μ) = (∫ y, _ ∂μ) / _
  simp_rw [he]
  change (∫ y, g s y * (particleLaplacian (g s) y - fderiv ℝ (g s) y y) ∂μ) =
    -(∫ y, ∑ i, ‖particleGradient (g s) y i‖ ^ 2 ∂μ) at hIBP
  rw [integral_add (hO'.const_mul _) (hV.const_mul _), integral_const_mul, integral_const_mul, hIBP]
  have hV' (y : Fin n → Plane) : 2 * r s ^ 2 * V s y * g s y ^ 2 =
      (2 * r s ^ 2) * (V s y * g s y ^ 2) := by ring
  simp_rw [hV']
  rw [integral_sub (hV.const_mul _) hgrad, integral_const_mul]
  field_simp [(hr s hs).ne']
  ring

/-- The derivative of the logarithmic Gaussian norm is the Gaussian form divided by
the squared norm, with the time factor from the bridge width. -/
public theorem hasDerivAt_logGaussianNorm {n : ℕ}
    (g V : ℝ → (Fin n → Plane) → ℝ) {r : ℝ → ℝ} {a b s : ℝ} (hs : s ∈ Ioo a b)
    (hrc : Continuous r) (hr : ∀ t ∈ Ioo a b, 0 < r t) {B₀ B₁ B₂ K : ℝ}
    (gC : ∀ t ∈ Ioo a b, ContDiff ℝ 2 (g t))
    (g₀ : ∀ t ∈ Ioo a b, ∀ y, ‖g t y‖ ≤ B₀)
    (g₁ : ∀ t ∈ Ioo a b, ∀ y, ‖fderiv ℝ (g t) y‖ ≤ B₁)
    (g₂ : ∀ t ∈ Ioo a b, ∀ y, ‖iteratedFDeriv ℝ 2 (g t) y‖ ≤ B₂)
    (Vc : ∀ t ∈ Ioo a b, Continuous (V t)) (Vb : ∀ t ∈ Ioo a b, ∀ y, ‖V t y‖ ≤ K)
    (h₁ : ∀ y, 1 ≤ g s y)
    (hEq : ∀ t ∈ Ioo a b, ∀ y, HasDerivAt (fun τ => g τ y)
      ((particleLaplacian (g t) y - fderiv ℝ (g t) y y) / (2 * r t ^ 2) + V t y * g t y) t) :
    HasDerivAt (fun τ => logGaussianNorm (g τ))
      ((∫ y, (2 * r s ^ 2 * V s y * g s y ^ 2 - ∑ i, ‖particleGradient (g s) y i‖ ^ 2)
        ∂stdGaussianConfig n) / (2 * r s ^ 2 * gaussianMass (g s))) s := by
  have hE := hasDerivAt_gaussianMass g V hs hrc hr gC g₀ g₁ g₂ Vc Vb hEq
  have hpos := zero_lt_one.trans_le (gaussianMass_one_le (gC s hs).continuous (g₀ s hs) h₁)
  unfold logGaussianNorm
  apply ((hE.log hpos.ne').div_const 2).congr_deriv
  ring

end KPZ.Kernel
