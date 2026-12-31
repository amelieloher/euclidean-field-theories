module

public import KPZ.Defs.Disk
public import KPZ.Proofs.DiskProblem.Estimates
import KPZ.Proofs.Sanity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Matching the cutoff profile at an arbitrary radius

The cutoff solution already has its logarithmic tail. Rescaling and normalizing
it to have unit boundary value gives the solution of the proof of Proposition 5.4.
-/

open Filter Laplacian MeasureTheory Metric Set
open scoped ContDiff

namespace KPZ.DiskProblem

public noncomputable section

/-- The subtracted logarithm in the reciprocal flow formula. -/
def diskLogScale (d : ℝ) : ℝ := (2 * Real.pi)⁻¹ * Real.log (1 / d)

/-- The coupling obtained by matching the cutoff flux to the outer logarithm. -/
def matchedCoupling (a d : ℝ) : ℝ := (1 / a - diskLogScale d)⁻¹

/-- The value of the matched solution at the cutoff radius. -/
def matchedFactor (a d : ℝ) : ℝ := 1 + matchedCoupling a d * diskLogScale d

theorem matchedFactor_eq (a d : ℝ) :
    matchedFactor a d = 1 + matchedCoupling a d * diskLogScale d := by rfl

theorem diskLogScale_eq (d : ℝ) :
    diskLogScale d = (2 * Real.pi)⁻¹ * Real.log (1 / d) := by rfl

theorem one_div_matchedCoupling (a d : ℝ) :
    1 / matchedCoupling a d = 1 / a - diskLogScale d := by
  rw [matchedCoupling, one_div, inv_inv]

theorem matchedCoupling_pos {a d : ℝ} (h : diskLogScale d < 1 / a) :
    0 < matchedCoupling a d :=
  inv_pos.mpr (sub_pos.mpr h)

private theorem diskLogScale_nonneg {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) :
    0 ≤ diskLogScale d := by
  unfold diskLogScale
  refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
  exact (le_div_iff₀ hd).mpr (by simpa using hd₁)

private theorem matchedFactor_mul {a d : ℝ} (ha : 0 < a) (h : diskLogScale d < 1 / a) :
    matchedFactor a d * a = matchedCoupling a d := by
  have he : matchedCoupling a d * (1 / a - diskLogScale d) = 1 := by
    exact inv_mul_cancel₀ (sub_pos.mpr h).ne'
  calc
    matchedFactor a d * a =
        matchedCoupling a d * (1 / a - diskLogScale d) * a +
          matchedCoupling a d * diskLogScale d * a := by rw [he, matchedFactor]; ring
    _ = matchedCoupling a d := by field_simp; ring

theorem one_le_matchedFactor {a d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (h : diskLogScale d < 1 / a) : 1 ≤ matchedFactor a d :=
  le_add_of_nonneg_right (mul_nonneg (matchedCoupling_pos h).le (diskLogScale_nonneg hd hd₁))

/-- The globally smooth matched profile. -/
def matchedSolution (η : Mollifier) (d v : ℝ) (x : Plane) : ℝ :=
  matchedFactor (cutoffFlux η v) d * cutoffSolution η v (d⁻¹ • x)

theorem contDiff_matchedSolution (η : Mollifier) {v : ℝ}
    (hv : ‖scaledProfileOperator (potentialProfile η) v‖ < 1) (d : ℝ) :
    ContDiff ℝ ∞ (matchedSolution η d v) :=
  contDiff_const.mul ((contDiff_cutoffSolution η hv).comp (contDiff_const_smul d⁻¹))

theorem matchedSolution_radial (η : Mollifier) (d v : ℝ) (x y : Plane)
    (h : ‖x‖ = ‖y‖) : matchedSolution η d v x = matchedSolution η d v y := by
  unfold matchedSolution
  rw [cutoffSolution_radial η v (d⁻¹ • x) (d⁻¹ • y) (by rw [norm_smul, norm_smul, h])]

private theorem norm_scaled_point {d : ℝ} (hd : 0 < d) (x : Plane) :
    ‖d⁻¹ • x‖ = ‖x‖ / d := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), div_eq_mul_inv, mul_comm]

/-- On the outer annulus the matched profile is the logarithm with flux `u`. -/
theorem matchedSolution_log (η : Mollifier) {d v : ℝ}
    (hv : ‖scaledProfileOperator (potentialProfile η) v‖ < 1) (hd : 0 < d)
    (ha : 0 < cutoffFlux η v) (h : diskLogScale d < 1 / cutoffFlux η v)
    (x : Plane) (hx : d ≤ ‖x‖) :
    matchedSolution η d v x = 1 + matchedCoupling (cutoffFlux η v) d / (2 * Real.pi) *
      Real.log (1 / ‖x‖) := by
  have hx₀ := hd.trans_le hx
  have hy : 1 ≤ ‖d⁻¹ • x‖ := by rw [norm_scaled_point hd, le_div_iff₀ hd, one_mul]; exact hx
  rw [matchedSolution, cutoffSolution_log η hv _ (by linarith only [hy]), norm_scaled_point hd,
    Real.log_div hx₀.ne' hd.ne', one_div, Real.log_inv]
  let a := cutoffFlux η v
  let u := matchedCoupling a d
  let k := matchedFactor a d
  have hk : k * a = u := matchedFactor_mul ha h
  have hk' : k = 1 - u / (2 * Real.pi) * Real.log d := by
    unfold k matchedFactor diskLogScale
    rw [one_div, Real.log_inv, div_eq_mul_inv]
    ring
  change k * (1 - a / (2 * Real.pi) * (Real.log ‖x‖ - Real.log d)) =
    1 + u / (2 * Real.pi) * -Real.log ‖x‖
  calc
    _ = k - (k * a) / (2 * Real.pi) * (Real.log ‖x‖ - Real.log d) := by ring
    _ = _ := by rw [hk, hk']; ring

private theorem laplacian_comp_smul {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (s : ℝ) (x : Plane) :
    Δ (fun y => f (s • y)) x = s ^ 2 * Δ f (s • x) := by
  let B : OrthonormalBasis (Fin 2) ℝ Plane := EuclideanSpace.basisFun (Fin 2) ℝ
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ B]
  rw [iteratedFDeriv_comp_const_smul s hf]
  simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum]

/-- Scaling the planar equation gives the equation with the pair potential at cutoff `d`. -/
theorem laplacian_matchedSolution (η : Mollifier) {v : ℝ}
    (hv : ‖scaledProfileOperator (potentialProfile η) v‖ < 1) (d : ℝ) (x : Plane) :
    Δ (matchedSolution η d v) x + pairPotential η d v x * matchedSolution η d v x = 0 := by
  let f := cutoffSolution η v
  let k := matchedFactor (cutoffFlux η v) d
  have hf := (contDiff_infty.mp (contDiff_cutoffSolution η hv)) 2
  have hg : ContDiff ℝ 2 (fun y : Plane => f (d⁻¹ • y)) :=
    hf.comp (contDiff_const_smul _)
  have he := laplacian_cutoffSolution η hv (d⁻¹ • x)
  change Δ f (d⁻¹ • x) + v * η.autocorr (d⁻¹ • x) * f (d⁻¹ • x) = 0 at he
  change Δ (k • fun y : Plane => f (d⁻¹ • y)) x +
    v * ((d ^ 2)⁻¹ * η.autocorr (d⁻¹ • x)) * (k * f (d⁻¹ • x)) = 0
  rw [InnerProductSpace.laplacian_smul k hg.contDiffAt, laplacian_comp_smul hf,
    ← inv_pow, smul_eq_mul, eq_neg_of_add_eq_zero_left he]
  ring

private theorem gradient_matchedSolution (η : Mollifier) {v : ℝ}
    (hv : ‖scaledProfileOperator (potentialProfile η) v‖ < 1) (d : ℝ) (x : Plane) :
    gradient (matchedSolution η d v) x =
      (matchedFactor (cutoffFlux η v) d * d⁻¹) • gradient (cutoffSolution η v) (d⁻¹ • x) := by
  let f := cutoffSolution η v
  let k := matchedFactor (cutoffFlux η v) d
  let g : Plane →L[ℝ] Plane := d⁻¹ • ContinuousLinearMap.id ℝ Plane
  have hge : (g : Plane → Plane) = fun y : Plane => d⁻¹ • y := by
    funext y
    simp only [g, smul_apply, ContinuousLinearMap.id_apply]
  have hg : HasFDerivAt (fun y : Plane => d⁻¹ • y) g x := hge ▸ g.hasFDerivAt
  have hf : Differentiable ℝ f := (contDiff_cutoffSolution η hv).differentiable (by simp)
  have hh : HasFDerivAt (fun y => k * f (d⁻¹ • y))
      (k • (fderiv ℝ f (d⁻¹ • x)).comp g) x :=
    ((hf (d⁻¹ • x)).hasFDerivAt.comp x hg).const_mul k
  apply (InnerProductSpace.toDual ℝ Plane).injective
  rw [toDual_gradient]
  change fderiv ℝ (fun y => k * f (d⁻¹ • y)) x = _
  rw [hh.fderiv]
  ext z
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, g,
    ContinuousLinearMap.id_apply, map_smul, toDual_gradient]
  ring

/-- Rescaling preserves the integral of the potential times the profile, up to its normalization. -/
theorem integral_matchedSolution (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (ha : 0 < cutoffFlux η v) (h : diskLogScale d < 1 / cutoffFlux η v) :
    (∫ x, pairPotential η d v x * matchedSolution η d v x) =
      matchedCoupling (cutoffFlux η v) d := by
  let f (x : Plane) := η.autocorr x * cutoffSolution η v x
  let k := matchedFactor (cutoffFlux η v) d
  have he (x : Plane) : pairPotential η d v x * matchedSolution η d v x =
      (k * v * (d ^ 2)⁻¹) * f (d⁻¹ • x) := by
    unfold pairPotential rescale matchedSolution f k
    ring
  simp_rw [he, integral_const_mul]
  rw [Measure.integral_comp_smul (volume : Measure Plane) f d⁻¹]
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  simp only [hdim, inv_pow, inv_inv, abs_of_nonneg (sq_nonneg d), smul_eq_mul]
  calc
    _ = k * (v * ∫ x, f x) := by field_simp [hd.ne']
    _ = _ := by unfold f; rw [← cutoffFlux_eq]; exact matchedFactor_mul ha h

/-- The scaled potential is supported strictly inside the unit disk for `d ≤ 1`. -/
theorem integral_pairPotential_disk (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (f : Plane → ℝ) :
    (∫ x, pairPotential η d v x * f x ∂diskVolume) = ∫ x, pairPotential η d v x * f x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hx₁ : 1 ≤ ‖x‖ := by simpa [mem_ball, dist_zero_right, not_lt] using hx
  have hx' : 1 ≤ ‖d⁻¹ • x‖ := by
    rw [norm_scaled_point hd, le_div_iff₀ hd, one_mul]
    exact hd₁.trans hx₁
  rw [pairPotential, rescale, η.autocorr_eq_zero_of_lt (by linarith only [hx']),
    mul_zero, mul_zero, zero_mul]

/-- Interior comparison with the value at the cutoff radius. -/
theorem matchedSolution_inner (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hv₀ : 0 ≤ v) (hv : ‖scaledProfileOperator (potentialProfile η) v‖ ≤ 1 / 2)
    (h : diskLogScale d < 1 / cutoffFlux η v) (x : Plane) (hx : ‖x‖ ≤ d) :
    matchedFactor (cutoffFlux η v) d ≤ matchedSolution η d v x ∧
      matchedSolution η d v x ≤
        (1 + (2 * ‖potentialProfile η‖) * v) * matchedFactor (cutoffFlux η v) d := by
  have hk := one_le_matchedFactor hd hd₁ h
  have hy : ‖d⁻¹ • x‖ ≤ 1 := by rwa [norm_scaled_point hd, div_le_one₀ hd]
  have hl := one_le_cutoffSolution η hv₀ (hv.trans_lt (by norm_num)) _ hy
  have hu := norm_cutoffSolution_sub_one_le η hv _ hy
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hv₀, abs_le] at hu
  unfold matchedSolution
  constructor
  · exact le_mul_of_one_le_right (zero_le_one.trans hk) hl
  · rw [mul_comm (1 + _)]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hk)
    linarith only [hu.2]

/-- The matched solution stays above one on the closed unit disk. -/
theorem one_le_matchedSolution (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hv₀ : 0 ≤ v) (hv : ‖scaledProfileOperator (potentialProfile η) v‖ ≤ 1 / 2)
    (ha : 0 < cutoffFlux η v) (h : diskLogScale d < 1 / cutoffFlux η v) (x : Plane)
    (hx : ‖x‖ ≤ 1) : 1 ≤ matchedSolution η d v x := by
  by_cases hx' : ‖x‖ ≤ d
  · exact (one_le_matchedFactor hd hd₁ h).trans (matchedSolution_inner η hd hd₁ hv₀ hv h x hx').1
  · have hlog : 0 ≤ Real.log (1 / ‖x‖) := Real.log_nonneg
      ((le_div_iff₀ (hd.trans (not_le.mp hx'))).mpr (by simpa using hx))
    rw [matchedSolution_log η (hv.trans_lt (by norm_num)) hd ha h x (not_le.mp hx').le]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity [matchedCoupling_pos h]) hlog)

/-- The weighted gradient bound on the whole closed disk. -/
theorem norm_mul_gradient_matchedSolution (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hv₀ : 0 ≤ v)
    (hv : ‖scaledProfileOperator (potentialProfile η) v‖ ≤ 1 / 2)
    (ha : 0 < cutoffFlux η v) (h : diskLogScale d < 1 / cutoffFlux η v)
    (x : Plane) (hx : ‖x‖ ≤ 1) :
    ‖x‖ * ‖gradient (matchedSolution η d v) x‖ ≤
      (1 + 2 * ‖potentialProfile η‖) * matchedCoupling (cutoffFlux η v) d *
        matchedSolution η d v x := by
  let k := matchedFactor (cutoffFlux η v) d
  let u := matchedCoupling (cutoffFlux η v) d
  let y : Plane := d⁻¹ • x
  let C := 1 + 2 * ‖potentialProfile η‖
  have hk : 1 ≤ k := one_le_matchedFactor hd hd₁ h
  have hk₀ := zero_le_one.trans hk
  have hu : 0 < u := matchedCoupling_pos h
  have hkv : v ≤ u :=
    ((cutoffFlux_bounds η hv₀ hv).1.trans (le_mul_of_one_le_right ha.le hk)).trans_eq
      ((mul_comm _ _).trans (matchedFactor_mul ha h))
  have harea : ‖x‖ * ‖gradient (matchedSolution η d v) x‖ =
      k * (‖y‖ * ‖gradient (cutoffSolution η v) y‖) := by
    rw [gradient_matchedSolution η (hv.trans_lt (by norm_num)), norm_smul, norm_mul,
      Real.norm_of_nonneg hk₀, Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
    dsimp only [y]
    rw [norm_scaled_point hd, div_eq_mul_inv]
    ring
  rw [harea]
  change _ ≤ C * u * matchedSolution η d v x
  by_cases hx' : ‖x‖ ≤ d
  · have hy : ‖y‖ ≤ 1 := by rwa [show ‖y‖ = ‖x‖ / d from norm_scaled_point hd x, div_le_one₀ hd]
    have hg := norm_gradient_cutoffSolution_le η hv y hy
    rw [Real.norm_of_nonneg hv₀] at hg
    have hχ := (matchedSolution_inner η hd hd₁ hv₀ hv h x hx').1
    have hn : ‖y‖ * ‖gradient (cutoffSolution η v) y‖ ≤ 2 * ‖potentialProfile η‖ * v := by
      calc
        _ ≤ ‖y‖ * (2 * v * ‖potentialProfile η‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left hg (norm_nonneg y)
        _ = (2 * ‖potentialProfile η‖ * v) * ‖y‖ ^ 2 := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg y) hy)
    calc
      _ ≤ k * (2 * ‖potentialProfile η‖ * v) := mul_le_mul_of_nonneg_left hn hk₀
      _ ≤ matchedSolution η d v x * (C * u) := by
        apply mul_le_mul hχ _ (by positivity) (hk₀.trans hχ)
        have hle := mul_le_mul_of_nonneg_left hkv (by positivity : 0 ≤ 2 * ‖potentialProfile η‖)
        unfold C
        linarith only [hle, hu]
      _ = _ := by ring
  · have hy : 1 < ‖y‖ := by
      rw [show ‖y‖ = ‖x‖ / d from norm_scaled_point hd x, lt_div_iff₀ hd, one_mul]
      exact not_le.mp hx'
    have hχ := one_le_matchedSolution η hd hd₁ hv₀ hv ha h x hx
    rw [norm_mul_gradient_cutoffSolution η (hv.trans_lt (by norm_num)) y (by linarith only [hy]),
      Real.norm_of_nonneg ha.le, ← mul_div_assoc, matchedFactor_mul ha h]
    have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
    have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.one_le_pi_div_two]
    calc
      _ ≤ u := (div_le_iff₀ (by positivity)).mpr (le_mul_of_one_le_right hu.le hπ)
      _ ≤ C * u := le_mul_of_one_le_left hu.le hC
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hχ

end

end KPZ.DiskProblem
