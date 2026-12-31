module

public import KPZ.Proofs.DiskProblem.RadialInverse
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Ring.Units

/-!
# The Neumann series for the radial disk problem

The Dirichlet inverse composed with multiplication by the potential profile gives
the operator in the Neumann series of the proof of Proposition 5.4.
-/

open Set

namespace KPZ.DiskProblem

public noncomputable section

private def profileOperator (ρ : Profile) : Profile →L[ℝ] Profile :=
  radialInverseCLM.comp (ContinuousLinearMap.mul ℝ Profile ρ)

/-- The scaled Dirichlet inverse composed with multiplication by the potential. -/
def scaledProfileOperator (ρ : Profile) (v : ℝ) : Profile →L[ℝ] Profile :=
  v • profileOperator ρ

theorem norm_scaledProfileOperator_le (ρ : Profile) (v : ℝ) :
    ‖scaledProfileOperator ρ v‖ ≤ ‖v‖ * ‖ρ‖ := by
  refine (ContinuousLinearMap.opNorm_smul_le v (profileOperator ρ)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg v)
  calc
    ‖profileOperator ρ‖ ≤ ‖radialInverseCLM‖ * ‖ContinuousLinearMap.mul ℝ Profile ρ‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖ρ‖ := mul_le_mul norm_radialInverseCLM_le
      (ContinuousLinearMap.opNorm_mul_apply_le ℝ Profile ρ) (norm_nonneg _) zero_le_one
    _ = ‖ρ‖ := one_mul _

private theorem scaledProfileOperator_apply (ρ : Profile) (v : ℝ) (g : Profile)
    (r : Icc (0 : ℝ) 1) :
    scaledProfileOperator ρ v g r = v * radialInverse (ρ * g) r := by
  simp only [scaledProfileOperator, profileOperator, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', ContinuousMap.smul_apply,
    smul_eq_mul, radialInverseCLM_apply]

/-- The radial solution obtained by applying the operator inverse to the constant one. -/
def neumannProfile (ρ : Profile) (v : ℝ) : Profile :=
  Ring.inverse (1 - scaledProfileOperator ρ v) 1

/-- The radial solution is analytic throughout the convergence region. -/
theorem analyticAt_neumannProfile (ρ : Profile) {v : ℝ}
    (hv : ‖scaledProfileOperator ρ v‖ < 1) : AnalyticAt ℝ (neumannProfile ρ) v := by
  have ha : AnalyticAt ℝ (scaledProfileOperator ρ) v := by
    change AnalyticAt ℝ (fun t : ℝ => t • profileOperator ρ) v
    let S : ℝ →L[ℝ] (Profile →L[ℝ] Profile) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (profileOperator ρ)
    exact ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := ℝ) (F := Profile →L[ℝ] Profile) S v
  have hu : IsUnit (1 - scaledProfileOperator ρ v) := by
    rw [← Units.val_oneSub (scaledProfileOperator ρ v) hv]
    exact (Units.oneSub _ hv).isUnit
  have hi := (analyticOnNhd_inverse (𝕜 := ℝ) (A := Profile →L[ℝ] Profile)) _ hu
  have hb : AnalyticAt ℝ (fun t => 1 - scaledProfileOperator ρ t) v :=
    analyticAt_const.sub ha
  have hc : AnalyticAt ℝ (fun t => Ring.inverse (1 - scaledProfileOperator ρ t)) v :=
    hi.comp (f := fun t => 1 - scaledProfileOperator ρ t) hb
  exact ((ContinuousLinearMap.apply ℝ Profile (1 : Profile)).analyticAt _).comp hc

private theorem neumannProfile_sub (ρ : Profile) {v : ℝ}
    (hv : ‖scaledProfileOperator ρ v‖ < 1) :
    neumannProfile ρ v - scaledProfileOperator ρ v (neumannProfile ρ v) = 1 := by
  let T := scaledProfileOperator ρ v
  have he : (1 - T) * Ring.inverse (1 - T) = 1 := by
    rw [NormedRing.inverse_one_sub T hv]
    exact (Units.oneSub T hv).mul_inv
  exact DFunLike.congr_fun he (1 : Profile)

/-- The Neumann solution obeys the radial integral equation. -/
theorem neumannProfile_eq (ρ : Profile) {v : ℝ} (hv : ‖scaledProfileOperator ρ v‖ < 1)
    (r : Icc (0 : ℝ) 1) :
    neumannProfile ρ v r = 1 + v * radialInverse (ρ * neumannProfile ρ v) r := by
  have h := (sub_eq_iff_eq_add.mp (neumannProfile_sub ρ hv))
  exact congrArg (fun f : Profile => f r) h |>.trans (by
    simp only [ContinuousMap.add_apply, ContinuousMap.one_apply, scaledProfileOperator_apply])

private theorem scaledProfileOperator_pow_nonneg (ρ : Profile) (hρ : ∀ r, 0 ≤ ρ r)
    {v : ℝ} (hv₀ : 0 ≤ v) (n : ℕ) (s : Icc (0 : ℝ) 1) :
    0 ≤ (scaledProfileOperator ρ v ^ n) (1 : Profile) s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    rw [scaledProfileOperator_apply]
    exact mul_nonneg hv₀ (radialInverse_nonneg _ (fun t => mul_nonneg (hρ t) (ih t)) s.property)

private theorem hasSum_neumannProfile_apply (ρ : Profile) {v : ℝ}
    (hv : ‖scaledProfileOperator ρ v‖ < 1) (r : Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => (scaledProfileOperator ρ v ^ n) (1 : Profile) r)
      (neumannProfile ρ v r) := by
  let T := scaledProfileOperator ρ v
  let eval : (Profile →L[ℝ] Profile) →L[ℝ] ℝ :=
    (ContinuousMap.evalCLM ℝ r).comp (ContinuousLinearMap.apply ℝ Profile (1 : Profile))
  have hT : ‖T‖ < 1 := hv
  have hs : Summable (fun n : ℕ => T ^ n) := summable_geometric_of_norm_lt_one (x := T) hT
  change HasSum (fun n : ℕ => eval (T ^ n)) (eval (Ring.inverse (1 - T)))
  rw [NormedRing.inverse_one_sub T hT]
  exact hs.hasSum.mapL eval

/-- For nonnegative potential and coupling, the terms of the series are nonnegative. -/
theorem one_le_neumannProfile (ρ : Profile) (hρ : ∀ r, 0 ≤ ρ r) {v : ℝ} (hv₀ : 0 ≤ v)
    (hv : ‖scaledProfileOperator ρ v‖ < 1) (r : Icc (0 : ℝ) 1) :
    1 ≤ neumannProfile ρ v r := by
  have hs := hasSum_neumannProfile_apply ρ hv r
  have hzero : (scaledProfileOperator ρ v ^ (0 : ℕ)) (1 : Profile) r = 1 := by simp
  calc
    1 = (scaledProfileOperator ρ v ^ (0 : ℕ)) (1 : Profile) r := hzero.symm
    _ ≤ ∑' n : ℕ, (scaledProfileOperator ρ v ^ n) (1 : Profile) r :=
      hs.summable.le_tsum 0 fun n _ => scaledProfileOperator_pow_nonneg ρ hρ hv₀ n r
    _ = neumannProfile ρ v r := hs.tsum_eq

/-- Uniform bound for the Neumann profile on a smaller interval of couplings. -/
theorem norm_neumannProfile_le (ρ : Profile) {v : ℝ} (hv : ‖scaledProfileOperator ρ v‖ ≤ 1 / 2) :
    ‖neumannProfile ρ v‖ ≤ 2 := by
  let T := scaledProfileOperator ρ v
  have ht : ‖T‖ < 1 := lt_of_le_of_lt hv (by norm_num)
  have hi : ‖Ring.inverse (1 - T)‖ ≤ 2 := by
    rw [NormedRing.inverse_one_sub T ht]
    change ‖∑' n : ℕ, T ^ n‖ ≤ 2
    have h := tsum_geometric_le_of_norm_lt_one T ht
    have h' : (1 - ‖T‖)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr ht)]
      linarith only [hv]
    simpa only [norm_one, sub_self, zero_add] using h.trans (by
      simpa only [norm_one, sub_self, zero_add] using h')
  change ‖Ring.inverse (1 - T) (1 : Profile)‖ ≤ 2
  calc
    _ ≤ ‖Ring.inverse (1 - T)‖ * ‖(1 : Profile)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖Ring.inverse (1 - T)‖ := by rw [norm_one, mul_one]
    _ ≤ 2 := hi

/-- Linear control of the deviation from the boundary value, including signed couplings. -/
theorem norm_neumannProfile_sub_one_le (ρ : Profile) {v : ℝ}
    (hv : ‖scaledProfileOperator ρ v‖ ≤ 1 / 2) :
    ‖neumannProfile ρ v - 1‖ ≤ 2 * ‖v‖ * ‖ρ‖ := by
  have ht := lt_of_le_of_lt hv (by norm_num : (1 / 2 : ℝ) < 1)
  have he : neumannProfile ρ v - 1 = scaledProfileOperator ρ v (neumannProfile ρ v) :=
    sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp (neumannProfile_sub ρ ht)).trans (add_comm _ _))
  rw [he]
  calc
    _ ≤ ‖scaledProfileOperator ρ v‖ * ‖neumannProfile ρ v‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖v‖ * ‖ρ‖) * 2 := mul_le_mul (norm_scaledProfileOperator_le ρ v)
      (norm_neumannProfile_le ρ hv) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = 2 * ‖v‖ * ‖ρ‖ := by ring

end

end KPZ.DiskProblem
