module

public import SigmaModel.Statements.Cluster.Local
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NoncommRing

/-!
# The contraction for ScreenHomotopy
Unit quaternions, endpoints and the logarithmic velocity of the explicit contraction
used to implement L6155.
-/

public section

namespace SigmaModel.ScreenRouting

noncomputable section

local notation "ℍ" => Quaternion ℝ

local instance : StarModule ℝ ℍ :=
  ⟨fun r q => by simpa only [star_trivial] using Quaternion.star_smul r q⟩

private def quatI : ℍ := ⟨0, 1, 0, 0⟩

def arcRate : ℝ := Real.pi / 2

theorem arcRate_pos : 0 < arcRate := half_pos Real.pi_pos

private def arcTime (τ : ℝ) : ℝ := Real.pi * τ / 2

private def arcFactor (u : ℍ) (τ : ℝ) : ℍ :=
  Real.cos (arcTime τ) • quatI + Real.sin (arcTime τ) • u

private def arcFactorDeriv (u : ℍ) (τ : ℝ) : ℍ :=
  (-Real.sin (arcTime τ) * arcRate) • quatI + (Real.cos (arcTime τ) * arcRate) • u

def contractionDeriv (u : ℍ) (τ : ℝ) : ℍ :=
  arcFactorDeriv u τ * star (arcFactor 1 τ) + arcFactor u τ * star (arcFactorDeriv 1 τ)

@[expose] def contractionVelocity (u : ℍ) (τ : ℝ) : ℍ :=
  contractionDeriv u τ * star (screenContractArc τ u)

private theorem contract_eq (u : ℍ) (τ : ℝ) :
    screenContractArc τ u = arcFactor u τ * star (arcFactor 1 τ) := rfl

private theorem normSq_axis (θ : ℝ) : Quaternion.normSq (screenAxisArc θ) = 1 := by
  simp [Quaternion.normSq_def', screenAxisArc, add_comm]

private theorem axisArc_zero : screenAxisArc 0 = 1 := by
  ext <;> simp [screenAxisArc]

private theorem arcFactor_norm (θ τ : ℝ) : ‖arcFactor (screenAxisArc θ) τ‖ = 1 := by
  have h : Quaternion.normSq (arcFactor (screenAxisArc θ) τ) = 1 := by
    simp only [arcFactor, quatI, screenAxisArc, Quaternion.normSq_def',
      Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      smul_eq_mul]
    change (_ * 0 + _ * Real.cos θ) ^ 2 + (_ * 1 + _ * 0) ^ 2 +
      (_ * 0 + _ * 0) ^ 2 + (_ * 0 + _ * Real.sin θ) ^ 2 = _
    linear_combination (Real.sin (arcTime τ)) ^ 2 * Real.sin_sq_add_cos_sq θ +
      Real.sin_sq_add_cos_sq (arcTime τ)
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg (arcFactor (screenAxisArc θ) τ)]

private theorem arcFactor_one_norm (τ : ℝ) : ‖arcFactor 1 τ‖ = 1 :=
  axisArc_zero ▸ arcFactor_norm 0 τ

theorem contract_norm (θ τ : ℝ) : ‖screenContractArc τ (screenAxisArc θ)‖ = 1 := by
  rw [contract_eq, norm_mul, Quaternion.norm_star, arcFactor_one_norm, arcFactor_norm, mul_one]

theorem contract_self (τ : ℝ) : screenContractArc τ 1 = 1 := by
  rw [contract_eq, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
    arcFactor_one_norm]
  simp

theorem contract_zero (u : ℍ) : screenContractArc 0 u = 1 := by
  ext <;> simp [screenContractArc]

theorem contract_one (u : ℍ) : screenContractArc 1 u = u := by
  simp [screenContractArc]

private theorem hasDeriv_arcFactor (u : ℍ) (τ : ℝ) :
    HasDerivAt (arcFactor u) (arcFactorDeriv u τ) τ := by
  have ht : HasDerivAt arcTime arcRate τ := by
    change HasDerivAt (fun r : ℝ => Real.pi * r / 2) (Real.pi / 2) τ
    simpa using (hasDerivAt_id τ).const_mul Real.pi |>.div_const 2
  have hc := ((Real.hasDerivAt_cos (arcTime τ)).comp τ ht).smul_const quatI
  have hs := ((Real.hasDerivAt_sin (arcTime τ)).comp τ ht).smul_const u
  exact hc.add hs

theorem hasDeriv_contract (u : ℍ) (τ : ℝ) :
    HasDerivAt (fun r => screenContractArc r u) (contractionDeriv u τ) τ :=
  (hasDeriv_arcFactor u τ).mul (hasDeriv_arcFactor 1 τ).star

theorem contDiff_contract (u : ℍ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun τ => screenContractArc τ u) := by
  have ht : ContDiff ℝ k arcTime := by unfold arcTime; fun_prop
  have hf (v : ℍ) : ContDiff ℝ k (arcFactor v) :=
    ((Real.contDiff_cos.comp ht).smul contDiff_const).add
      ((Real.contDiff_sin.comp ht).smul contDiff_const)
  simp only [contract_eq]
  exact (hf u).mul ((starL' ℝ).contDiff.comp (hf 1))

theorem contractionVelocity_self (τ : ℝ) : contractionVelocity 1 τ = 0 := by
  have h := hasDeriv_contract 1 τ
  simp only [contract_self] at h
  have he := h.unique (hasDerivAt_const τ (1 : ℍ))
  simp [contractionVelocity, he]

theorem contractionVelocity_star (θ τ : ℝ) :
    star (contractionVelocity (screenAxisArc θ) τ) = -contractionVelocity (screenAxisArc θ) τ := by
  let u := screenAxisArc θ
  have h := (hasDeriv_contract u τ).mul (hasDeriv_contract u τ).star
  have hmul (r : ℝ) : screenContractArc r u * star (screenContractArc r u) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, contract_norm]
    simp
  change HasDerivAt (fun r => screenContractArc r u * star (screenContractArc r u))
    (contractionDeriv u τ * star (screenContractArc τ u) +
      screenContractArc τ u * star (contractionDeriv u τ)) τ at h
  simp only [hmul] at h
  have he := h.unique (hasDerivAt_const τ (1 : ℍ))
  rw [contractionVelocity, star_mul, star_star, eq_neg_iff_add_eq_zero, add_comm]
  exact he

private theorem arcFactorDeriv_bound {u : ℍ} (h : ‖u‖ = 1) (τ : ℝ) :
    ‖arcFactorDeriv u τ‖ ≤ 2 * arcRate := by
  have hi : ‖quatI‖ = 1 := by
    have hh : Quaternion.normSq quatI = 1 := by norm_num [quatI, Quaternion.normSq_def']
    rw [Quaternion.normSq_eq_norm_mul_self] at hh
    nlinarith [norm_nonneg quatI]
  unfold arcFactorDeriv
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, hi, h, mul_one,
    abs_of_nonneg arcRate_pos.le]
  nlinarith [mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (arcTime τ)) arcRate_pos.le,
    mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (arcTime τ)) arcRate_pos.le]

theorem contractionVelocity_bound (θ τ : ℝ) :
    ‖contractionVelocity (screenAxisArc θ) τ‖ ≤ 4 * arcRate := by
  have hu : ‖screenAxisArc θ‖ = 1 := by
    have h := normSq_axis θ
    rw [Quaternion.normSq_eq_norm_mul_self] at h
    nlinarith [norm_nonneg (screenAxisArc θ)]
  rw [contractionVelocity, norm_mul, Quaternion.norm_star, contract_norm, mul_one,
    contractionDeriv]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Quaternion.norm_star, arcFactor_norm, arcFactor_one_norm,
    mul_one, one_mul]
  linarith [arcFactorDeriv_bound hu τ, arcFactorDeriv_bound (norm_one (α := ℍ)) τ]

private theorem arcFactor_sub (u v : ℍ) (τ : ℝ) :
    arcFactor u τ - arcFactor v τ = Real.sin (arcTime τ) • (u - v) := by
  unfold arcFactor
  rw [add_sub_add_left_eq_sub, smul_sub]

private theorem arcFactorDeriv_sub (u v : ℍ) (τ : ℝ) :
    arcFactorDeriv u τ - arcFactorDeriv v τ =
      (Real.cos (arcTime τ) * arcRate) • (u - v) := by
  unfold arcFactorDeriv
  rw [add_sub_add_left_eq_sub, smul_sub]

private theorem contract_variation (u v : ℍ) (τ : ℝ) :
    ‖screenContractArc τ u - screenContractArc τ v‖ ≤ ‖u - v‖ := by
  rw [contract_eq, contract_eq, ← sub_mul, arcFactor_sub, norm_mul, Quaternion.norm_star,
    arcFactor_one_norm, mul_one, norm_smul, Real.norm_eq_abs]
  simpa using mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (arcTime τ)) (norm_nonneg (u - v))

private theorem contractionDeriv_variation (u v : ℍ) (τ : ℝ) :
    ‖contractionDeriv u τ - contractionDeriv v τ‖ ≤ 3 * arcRate * ‖u - v‖ := by
  unfold contractionDeriv
  rw [add_sub_add_comm, ← sub_mul, ← sub_mul, arcFactorDeriv_sub, arcFactor_sub]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Quaternion.norm_star, arcFactor_one_norm, mul_one, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg arcRate_pos.le]
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (arcTime τ)) arcRate_pos.le)
    (norm_nonneg (u - v))
  have h₂ := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (arcTime τ)) (norm_nonneg (u - v))
  have h₃ := mul_le_mul h₂
    (arcFactorDeriv_bound (norm_one (α := ℍ)) τ) (norm_nonneg _) (by positivity)
  nlinarith only [h₁, h₃]

theorem contractionVelocity_variation (θ φ τ : ℝ) :
    ‖contractionVelocity (screenAxisArc θ) τ - contractionVelocity (screenAxisArc φ) τ‖ ≤
      7 * arcRate * ‖screenAxisArc θ - screenAxisArc φ‖ := by
  let u := screenAxisArc θ
  let v := screenAxisArc φ
  let a := contractionDeriv u τ
  let b := contractionDeriv v τ
  let c := star (screenContractArc τ u)
  let d := star (screenContractArc τ v)
  have hd : ‖c‖ = 1 := by simp [c, u, contract_norm]
  have hd' : ‖d‖ = 1 := by simp [d, v, contract_norm]
  have hb : ‖b‖ ≤ 4 * arcRate := by
    have h := contractionVelocity_bound φ τ
    change ‖b * d‖ ≤ _ at h
    simpa only [norm_mul, hd', mul_one] using h
  have hcd : ‖c - d‖ ≤ ‖u - v‖ := by
    dsimp only [c, d]
    rw [← star_sub, Quaternion.norm_star]
    exact contract_variation u v τ
  change ‖a * c - b * d‖ ≤ _
  rw [show a * c - b * d = (a - b) * c + b * (c - d) by noncomm_ring]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, hd, mul_one]
  have h := mul_le_mul hb hcd (norm_nonneg _) (mul_nonneg (by norm_num) arcRate_pos.le)
  linarith [contractionDeriv_variation u v τ]

end

end SigmaModel.ScreenRouting
