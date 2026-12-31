module

public import SigmaModel.Proofs.Lift.Twisted.Smooth

/-! Linearity of the defect in the fixed array (L4084, L4117). -/

public section

open scoped Matrix
namespace SigmaModel.LiftTwisted

open Bg Tools
open Classical
noncomputable section

variable {G H : Type} [Fintype G] [Fintype H] {n : ℕ}

/-- Each fixed-array defect is a linear combination of its basis coefficients. -/
theorem jointDiv_eq_sum {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    (D : Config G n → Config H n → ℝ) (a : LiftLabel H n → ℝ)
    (q : Config G n) (V : Config H n) :
    liftJointDiv D U a q V =
      ∑ γ, a γ * liftJointDiv D U (Pi.single γ 1) q V := by
  obtain ⟨M, hM, eM⟩ := hU
  have hder (α : LiftLabel G n) (c : LiftLabel H n → ℝ) :
      liftBasisDeriv α (fun p => (U p V *ᵥ c) α) q =
        ∑ γ, c γ * liftBasisDeriv α (fun p => U p V α γ) q := by
    let m (γ : LiftLabel H n) (p : G → Amb n) := M (p, ambientConfig V) α γ
    have hm (γ) : Differentiable ℝ (m γ) :=
      ((contDiff_pi.mp (contDiff_pi.mp hM α) γ).comp
        (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
    have hmc : Differentiable ℝ (fun p => ∑ γ, c γ * m γ p) :=
      Differentiable.fun_sum fun γ _ => (hm γ).const_mul _
    have he : (fun p => (U p V *ᵥ c) α) =
        fun p => (∑ γ, c γ * m γ (ambientConfig p)) := by
      funext p
      simp only [m, eM, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun γ _ => mul_comm _ _
    rw [he]
    rw [show (fun p : Config G n => ∑ γ, c γ * m γ (ambientConfig p)) =
      fun p => (fun u => ∑ γ, c γ * m γ u) (ambientConfig p) from rfl,
      liftBasisDeriv_eq_rotDeriv α hmc]
    have he' (γ) : (fun p => U p V α γ) = fun p => m γ (ambientConfig p) :=
      funext fun p => (congrFun (congrFun (eM p V) α) γ).symm
    simp_rw [he', liftBasisDeriv_eq_rotDeriv α (hm _)]
    unfold rotDeriv
    rw [fderiv_fun_sum (fun γ _ => (hm γ _).const_mul _)]
    simp only [sum_apply, fderiv_const_mul (hm _ _),
      smul_apply, smul_eq_mul]
  have hsingle (γ : LiftLabel H n) :
      liftJointDiv D U (Pi.single γ 1) q V =
        (∑ α, (U q V α γ * liftBasisDeriv α (fun p => D p V) q -
          liftBasisDeriv α (fun p => U p V α γ) q)) + liftBasisDeriv γ (D q) V := by
    unfold liftJointDiv liftDiv
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  simp_rw [hsingle]
  unfold liftJointDiv liftDiv
  dsimp only
  simp_rw [hder]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_sub_distrib, mul_add, mul_sub, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm (f := fun α γ => U q V α γ * a γ *
    liftBasisDeriv α (fun p => D p V) q)]
  rw [Finset.sum_comm (f := fun α γ => a γ *
    liftBasisDeriv α (fun p => U p V α γ) q)]
  congr 1
  apply Finset.sum_congr rfl
  intro γ _
  apply Finset.sum_congr rfl
  intro α _
  ring

theorem jointDiv_mul {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    (D : Config G n → Config H n → ℝ) (a : LiftLabel H n → ℝ) (r : ℝ)
    (q : Config G n) (V : Config H n) :
    liftJointDiv D U (fun γ => r * a γ) q V = r * liftJointDiv D U a q V := by
  rw [jointDiv_eq_sum hU, jointDiv_eq_sum hU, Finset.mul_sum]
  exact Finset.sum_congr rfl fun γ _ => mul_assoc _ _ _

theorem jointDiv_planes {U : LiftKernel G H n} (hU : LiftSmoothKernel U)
    (D : Config G n → Config H n → ℝ) (a : LiftLabel H n → ℝ)
    (q : Config G n) (V : Config H n) :
    liftJointDiv D U a q V =
      ∑ τ : RotPlane n, liftJointDiv D U (fun γ => if γ.2 = τ then a γ else 0) q V := by
  rw [jointDiv_eq_sum hU]
  have he (τ : RotPlane n) := jointDiv_eq_sum hU D
    (fun γ => if γ.2 = τ then a γ else 0) q V
  simp only [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro γ _
  simp [ite_mul]

end
end SigmaModel.LiftTwisted


