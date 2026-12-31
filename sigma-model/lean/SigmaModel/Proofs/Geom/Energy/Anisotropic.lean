module

public import SigmaModel.Proofs.Geom.Energy.Metric
public import SigmaModel.Proofs.Geom.Energy.Radial

/-! InsertionAnisotropicEnergy, P2:L4146–4152. -/

public section

open MeasureTheory Set

namespace SigmaModel

noncomputable section

namespace InsertionEnergyAux

theorem uncut_smooth (A : E2 ≃L[ℝ] E2) (t : ℝ) (ht : 0 < t) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (insertionProfile (fun _ => 1) 1 t A) := by
  rw [profile_eq_rational]
  simp only [mul_one]
  exact rational_smooth A.toContinuousLinearMap.contDiff contDiff_const
    (fun x => by positivity)

theorem uncut_density (A : E2 ≃L[ℝ] E2) (t : ℝ) (ht : 0 < t) (x : E2) :
    insertionEnergyDensity (insertionProfile (fun _ => 1) 1 t A) x =
      (2 * t ^ 2 * ∑ i : Fin 2, ‖A (EuclideanSpace.single i 1)‖ ^ 2) /
        (‖A x‖ ^ 2 + t ^ 2) ^ 2 := by
  have hs := uncut_smooth A t ht
  rw [profile_eq_rational] at hs ⊢
  simp only [mul_one] at hs ⊢
  unfold insertionEnergyDensity
  have hd (v : E2) :
      ‖fderiv ℝ (fun y => rational (A y) t) x v‖ ^ 2 =
        4 * (t ^ 2 * ‖A v‖ ^ 2) / (‖A x‖ ^ 2 + t ^ 2) ^ 2 := by
    have h := rational_metric A.toContinuousLinearMap.hasFDerivAt
      (hasFDerivAt_const t x) (by positivity : ‖A x‖ ^ 2 + t ^ 2 ≠ 0)
      (hs.differentiable (by simp) x) v
    simpa only [zero_apply, zero_smul, sub_zero, norm_smul,
      Real.norm_of_nonneg ht.le, mul_pow, ContinuousLinearEquiv.coe_coe] using h
  rw [Fin.sum_univ_two, hd, hd, Fin.sum_univ_two]
  ring

end InsertionEnergyAux

open InsertionEnergyAux

theorem InsertionAnisotropicEnergy.proof : InsertionAnisotropicEnergy.Stmt := by
  intro A t ht
  dsimp only
  refine ⟨uncut_smooth A t ht, ?_⟩
  let f := fun x : E2 => t ^ 2 / (‖x‖ ^ 2 + t ^ 2) ^ 2
  obtain ⟨hi, he⟩ := uncut_radial t ht
  obtain ⟨hiA, heA⟩ := linear_integral A (f := f) (by unfold f; fun_prop) hi
  let c := 2 * ∑ i : Fin 2, ‖A (EuclideanSpace.single i 1)‖ ^ 2
  have heq : insertionEnergyDensity (insertionProfile (fun _ => 1) 1 t A) =
      fun x => c * f (A x) := by
    funext x
    rw [InsertionEnergyAux.uncut_density A t ht]
    dsimp [c, f]
    ring
  rw [heq, insertionEnergy, heq, integral_const_mul, heA, he]
  exact ⟨hiA.const_mul c, by dsimp [c]; ring⟩

end
end SigmaModel
