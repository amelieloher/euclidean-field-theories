module

public import SigmaModel.Proofs.FieldLimit.Coupling.HeatTime
public import SigmaModel.Proofs.FieldLimit.Coupling.ProfileMap
public import SigmaModel.Proofs.FieldLimit.Coupling.Shift
import all SigmaModel.Proofs.FieldLimit.Weights.Localization
import all SigmaModel.Proofs.FieldLimit.Coupling.HeatTime

/-! # Paired field and anchor profiles on the shifted time window, L8186–L8203. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.FieldCouplingProof

/-- Localization is exact on profiles supported inside the cutoff's unit region. -/
theorem fieldLocalize_eq_of_support {ζ h f : E2 → ℝ} (hζ : IsFieldCutoff ζ)
    {m : ℝ} (hm : 0 < m) (hf : ∀ x, m < ‖x‖ → f x = 0) :
    fieldLocalize ζ h m f = f := by
  have hp (x : E2) : ζ (m⁻¹ • x) * f x = f x := by
    by_cases hx : ‖x‖ ≤ m
    · have hn : ‖m⁻¹ • x‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
        exact (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hm.le)).trans_eq
          (inv_mul_cancel₀ hm.ne')
      rw [hζ.one _ hn, one_mul]
    · rw [hf x (lt_of_not_ge hx), mul_zero]
  have htail : (fun y => (1 - ζ (m⁻¹ • y)) * f y) = 0 := by
    ext x
    simp only [sub_mul, one_mul, hp, sub_self, Pi.zero_apply]
  ext x
  simp [fieldLocalize, hp, htail]

/-- Bounded profile support in the input square implies support in a planar
ball of radius twice the square radius. -/
theorem fieldProfiles_ball_support {J : ℕ} {A K : ℝ} (hA : 0 < A)
    {f : Fin J → E2 → ℝ} (hf : IsFieldProfiles A K f) (i : Fin J) :
    ∀ x, 2 * A < ‖x‖ → f i x = 0 := by
  intro x hx
  by_contra h
  have hi (a : Fin 2) : x a ^ 2 ≤ A ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf.2.2.2.1 i x h a) 2
  have he := EuclideanSpace.norm_sq_eq x
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at he
  have hnorm : ‖x‖ ≤ 2 * A :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      (by nlinarith [hi 0, hi 1, sq_nonneg A])
  exact hx.not_ge hnorm

/-- Uniform weighted derivatives for the mass-scaled anchor test, with the
same linear dependence on the input profile budget. -/
theorem anchor_scaled_profiles {h : E2 → ℝ} (hh : IsAnchorWeight h) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {J : ℕ} {K : ℝ} {f : Fin J → E2 → ℝ},
      IsFieldProfiles A K f → ∀ i,
        ContDiff ℝ 10 ((∫ x, f i x) • h) ∧
        ∀ j ≤ 10, ∀ x, (1 + ‖x‖) ^ 8 *
          ‖iteratedFDeriv ℝ j ((∫ y, f i y) • h) x‖ ≤ C * K := by
  obtain ⟨D, hD, hd⟩ := FieldLocalization.compact_jet_bound hh.smooth
    (FieldLocalization.compact_of_radius hh.support) 10
  let I := ∫ x : E2, ((1 + ‖x‖) ^ 8)⁻¹
  have hI : 0 ≤ I := integral_nonneg fun _ => by positivity
  refine ⟨1 + (1 + 2 * A) ^ 8 * I * D, by positivity, ?_⟩
  intro J K f hf i
  have hfi := fieldDecay_integral_bound (hf.2.2.1 i).continuous
    (fun x => by
      simpa only [norm_iteratedFDeriv_zero] using (profile_weighted_jet hA hf i 0 (by norm_num) x))
  let a := ∫ x, f i x
  have ha : |a| ≤ (1 + 2 * A) ^ 8 * K * I := by
    exact (abs_integral_le_integral_abs (f := f i)).trans
      (by simpa only [Real.norm_eq_abs] using hfi.2)
  refine ⟨(hh.smooth.of_le (by simp)).const_smul a, ?_⟩
  intro j hj x
  have hhc : ContDiff ℝ j h := hh.smooth.of_le (by simp)
  rw [iteratedFDeriv_const_smul_apply hhc.contDiffAt, norm_smul, Real.norm_eq_abs,
    mul_left_comm]
  calc
    _ ≤ ((1 + 2 * A) ^ 8 * K * I) * D :=
      mul_le_mul ha (hd j hj x) (by positivity) (ha.trans' (abs_nonneg _))
    _ ≤ _ := by nlinarith only [hf.2.1]

/-- The heat-profile difference at the left endpoint is the anchored kernel
in the distant past. -/
theorem paired_backward_start (h f : E2 → ℝ) {τ S : ℝ}
    (hτ : 0 ≤ τ) (hS : 1 ≤ S) :
    backwardProfile (S + τ) f 0 - backwardProfile S ((∫ x, f x) • h) 0 =
      fun x => limitKernel h τ f (-S, x) := by
  ext x
  simp only [backwardProfile, sub_zero, Pi.sub_apply, limitKernel]
  have h₁ : -S ≤ τ := by linarith
  have h₂ : -S ≤ 0 := by linarith
  simp only [h₁, h₂, ite_eq_left, sub_neg_eq_add, neg_neg]
  rw [add_comm S τ]
  congr 1
  unfold planeHeat
  have hs : 0 < S := by linarith
  simp only [hs, ite_eq_left, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  ext y
  ring

end SigmaModel.FieldCouplingProof
