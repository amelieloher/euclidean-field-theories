module

public import SigmaModel.Proofs.Bg.Lattice.HeatDerivatives.Time
public import SigmaModel.Proofs.FieldLimit.Weights.JetBounds
public import SigmaModel.Proofs.FieldLimit.Resolvent.Laplacian
public import SigmaModel.Defs.FieldLimit.Samples
import all SigmaModel.Proofs.Bg.Lattice.HeatDerivatives.Time
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! # The heat profiles and positive Laplacian in L8186–L8196. -/

public section

open MeasureTheory Set InnerProductSpace Metric
open scoped ENNReal

namespace SigmaModel.FieldCouplingProof

noncomputable local instance : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) := inferInstance
noncomputable local instance : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) := inferInstance

/-- The positive Laplacian is a fixed continuous linear contraction of the
second Fréchet derivative. -/
noncomputable def laplacianTrace : (E2 →L[ℝ] E2 →L[ℝ] ℝ) →L[ℝ] ℝ :=
  -∑ i : Fin 2, (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 2) ℝ i)).comp
    (ContinuousLinearMap.apply ℝ (E2 →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ i))

theorem fieldLap_eq_trace (f : E2 → ℝ) :
    fieldLap f = laplacianTrace ∘ fderiv ℝ (fderiv ℝ f) := by
  unfold fieldLap
  rw [laplacianWithin_univ, laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  ext x
  simp [laplacianTrace, Fin.sum_univ_two, iteratedFDeriv_two_apply]

theorem fieldLap_jet_bound {f : E2 → ℝ} {j : ℕ} (hf : ContDiff ℝ (j + 2 : ℕ) f)
    (x : E2) :
    ‖iteratedFDeriv ℝ j (fieldLap f) x‖ ≤
      ‖laplacianTrace‖ * ‖iteratedFDeriv ℝ (j + 2) f x‖ := by
  rw [fieldLap_eq_trace]
  have hc : ContDiff ℝ (j : ℕ) (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := (j + 1 : ℕ)) (by exact_mod_cast (le_refl (j + 2)))).fderiv_right
      (by exact_mod_cast (le_refl (j + 1)))
  have h := laplacianTrace.norm_iteratedFDeriv_comp_left (x := x) hc.contDiffAt
    (le_refl (j : WithTop ℕ∞))
  rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv] at h
  exact h

theorem fieldLap_contDiff {f : E2 → ℝ} {j : ℕ} (hf : ContDiff ℝ (j + 2 : ℕ) f) :
    ContDiff ℝ j (fieldLap f) := by
  unfold fieldLap
  rw [laplacianWithin_univ]
  exact (FieldResolvent.contDiff_laplacian (by exact_mod_cast hf)).neg

/-- Passing from the compact square support in the profile statement to the
weighted jets of L7892. -/
theorem profile_weighted_jet {J : ℕ} {A K : ℝ} (hA : 0 < A)
    {f : Fin J → E2 → ℝ} (hf : IsFieldProfiles A K f) (i : Fin J) :
    ∀ j ≤ 10, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j (f i) x‖ ≤
      (1 + 2 * A) ^ 8 * K := by
  have hr (x : E2) (hx : f i x ≠ 0) : ‖x‖ ≤ 2 * A := by
    have hsq (k : Fin 2) : x k ^ 2 ≤ A ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf.2.2.2.1 i x hx k) 2
    have hn := EuclideanSpace.norm_sq_eq x
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hn
    exact (sq_le_sq₀ (norm_nonneg x) (by positivity)).1 (by
      nlinarith [hsq 0, hsq 1, sq_nonneg A])
  have hs : tsupport (f i) ⊆ Metric.closedBall 0 (2 * A) :=
    closure_minimal (fun x hx => mem_closedBall_zero_iff.mpr (hr x hx)) isClosed_closedBall
  intro j hj x
  by_cases hx : ‖x‖ ≤ 2 * A
  · gcongr
    exact hf.2.2.2.2 i j hj x
  · have hz : iteratedFDeriv ℝ j (f i) x = 0 := by
      by_contra h
      exact hx (mem_closedBall_zero_iff.mp (hs (support_iteratedFDeriv_subset j h)))
    rw [hz, norm_zero, mul_zero]
    exact mul_nonneg (by positivity) (by linarith [hf.2.1])

/-- The positive Laplacian commutes with the heat operators on the smooth
bounded profiles used on the window. -/
theorem fieldLap_planeHeat {f : E2 → ℝ} (hf : ContDiff ℝ 6 f)
    {B : ℝ} (hB : ∀ j ≤ 6, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    fieldLap (planeHeat t f) = planeHeat t (fieldLap f) := by
  ext x
  change -laplacianWithin (planeHeat t f) univ x = planeHeat t (fieldLap f) x
  rw [Bg.HeatDerivatives.scaled_laplacian hf hB ht,
    Bg.HeatDerivatives.planeHeat_eq_scaled _ _ ht]
  simp only [fieldLap, Pi.neg_apply, mul_neg, integral_neg]

/-- The shifted profile required by the resolvent has a uniform weighted jet
bound of order four in terms of the original order-six bound. -/
theorem profile_shifted_jet {f : E2 → ℝ} {A : ℝ} (hf : ContDiff ℝ 6 f)
    (hA : 0 ≤ A) (hb : ∀ i ≤ 6, ∀ x,
      (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ i f x‖ ≤ A) :
    ContDiff ℝ 4 (f + fieldLap f) ∧
      fieldJet 4 (f + fieldLap f) ≤ ENNReal.ofReal (5 * (1 + ‖laplacianTrace‖) * A) := by
  have hlap : ContDiff ℝ 4 (fieldLap f) := fieldLap_contDiff (j := 4) (by exact_mod_cast hf)
  have hf₄ : ContDiff ℝ 4 f := hf.of_le (by norm_num)
  refine ⟨hf₄.add hlap, ?_⟩
  have h := fieldJet_le_of_pointwise (j := 4) (f := f + fieldLap f)
    (A := (1 + ‖laplacianTrace‖) * A) (by positivity) ?_
  · exact h.trans_eq (by push_cast; congr 1; ring)
  · intro i hi x
    have hi' : i + 2 ≤ 6 := by omega
    have hfi : ContDiff ℝ (i : ℕ) f := hf.of_le (by exact_mod_cast (show i ≤ 6 by omega))
    have hli : ContDiff ℝ (i : ℕ) (fieldLap f) := hlap.of_le (by exact_mod_cast hi)
    rw [iteratedFDeriv_add hfi hli]
    let w := (1 + ‖x‖) ^ 8
    change w * ‖iteratedFDeriv ℝ i f x + iteratedFDeriv ℝ i (fieldLap f) x‖ ≤
      (1 + ‖laplacianTrace‖) * A
    calc
      _ ≤ w * (‖iteratedFDeriv ℝ i f x‖ + ‖iteratedFDeriv ℝ i (fieldLap f) x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ ≤ w * (‖iteratedFDeriv ℝ i f x‖ +
          ‖laplacianTrace‖ * ‖iteratedFDeriv ℝ (i + 2) f x‖) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (fieldLap_jet_bound (hf.of_le (by exact_mod_cast hi')) x)) (by positivity)
      _ ≤ _ := by
        rw [mul_add, mul_left_comm w]
        exact (add_le_add (hb i (by omega) x)
          (mul_le_mul_of_nonneg_left (hb (i + 2) hi' x) (norm_nonneg _))).trans_eq (by ring)

end SigmaModel.FieldCouplingProof
