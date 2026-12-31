module

public import Phi44Eps.Statements.S1112.CutoffFacts
import Phi44Eps.Proofs.S10.Calculus.Signed
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Uniqueness of the transform on pinned configurations

Paper lines 4473–4476 and 4482–4486. The equations are stated at frequencies
whose sum is zero. On configurations pinned at the first point, these
frequencies include every linear form that is needed for uniqueness.
-/

open MeasureTheory Set Finset
open scoped ENNReal RealInnerProductSpace

namespace Phi44Eps.Proofs.Bounds

private theorem exists_phase {m : ℕ} [NeZero m] (L : StrongDual ℝ (Fin m → Space)) :
    ∃ q : Fin m → Space, ∑ i, q i = 0 ∧ ∀ z, z 0 = 0 → ∑ i, ⟪q i, z i⟫ = L z := by
  classical
  let v : Fin m → Space := fun i => (InnerProductSpace.toDual ℝ Space).symm (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin m => Space) i))
  let q := Function.update v 0 (-∑ i ∈ univ.erase 0, v i)
  have hv (z : Fin m → Space) : ∑ i, ⟪v i, z i⟫ = L z := by
    simp only [v, InnerProductSpace.toDual_symm_apply, L.sum_comp_single]
  refine ⟨q, ?_, ?_⟩
  · rw [← sum_erase_add _ _ (mem_univ (0 : Fin m)), show q 0 = -∑ i ∈ univ.erase 0, v i from Function.update_self _ _ _]
    have he : ∑ i ∈ univ.erase 0, q i = ∑ i ∈ univ.erase 0, v i := sum_congr rfl fun i hi => Function.update_of_ne (mem_erase.mp hi).1 _ _
    rw [he, add_neg_cancel]
  · intro z hz
    rw [← hv z]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i = 0
    · subst i; simp [hz]
    · rw [show q i = v i from Function.update_of_ne h _ _]

private theorem sin_integral_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] (μ : SignedMeasure X) (hμ : μ.map (fun x => -x) = μ) (L : StrongDual ℝ X) :
    ∫ᵛ x, Real.sin (L x) ∂•μ = 0 := by
  have := KernelNorm.isFiniteMeasure_variation μ
  have hc : Continuous (fun x => Real.sin (L (-x))) := Real.continuous_sin.comp (L.continuous.comp continuous_neg)
  have hi : Integrable (fun x => Real.sin (L (-x))) μ.variation := .of_bound hc.aestronglyMeasurable 1 (.of_forall fun _ => Real.abs_sin_le_one _)
  have hh : ∫ᵛ x, Real.sin (L x) ∂•μ.map (fun x => -x) = ∫ᵛ x, Real.sin (L (-x)) ∂•μ :=
    VectorMeasure.integral_map measurable_neg (by fun_prop) hi
  rw [hμ] at hh
  simp only [map_neg, Real.sin_neg, VectorMeasure.integral_fun_neg] at hh
  linarith

public theorem config_fourier_unique {m : ℕ} [NeZero m] (μ ν : SignedMeasure (Fin m → Space))
    (heμ : μ.map (fun z => -z) = μ) (heν : ν.map (fun z => -z) = ν)
    (hpμ : ∀ᵐ z ∂μ.variation, z 0 = 0) (hpν : ∀ᵐ z ∂ν.variation, z 0 = 0)
    (h : ∀ q : Fin m → Space, ∑ i, q i = 0 → signedConfigFourier μ q = signedConfigFourier ν q) : μ = ν := by
  have := KernelNorm.isFiniteMeasure_variation μ
  have := KernelNorm.isFiniteMeasure_variation ν
  let a := μ.toJordanDecomposition.posPart + ν.toJordanDecomposition.negPart
  let b := ν.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart
  have ha : IsFiniteMeasure a := by dsimp [a]; infer_instance
  have hb : IsFiniteMeasure b := by dsimp [b]; infer_instance
  have hcos (L : StrongDual ℝ (Fin m → Space)) : ∫ᵛ z, Real.cos (L z) ∂•μ = ∫ᵛ z, Real.cos (L z) ∂•ν := by
    obtain ⟨q, hq, hphase⟩ := exists_phase L
    calc
      _ = signedConfigFourier μ q := VectorMeasure.integral_congr_ae (hpμ.mono fun z hz => congrArg Real.cos (hphase z hz).symm)
      _ = signedConfigFourier ν q := h q hq
      _ = _ := VectorMeasure.integral_congr_ae (hpν.mono fun z hz => congrArg Real.cos (hphase z hz))
  have hsine (L : StrongDual ℝ (Fin m → Space)) : ∫ᵛ z, Real.sin (L z) ∂•μ = ∫ᵛ z, Real.sin (L z) ∂•ν :=
    (sin_integral_zero μ heμ L).trans (sin_integral_zero ν heν L).symm
  have hsplit {f : (Fin m → Space) → ℝ} (hf : Continuous f) (hfb : ∀ x, |f x| ≤ 1) (he : ∫ᵛ z, f z ∂•μ = ∫ᵛ z, f z ∂•ν) :
      ∫ z, f z ∂a = ∫ z, f z ∂b := by
    have hi (κ : Measure (Fin m → Space)) [IsFiniteMeasure κ] : Integrable f κ := .of_bound hf.aestronglyMeasurable 1 (.of_forall hfb)
    rw [KernelNorm.integral_jordan μ (hi _), KernelNorm.integral_jordan ν (hi _)] at he
    rw [show a = μ.toJordanDecomposition.posPart + ν.toJordanDecomposition.negPart from rfl, show b = ν.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart from rfl,
      integral_add_measure (hi _) (hi _), integral_add_measure (hi _) (hi _)]
    linarith only [he]
  have hab : a = b := by
    apply Measure.ext_of_charFunDual
    funext L
    have hI (ρ : Measure (Fin m → Space)) [IsFiniteMeasure ρ] : Integrable (fun z => Complex.exp ((L z : ℂ) * Complex.I)) ρ :=
      .of_bound (by fun_prop) 1 (.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
    rw [charFunDual_apply, charFunDual_apply]
    apply Complex.ext
    · have h1 := integral_re (hI a)
      have h2 := integral_re (hI b)
      simp only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] at h1 h2
      rw [← h1, ← h2]
      exact hsplit (by fun_prop) (fun _ => Real.abs_cos_le_one _) (hcos L)
    · have h1 := integral_im (hI a)
      have h2 := integral_im (hI b)
      simp only [RCLike.im_to_complex, Complex.exp_ofReal_mul_I_im] at h1 h2
      rw [← h1, ← h2]
      exact hsplit (by fun_prop) (fun _ => Real.abs_sin_le_one _) (hsine L)
  apply VectorMeasure.ext
  intro E hE
  have hh := congrArg (fun (κ : Measure (Fin m → Space)) => κ.real E) hab
  change (μ.toJordanDecomposition.posPart + ν.toJordanDecomposition.negPart).real E = (ν.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart).real E at hh
  rw [measureReal_add_apply, measureReal_add_apply] at hh
  rw [μ.apply_eq_posPart_real_sub_negPart_real hE, ν.apply_eq_posPart_real_sub_negPart_real hE]
  linarith only [hh]

end Phi44Eps.Proofs.Bounds
