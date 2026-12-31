module

public import Phi44.Defs.P1.Continuum
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Uniqueness of the continuum Gaussian law used in the covariance comparison at paper line 3399. -/

public noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

namespace Phi44.Proofs.W2

variable {s : ℝ} {Q : Set (Fin 4 → ℝ)}

private theorem finiteEvaluationLaw {ν : ℝ} {P M : Measure (SobolevDual s Q)}
    (hP : IsContinuumGFFLaw ν P) (hM : IsContinuumGFFLaw ν M) (I : Finset (TestFn Q)) :
    P.map (fun U => I.restrict (evalDual U)) = M.map (fun U => I.restrict (evalDual U)) := by
  let E := EuclideanSpace ℝ I
  let e : (I → ℝ) ≃ᵐ E := MeasurableEquiv.toLp 2 (I → ℝ)
  let F (U : SobolevDual s Q) := I.restrict (evalDual U)
  let J := e ∘ F
  have hF : Measurable F := Measurable.of_eval fun i => (measurable_pi_apply i.1).comp measurable_evalDual
  have hJ : Measurable J := e.measurable.comp hF
  have : IsProbabilityMeasure P := hP.1
  have : IsProbabilityMeasure M := hM.1
  have h : P.map J = M.map J := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_map_eq_charFun_map_inner_one hJ.aemeasurable,
      charFun_map_eq_charFun_map_inner_one hJ.aemeasurable]
    let v : TestFn Q := ∑ i : I, t i • i.1
    have he (U : SobolevDual s Q) : ⟪J U, t⟫ = U.1 v := by
      let L : TestFn Q →ₗ[ℝ] ℝ := U.2.1.mk' U.1
      change ⟪(WithLp.toLp 2 (I.restrict (evalDual U)) : E), t⟫ = L v
      rw [PiLp.inner_apply, show v = ∑ i : I, t i • i.1 from rfl, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, Real.inner_apply]
      change U.1 i * t i = t i * U.1 i
      exact mul_comm _ _
    simp_rw [he]
    rw [hP.2 v, hM.2 v]
  have hcomp : e.symm ∘ J = F := by
    funext U
    exact e.symm_apply_apply (F U)
  have heP : (P.map J).map e.symm = P.map F := by
    rw [Measure.map_map e.symm.measurable hJ, hcomp]
  have heM : (M.map J).map e.symm = M.map F := by
    rw [Measure.map_map e.symm.measurable hJ, hcomp]
  rw [← heP, ← heM, h]

/-- The evaluation σ-algebra and Gaussian one-dimensional laws determine
the entire law on the Sobolev dual by finite-dimensional characteristic functions. -/
theorem continuumGFFLaw_unique {ν : ℝ} {P M : Measure (SobolevDual s Q)}
    (hP : IsContinuumGFFLaw ν P) (hM : IsContinuumGFFLaw ν M) : P = M := by
  let f := evalDual (s := s) (Q := Q)
  have hf : Measurable f := measurable_evalDual
  have : IsProbabilityMeasure P := hP.1
  have : IsProbabilityMeasure M := hM.1
  have hmap : P.map f = M.map f := by
    refine ext_of_generate_finite (measurableCylinders (fun _ : TestFn Q => ℝ))
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun S hS => ?_) (by simp)
    obtain ⟨I, A, hA, rfl⟩ := (mem_measurableCylinders _).mp hS
    have hm : Measurable (fun z : TestFn Q → ℝ => I.restrict z) :=
      Measurable.of_eval fun i => measurable_pi_apply i.1
    unfold cylinder
    rw [Measure.map_apply hf (hm hA), Measure.map_apply hf (hm hA)]
    have he := congrArg (fun m : Measure (I → ℝ) => m A) (finiteEvaluationLaw hP hM I)
    change (P.map ((fun z => I.restrict z) ∘ f)) A = (M.map ((fun z => I.restrict z) ∘ f)) A at he
    rwa [Measure.map_apply (hm.comp hf) hA, Measure.map_apply (hm.comp hf) hA] at he
  ext S hS
  have hS' : MeasurableSet[(inferInstance : MeasurableSpace (TestFn Q → ℝ)).comap f] S := hS
  obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS'
  have he := congrArg (fun m : Measure (TestFn Q → ℝ) => m A) hmap
  rwa [Measure.map_apply hf hA, Measure.map_apply hf hA] at he

end Phi44.Proofs.W2
