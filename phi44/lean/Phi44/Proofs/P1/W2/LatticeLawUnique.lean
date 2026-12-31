module

public import Phi44.Defs.P1.GaussianCoupling
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.MeasureTheory.Constructions.Cylinders

/-! The finite-pairing covariance description determines the lattice
Gaussian law used in Theorem C and paper line 3399. -/

public noncomputable section

open MeasureTheory ProbabilityTheory Set WithLp
open scoped RealInnerProductSpace

namespace Phi44.Proofs.W2

private theorem finiteSum_finsuppPairing (I : Finset Site) (t : I → ℝ) :
    ∃ v : Site →₀ ℝ, ∀ φ : Field, finsuppPairing v φ = ∑ i : I, t i * φ i := by
  classical
  let v : Site →₀ ℝ := Finsupp.onFinset I
    (fun x => if h : x ∈ I then t ⟨x, h⟩ else 0)
    (fun x h => by by_contra hn; exact h (dite_eq_right hn))
  refine ⟨v, fun φ => ?_⟩
  have hv : v.support ⊆ I := Finsupp.support_onFinset_subset
  unfold finsuppPairing Finsupp.sum
  trans ∑ i ∈ I, v i * φ i
  · apply Finset.sum_subset hv
    intro i _ hi
    simp only [Finsupp.notMem_support_iff.mp hi, zero_mul]
  · rw [← Finset.sum_coe_sort I]
    exact Finset.sum_congr rfl fun i _ => by
      have hi : (i : Site) ∈ I := i.property
      simp only [v, Finsupp.onFinset_apply, dite_eq_left hi]

private theorem finiteLatticeLaw {K : Site → Site → ℝ} {P M : Measure Field}
    (hP : IsCenteredGaussianField P K) (hM : IsCenteredGaussianField M K) (I : Finset Site) :
    P.map (fun φ => I.restrict φ) = M.map (fun φ => I.restrict φ) := by
  let E := EuclideanSpace ℝ I
  let F (φ : Field) := I.restrict φ
  let e := MeasurableEquiv.toLp 2 (I → ℝ)
  let J (φ : Field) : E := e (F φ)
  have hF : Measurable F := Measurable.of_eval fun i => measurable_pi_apply i.1
  have hJ : Measurable J := e.measurable.comp hF
  let _ : IsProbabilityMeasure P := hP.1
  let _ : IsProbabilityMeasure M := hM.1
  have h : P.map J = M.map J := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_map_eq_charFun_map_inner_one hJ.aemeasurable,
      charFun_map_eq_charFun_map_inner_one hJ.aemeasurable]
    obtain ⟨v, hv⟩ := finiteSum_finsuppPairing I (ofLp t)
    have he (φ : Field) : ⟪J φ, t⟫ = finsuppPairing v φ := by
      rw [hv, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Real.inner_apply]
        change φ i * t i = t i * φ i
        exact mul_comm _ _
    simp_rw [he, (hP.2.2 v).2, (hM.2.2 v).2]
  have hcomp : e.symm ∘ J = F := funext fun φ => e.symm_apply_apply (F φ)
  have heP : (P.map J).map e.symm = P.map F := by
    rw [Measure.map_map e.symm.measurable hJ, hcomp]
  have heM : (M.map J).map e.symm = M.map F := by
    rw [Measure.map_map e.symm.measurable hJ, hcomp]
  rw [← heP, ← heM, h]

/-- Every law on lattice fields with the same centered Gaussian covariance
agrees on all measurable sets. -/
theorem centeredGaussianField_unique {K : Site → Site → ℝ} {P M : Measure Field}
    (hP : IsCenteredGaussianField P K) (hM : IsCenteredGaussianField M K) : P = M := by
  let _ : IsProbabilityMeasure P := hP.1
  let _ : IsProbabilityMeasure M := hM.1
  refine ext_of_generate_finite (measurableCylinders (fun _ : Site => ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun S hS => ?_) (by simp)
  obtain ⟨I, A, hA, rfl⟩ := (mem_measurableCylinders _).mp hS
  have hm : Measurable (fun z : Field => I.restrict z) :=
    Measurable.of_eval fun i => measurable_pi_apply i.1
  have he := congrArg (fun m : Measure (I → ℝ) => m A) (finiteLatticeLaw hP hM I)
  rwa [Measure.map_apply hm hA, Measure.map_apply hm hA] at he

end Phi44.Proofs.W2
