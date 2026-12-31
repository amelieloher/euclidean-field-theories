module

public import Phi44.Statements.S1314.Generator
import Phi44.Proofs.P1.Grad.Adjoint
import Phi44.Proofs.P1.Grad.Moments
import Mathlib.Analysis.Calculus.MeanValue

/-! Local moment estimates for the smooth cylinders of Lemma 13.2. -/

open MeasureTheory
open scoped ContDiff ENNReal

namespace Phi44.Proofs.Generator

private theorem dir_norm {n : ℕ} (s : Fin n → Site) (x : Site) :
    ‖(fun i => if s i = x then (1 : ℝ) else 0)‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro i
  split_ifs <;> simp

/-- The first two spin derivatives are continuous and uniformly bounded. -/
public theorem derivative_bounds {S : Finset Site} {F : Field → ℝ}
    (hF : IsBoundedSmoothCylinder F S) (x : Site) :
    Continuous (spinPartial F x) ∧ Continuous (spinPartial (spinPartial F x) x) ∧
    (∃ C₁, ∀ φ, ‖spinPartial F x φ‖ ≤ C₁) ∧
    (∃ C₂, ∀ φ, ‖spinPartial (spinPartial F x) x φ‖ ≤ C₂) := by
  obtain ⟨n, s, f, _, hf, hbounds, rfl⟩ := hF
  let v : Fin n → ℝ := fun i => if s i = x then 1 else 0
  let Q : Field → Fin n → ℝ := fun φ i => φ (s i)
  let d : (Fin n → ℝ) → ℝ := fun z => fderiv ℝ f z v
  have hQ : Continuous Q := continuous_pi fun i => continuous_apply (s i)
  have he : spinPartial (fun φ => f (Q φ)) x = d ∘ Q :=
    funext (Grad.spinPartial_cylinder_eq s f (hf.differentiable (by simp)) x)
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hd : ContDiff ℝ 1 d := hf'.clm_apply contDiff_const
  have he' : spinPartial (d ∘ Q) x = fun φ => fderiv ℝ (fderiv ℝ f) (Q φ) v v := by
    funext φ
    change spinPartial (fun η => d fun i => η (s i)) x φ = _
    rw [Grad.spinPartial_cylinder_eq s d (hd.differentiable one_ne_zero) x]
    change fderiv ℝ (fun z => fderiv ℝ f z v) (Q φ) v = _
    have h := (hf'.differentiable one_ne_zero (Q φ)).hasFDerivAt.clm_apply
      (hasFDerivAt_const v (Q φ))
    rw [h.fderiv]
    simp
  obtain ⟨C₁, h₁⟩ := hbounds 1 le_rfl
  obtain ⟨C₂, h₂⟩ := hbounds 2 (by decide)
  rw [he, he']
  refine ⟨hd.continuous.comp hQ, ?_, ⟨C₁, fun φ => ?_⟩, ⟨C₂, fun φ => ?_⟩⟩
  · exact (((hf'.continuous_fderiv one_ne_zero).comp hQ).clm_apply
      continuous_const).clm_apply continuous_const
  · exact ((fderiv ℝ f (Q φ)).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_left (dir_norm s x) (norm_nonneg _)).trans
        (by simpa only [mul_one, norm_iteratedFDeriv_one] using h₁ (Q φ)))
  · have hb : ‖fderiv ℝ (fderiv ℝ f) (Q φ)‖ ≤ C₂ := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact h₂ (Q φ)
    let A := fderiv ℝ (fderiv ℝ f) (Q φ)
    have hv : ‖v‖ ≤ 1 := dir_norm s x
    have H (a : ℝ) (ha : 0 ≤ a) : a * ‖v‖ ≤ a := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hv ha
    calc
      ‖A v v‖ ≤ ‖A v‖ * ‖v‖ := (A v).le_opNorm v
      _ ≤ ‖A v‖ := H _ (norm_nonneg _)
      _ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v
      _ ≤ ‖A‖ := H _ (norm_nonneg A)
      _ ≤ C₂ := hb

private theorem pi_norm_le_sum {n : ℕ} (z : Fin n → ℝ) : ‖z‖ ≤ ∑ i, ‖z i‖ := by
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2
  exact fun i => Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => norm_nonneg (z j))
    (Finset.mem_univ i)

private theorem local_norm_sum_memLp {g m : ℝ} {μ : Measure Field} (hμ : IsFreeState g m μ)
    {n : ℕ} (s : Fin n → Site) : MemLp (fun φ : Field => ∑ i, ‖φ (s i)‖) 2 μ := by
  refine memLp_finsetSum Finset.univ fun i _ => ?_
  simpa only [pow_one] using (Grad.spin_power_memLp hμ (s i) 1).norm

private theorem growth_bound {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hd : Differentiable ℝ f)
    {C : ℝ} (hD : ∀ z, ‖fderiv ℝ f z‖ ≤ C) (z : Fin n → ℝ) :
    ‖f z‖ ≤ ‖f 0‖ + C * ∑ i, ‖z i‖ := by
  have hC0 := (norm_nonneg (fderiv ℝ f 0)).trans (hD 0)
  have hz := (convex_univ : Convex ℝ (Set.univ : Set (Fin n → ℝ))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) (fun z _ => hD z) (Set.mem_univ (0 : Fin n → ℝ)) (Set.mem_univ z)
  rw [sub_zero] at hz
  calc
    ‖f z‖ = ‖f z - f 0 + f 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖f z - f 0‖ + ‖f 0‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [add_comm]
      exact add_le_add_right (hz.trans (mul_le_mul_of_nonneg_left (pi_norm_le_sum z) hC0)) _

private theorem cylinder_composition_memLp {μ : Measure Field} [IsFiniteMeasure μ]
    {n : ℕ} (s : Fin n → Site) (f : (Fin n → ℝ) → ℝ) (hd : Differentiable ℝ f)
    (hm : MemLp (fun φ : Field => ∑ i, ‖φ (s i)‖) 2 μ)
    (C : ℝ) (hD : ∀ z, ‖fderiv ℝ f z‖ ≤ C) :
    MemLp (fun φ : Field => f fun i => φ (s i)) 2 μ := by
  have hi : MemLp (fun φ : Field => ‖f 0‖ + C * ∑ i, ‖φ (s i)‖) 2 μ :=
    (memLp_const ‖f 0‖).add (hm.const_mul C)
  have he : Measurable (fun φ : Field => f fun i => φ (s i)) :=
    hd.continuous.measurable.comp (Measurable.of_eval fun i => measurable_pi_apply (s i))
  refine hi.mono' he.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun φ => growth_bound hd hD (fun i => φ (s i))

/-- The test function lies in (L^2), using bounded first derivative and the single-spin moments. -/
public theorem cylinder_memLp {g m : ℝ} {μ : Measure Field} (hμ : IsFreeState g m μ)
    {S : Finset Site} {F : Field → ℝ} (hF : IsBoundedSmoothCylinder F S) : MemLp F 2 μ := by
  let : IsProbabilityMeasure μ := hμ.1
  obtain ⟨n, s, f, _, hf, hb, rfl⟩ := hF
  obtain ⟨C, hC⟩ := hb 1 le_rfl
  exact cylinder_composition_memLp s f (hf.differentiable (by simp))
    (local_norm_sum_memLp hμ s) C (by simpa only [norm_iteratedFDeriv_one] using hC)

/-- All terms of the cylinder generator are square integrable under the critical law. -/
public theorem cylinder_generator_memLp {g : ℝ} (hμ : CriticalLawWellDefined g)
    {S : Finset Site} {F : Field → ℝ} (hF : IsBoundedSmoothCylinder F S) :
    MemLp (cylinderGenerator g S F) 2 (criticalLaw g) := by
  let μ := criticalLaw g
  let : IsProbabilityMeasure μ := hμ.isProbabilityMeasure_criticalLaw
  unfold cylinderGenerator
  refine memLp_finsetSum _ fun x _ => ?_
  obtain ⟨hc₁, hc₂, ⟨C₁, h₁⟩, ⟨C₂, h₂⟩⟩ := derivative_bounds hF x
  have hforce := Grad.singletonForce_memLp (hμ.isFreeState (criticalMass g)) 0 x
  have he (φ : Field) : latticeLaplacian φ x - criticalMass g * φ x - g * φ x ^ 3 =
      -Grad.singletonForce g (criticalMass g) 0 x φ := by
    rw [Grad.singletonForce_eq]
    ring
  simp only [he]
  refine (MemLp.of_bound hc₂.aestronglyMeasurable C₂ (Filter.Eventually.of_forall h₂)).add ?_
  have hi := hforce.neg.norm.const_mul C₁
  have hmeas : AEStronglyMeasurable (fun φ => -Grad.singletonForce g (criticalMass g) 0 x φ) μ :=
    ((Grad.singletonForce_continuous g (criticalMass g) 0 x).neg).aestronglyMeasurable
  apply hi.mono' (hmeas.mul hc₁.aestronglyMeasurable)
  filter_upwards with φ
  rw [Pi.mul_apply, norm_mul, mul_comm C₁]
  exact mul_le_mul_of_nonneg_left (h₁ _) (norm_nonneg _)

end Phi44.Proofs.Generator
