module

public import Phi44.Proofs.S1314.Generator.Graph
import Phi44.Proofs.P1.Grad.Adjoint
import Phi44.Proofs.P1.Grad.Moments

/-! Identification of the cylinder operator in the gradient form by Gibbs integration by parts. -/

open MeasureTheory
open scoped ENNReal ContDiff InnerProductSpace

namespace Phi44.Proofs.Generator

private theorem update_differentiable {n : ℕ} (s : Fin n → Site) (x : Site) (η : Field) :
    Differentiable ℝ (fun r : ℝ => fun i => Function.update η x r (s i)) := by
  apply differentiable_pi.2
  intro i
  by_cases hi : s i = x
  · simp only [hi, Function.update_self]
    exact differentiable_id
  · simp only [Function.update_of_ne hi]
    exact differentiable_const _

private theorem spin_fibre {G : Field → ℝ} (x : Site)
    (hd : ∀ η, Differentiable ℝ (fun r : ℝ => G (Function.update η x r))) (η : Field) (t : ℝ) :
    HasDerivAt (fun r => G (Function.update η x r))
      (spinPartial G x (Function.update η x t)) t := by
  have H := (hd η t).hasDerivAt.scomp_of_eq 0
    ((hasDerivAt_id (0 : ℝ)).const_add t) (by simp)
  have he : deriv (fun r => G (Function.update η x r)) t =
      spinPartial G x (Function.update η x t) := by
    unfold spinPartial
    simpa only [Function.comp_def, Function.update_self, Function.update_idem, one_smul, id_eq]
      using H.deriv.symm
  exact he ▸ (hd η t).hasDerivAt

private theorem partial_fibre {S : Finset Site} {F : Field → ℝ}
    (hF : IsBoundedSmoothCylinder F S) (x : Site) (η : Field) (t : ℝ) :
    HasDerivAt (fun r => spinPartial F x (Function.update η x r))
      (spinPartial (spinPartial F x) x (Function.update η x t)) t := by
  apply spin_fibre
  intro ψ
  obtain ⟨n, s, f, _, hf, _, rfl⟩ := hF
  let v : Fin n → ℝ := fun i => if s i = x then 1 else 0
  simp_rw [Grad.spinPartial_cylinder_eq s f (hf.differentiable (by simp))]
  have hd : ContDiff ℝ 1 (fun z => fderiv ℝ f z v) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  exact (hd.differentiable one_ne_zero).comp (update_differentiable s x ψ)

private theorem partial_outside {S : Finset Site} {F : Field → ℝ}
    (hF : IsBoundedSmoothCylinder F S) {x : Site} (hx : x ∉ S) (φ : Field) :
    spinPartial F x φ = 0 := by
  obtain ⟨n, s, f, hs, _, _, rfl⟩ := hF
  unfold spinPartial
  have he : (fun r : ℝ => f fun i => Function.update φ x (φ x + r) (s i)) =
      fun _ => f fun i => φ (s i) := by
    funext r
    congr 1
    funext i
    exact Function.update_of_ne (fun h : s i = x => hx (h ▸ hs i)) _ _
  rw [he, deriv_const]

private theorem coordinate_identity {g : ℝ} (hμ : CriticalLawWellDefined g)
    (hGibbs : IsGibbs g (criticalMass g) 0 (criticalLaw g))
    {S : Finset Site} {F : Field → ℝ} (hF : IsBoundedSmoothCylinder F S)
    (x : Site) (W : L2 (criticalLaw g)) (Wv : VecL2 (criticalLaw g))
    (hW : (W, Wv) ∈ gradGraph (criticalLaw g)) :
    let μ := criticalLaw g
    (∫ φ, (Wv φ : Site → ℝ) x * spinPartial F x φ ∂μ) =
      -(∫ φ, W φ * (spinPartial (spinPartial F x) x φ +
        (latticeLaplacian φ x - criticalMass g * φ x - g * φ x ^ 3) * spinPartial F x φ) ∂μ) := by
  let μ := criticalLaw g
  let : IsProbabilityMeasure μ := hGibbs.1
  let A := Grad.singletonForce g (criticalMass g) 0 x
  obtain ⟨hc₁, hc₂, ⟨C₁, h₁⟩, ⟨C₂, h₂⟩⟩ := derivative_bounds hF x
  have hD₁ : MemLp (spinPartial F x) 2 μ :=
    MemLp.of_bound hc₁.aestronglyMeasurable C₁ (Filter.Eventually.of_forall h₁)
  have hD₂ : MemLp (spinPartial (spinPartial F x) x) 2 μ :=
    MemLp.of_bound hc₂.aestronglyMeasurable C₂ (Filter.Eventually.of_forall h₂)
  have hAc : Continuous A := Grad.singletonForce_continuous g (criticalMass g) 0 x
  have hA : MemLp A 2 μ := Grad.singletonForce_memLp (hμ.isFreeState (criticalMass g)) 0 x
  have hmul : MemLp (fun φ => spinPartial F x φ * A φ) 2 μ := by
    apply (hA.norm.const_mul C₁).mono' (hc₁.mul hAc).aestronglyMeasurable
    filter_upwards with φ
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (h₁ _) (norm_nonneg _)
  have H := Grad.graph_adjoint hGibbs x
    (hμ.specification_isProbability (criticalMass g) 0 {x}) hAc.measurable
    (spinPartial F x) (spinPartial (spinPartial F x) x) hc₁.measurable hc₂.measurable
    (partial_fibre hF x) hD₁ hD₂ hmul W Wv hW
  dsimp only
  rw [H, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with φ
  change _ * (_ * A φ - _) = _
  unfold A
  rw [Grad.singletonForce_eq]
  ring

/-- The Gibbs integration-by-parts identity extends to the entire closed gradient graph. -/
public theorem cylinder_inclusion_of_gibbs {g : ℝ} (hμ : CriticalLawWellDefined g)
    (hGibbs : IsGibbs g (criticalMass g) 0 (criticalLaw g)) :
    criticalGeneratorCylinderCore g := by
  classical
  intro S F hF
  let μ := criticalLaw g
  let : IsProbabilityMeasure μ := hGibbs.1
  have hfree : IsFreeState g (criticalMass g) (criticalLaw g) := hμ.isFreeState (criticalMass g)
  obtain ⟨U, D, hUD, hU, hD⟩ := cylinder_in_graph hfree hF
  let L := cylinderGenerator g S F
  have hL : MemLp L 2 μ := cylinder_generator_memLp hμ hF
  let V := hL.toLp L
  refine ⟨U, V, hU, hL.coeFn_toLp, D, hUD, ?_⟩
  intro W Wv hW
  have ht (x : Site) :
      Integrable (fun φ => (Wv φ : Site → ℝ) x * spinPartial F x φ) μ := by
    obtain ⟨hc, _, ⟨C, hC⟩, _⟩ := derivative_bounds hF x
    have h := MemLp.of_bound (μ := μ) (p := 2) hc.aestronglyMeasurable C
      (Filter.Eventually.of_forall hC)
    exact ((lp.evalCLM ℝ (fun _ : Site => ℝ) 2 x).comp_memLp Wv).integrable_mul h
  have hleft : ⟪Wv, D⟫_ℝ = ∑ x ∈ S, ∫ φ, (Wv φ : Site → ℝ) x * spinPartial F x φ ∂μ := by
    rw [L2.inner_def, ← integral_finsetSum _ (fun x _ => ht x)]
    apply integral_congr_ae
    filter_upwards [hD] with φ hφ
    rw [lp.inner_eq_tsum, tsum_eq_sum (s := S)]
    · apply Finset.sum_congr rfl
      intro x _
      rw [RCLike.inner_apply', RCLike.conj_to_real, hφ x]
    · intro x hx
      rw [RCLike.inner_apply', RCLike.conj_to_real, hφ x, partial_outside hF hx, mul_zero]
  let Lx (x : Site) (φ : Field) := spinPartial (spinPartial F x) x φ +
    (latticeLaplacian φ x - criticalMass g * φ x - g * φ x ^ 3) * spinPartial F x φ
  have hLx (x : Site) :
      Integrable (fun φ => W φ * Lx x φ) μ := by
    obtain ⟨hc₁, hc₂, ⟨C₁, h₁⟩, ⟨C₂, h₂⟩⟩ := derivative_bounds hF x
    let A := Grad.singletonForce g (criticalMass g) 0 x
    have hAc : Continuous A := Grad.singletonForce_continuous g (criticalMass g) 0 x
    have hA : MemLp A 2 μ := Grad.singletonForce_memLp (hμ.isFreeState (criticalMass g)) 0 x
    have hmul : MemLp (fun φ => -A φ * spinPartial F x φ) 2 μ := by
      apply (hA.neg.norm.const_mul C₁).mono' (hAc.neg.mul hc₁).aestronglyMeasurable
      filter_upwards with φ
      rw [Pi.mul_apply, norm_mul, mul_comm C₁]
      exact mul_le_mul_of_nonneg_left (h₁ _) (norm_nonneg _)
    have h₂' : MemLp (spinPartial (spinPartial F x) x) 2 μ :=
      MemLp.of_bound hc₂.aestronglyMeasurable C₂ (Filter.Eventually.of_forall h₂)
    have he (φ : Field) :
        latticeLaplacian φ x - criticalMass g * φ x - g * φ x ^ 3 = -A φ := by
      unfold A
      rw [Grad.singletonForce_eq]
      ring
    have hp : MemLp (Lx x) 2 μ := by
      unfold Lx
      simp only [he]
      exact h₂'.add hmul
    exact (Lp.memLp W).integrable_mul hp
  have hright : ⟪W, V⟫_ℝ = ∑ x ∈ S, ∫ φ, W φ * Lx x φ ∂μ := by
    rw [L2.inner_def, ← integral_finsetSum _ (fun x _ => hLx x)]
    apply integral_congr_ae
    filter_upwards [hL.coeFn_toLp] with φ hφ
    rw [RCLike.inner_apply', RCLike.conj_to_real]
    change W φ * V φ = _
    rw [hφ]
    change W φ * (∑ x ∈ S, Lx x φ) = _
    exact Finset.mul_sum _ _ _
  have hid : ⟪Wv, D⟫_ℝ = -⟪W, V⟫_ℝ := by
    calc
      _ = _ := hleft
      _ = ∑ x ∈ S, -(∫ φ, W φ * Lx x φ ∂μ) :=
        Finset.sum_congr rfl fun x _ => coordinate_identity hμ hGibbs hF x W Wv hW
      _ = _ := by rw [Finset.sum_neg_distrib, hright]
  rw [one_mul, inner_sub_right, hid]
  exact neg_add_eq_sub _ _

end Phi44.Proofs.Generator
