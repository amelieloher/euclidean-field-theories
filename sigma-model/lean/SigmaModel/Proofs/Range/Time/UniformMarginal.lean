module

public import SigmaModel.Proofs.Bg.Forms.HaarAverage.Orbit
public import SigmaModel.Proofs.Bg.Sphere.Group.Haar

/-! Uniform sphere marginal of a rotation-invariant probability, P2:L6616.
The matrix action and Haar averaging argument follow Bg/Forms/HaarAverage/Orbit.lean. -/

public section

open MeasureTheory
open scoped Matrix ENNReal InnerProductSpace

namespace SigmaModel.RelaxTime

open Bg Bg.HaarAverage

private theorem rotation_norm {n : ℕ} (g : Rotation n) (v : Amb n) :
    ‖Matrix.toEuclideanLin g.1 v‖ = ‖v‖ := by
  apply (LinearMap.norm_map_iff_inner_map_map _).2 _ v
  intro x y
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hg := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 g.2).1
  change inner ℝ x ((Matrix.toEuclideanLin g.1ᵀ ∘ₗ Matrix.toEuclideanLin g.1) y) = _
  rw [← Matrix.toLpLin_mul_same, hg, Matrix.toLpLin_one, LinearMap.id_apply]

private noncomputable def rotationIsometry {n : ℕ} (g : Rotation n) : Amb n ≃ₗᵢ[ℝ] Amb n where
  toLinearEquiv := LinearEquiv.ofLinearMap (Matrix.toEuclideanLin g.1)
    (Matrix.toEuclideanLin g⁻¹.1)
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← rotation_mul_apply, mul_inv_cancel]
      simp [Matrix.toLpLin_one])
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← rotation_mul_apply, inv_mul_cancel]
      simp [Matrix.toLpLin_one])
  norm_map' := rotation_norm g

private theorem continuous_rotate {n : ℕ} :
    Continuous (fun z : Rotation n × Sph n => rotate z.1 z.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun z : Rotation n × Sph n => Matrix.toEuclideanLin z.1.1 (z.2 : Amb n))
  let L₀ : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] (Amb n →L[ℝ] Amb n) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  let L := L₀.toLinearMap.toContinuousLinearMap
  exact (L.continuous.comp (continuous_subtype_val.comp continuous_fst)).clm_apply
    (continuous_subtype_val.comp continuous_snd)

/-- A rotation-invariant probability on the sphere equals normalized sphere area. -/
theorem sphere_eq_uniform_of_rotation_invariant {n : ℕ} (hn : 2 ≤ n)
    (ν : Measure (Sph n)) [IsProbabilityMeasure ν]
    (hν : ∀ A : Amb n ≃ₗᵢ[ℝ] Amb n, Measure.map (rotSpin A) ν = ν) :
    ν = sphUnif n := by
  let G := Rotation n
  let : CompactSpace G := RotationGroupCompact.proof n
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  let : SecondCountableTopology G :=
    TopologicalSpace.secondCountableTopology_induced _ (Matrix (Fin n) (Fin n) ℝ) Subtype.val
  obtain ⟨ρ, hρ, _, hright, _⟩ := RotationGroup.proof n
  let : IsProbabilityMeasure ρ := hρ
  let : ρ.IsMulRightInvariant := hright
  apply Measure.ext
  intro s hs
  let f : Sph n → ℝ≥0∞ := s.indicator fun _ => 1
  have hf : Measurable f := measurable_const.indicator hs
  have hrot (g : G) : ∫⁻ q, f (rotate g q) ∂ν = ∫⁻ q, f q ∂ν := by
    have hm : MeasurePreserving (rotate g) ν ν := by
      refine ⟨(continuous_rotate.comp (continuous_const.prodMk continuous_id)).measurable, ?_⟩
      exact hν (rotationIsometry g)
    exact hm.lintegral_comp hf
  have horbit (q : Sph n) : ∫⁻ g, f (rotate g q) ∂ρ = ∫⁻ q, f q ∂sphUnif n :=
    (orbit_measurePreserving hn ρ q).lintegral_comp hf
  have hswap := lintegral_lintegral_swap (μ := ρ) (ν := ν)
    (f := fun g q => f (rotate g q)) (hf.comp continuous_rotate.measurable).aemeasurable
  simp only [hrot, horbit, lintegral_const, measure_univ, mul_one] at hswap
  simpa only [f, lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ,
    one_mul] using hswap

end SigmaModel.RelaxTime
