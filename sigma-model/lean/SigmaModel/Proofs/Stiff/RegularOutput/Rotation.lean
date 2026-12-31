module

public import SigmaModel.Defs.Stiff.Input
import SigmaModel.Proofs.Compact.PassExtension.Rotation
import SigmaModel.Proofs.Compact.Minimum.Chart
import SigmaModel.Proofs.Bg.Sphere.Group.Uniform

/-!
# Rotation invariance of the regular output
The fine-spin substitution preserves the regular integral, P2:L2382 and P2:L2481.
-/

public section

open MeasureTheory Set SigmaModel.Compact SigmaModel.Stiff SigmaModel.CompactMinimumTools

namespace SigmaModel.RegularOutput

private theorem rotation_measurableEmbedding {X : Type} [Fintype X] {n : ℕ}
    (r : Amb n ≃ₗᵢ[ℝ] Amb n) :
    MeasurableEmbedding (rotConfig r : Config X n → Config X n) := by
  have hc (a : Amb n ≃ₗᵢ[ℝ] Amb n) : Continuous (rotConfig a : Config X n → Config X n) := by
    apply continuous_pi
    intro x
    exact (a.continuous.comp (continuous_subtype_val.comp (continuous_apply x))).subtype_mk _
  let e : Config X n ≃ᵐ Config X n :=
    { toFun := rotConfig r
      invFun := rotConfig r.symm
      left_inv := fun q => by
        funext x
        exact Subtype.ext (r.symm_apply_apply (q x : Amb n))
      right_inv := fun q => by
        funext x
        exact Subtype.ext (r.apply_symm_apply (q x : Amb n))
      measurable_toFun := (hc r).measurable
      measurable_invFun := (hc r.symm).measurable }
  exact e.measurableEmbedding

private theorem integrand_rotate {g : Grid} {d j : ℕ} (D : ConditionalData g d)
    (hU : ∀ r : Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1), ∀ q ∈ chart D.tests.τ,
      D.incoming.U (rotConfig r q) = D.incoming.U q)
    (hS : g.LocalCentres D.tests.τ j D.centres)
    (hZ : ∀ p ∈ D.HistoryDomain, ∀ r : Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1),
      D.Z (rotConfig r p.1, rotConfig r p.2) = D.Z p)
    (r : Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1))
    {q : Config g.X (d+1)} {V : Config g.Y (d+1)}
    (hq : q ∈ chart D.tests.τ) (hV : V ∈ chart (4 * D.tests.τ)) :
    g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z
      (rotConfig r q) (rotConfig r V) =
    g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V := by
  have hz := hZ (q, V) ⟨hq, hV⟩ r
  unfold Grid.regularIntegrand
  rw [hU r q hq, hS.1 V hV r, hz]
  simp only [Grid.Wzero, Tests.Dres, CompactPass.noise_rotate, CompactPass.residual_rotate]

/-- Invariance of the regular free energy under simultaneous rotation of all output spins. -/
theorem output_rotate {g : Grid} {d j : ℕ} (D : ConditionalData g d) {θ : ℝ}
    (hU : ∀ r : Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1), ∀ q ∈ chart D.tests.τ,
      D.incoming.U (rotConfig r q) = D.incoming.U q)
    (hS : g.LocalCentres D.tests.τ j D.centres)
    (hZ : ∀ p ∈ D.HistoryDomain, ∀ r : Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1),
      D.Z (rotConfig r p.1, rotConfig r p.2) = D.Z p)
    (r : Amb (d+1) ≃ₗᵢ[ℝ] Amb (d+1))
    (V : Config g.Y (d+1)) (hV : V ∈ chart (4 * D.tests.τ)) :
    D.output θ (rotConfig r V) = D.output θ V := by
  unfold ConditionalData.output Grid.nextEnergy Grid.regularFactor
  congr 2
  apply congrArg Real.log
  let A : Set (Config g.X (d+1)) := chart D.tests.τ
  have hpre : rotConfig r ⁻¹' A = A := by
    ext q
    simp only [mem_preimage, A, chart, mem_ofPred_eq, CompactPass.chord_rotate]
  have hμ : MeasurePreserving (rotConfig r : Config g.X (d+1) → Config g.X (d+1))
      (productUnif g.X (d+1)) (productUnif g.X (d+1)) :=
    Bg.ProductRotation.proof (d+1) (fun _ : g.X => r)
  have hμA := hμ.restrict_preimage (isOpen_chart D.tests.τ).measurableSet
  change MeasurePreserving (rotConfig r) ((productUnif g.X (d+1)).restrict (rotConfig r ⁻¹' A))
    ((productUnif g.X (d+1)).restrict A) at hμA
  rw [hpre] at hμA
  rw [← hμA.integral_comp (rotation_measurableEmbedding r)]
  apply setIntegral_congr_fun (isOpen_chart D.tests.τ).measurableSet
  intro q hq
  exact integrand_rotate D hU hS hZ r hq hV

end SigmaModel.RegularOutput
