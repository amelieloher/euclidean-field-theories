module

public import SigmaModel.Proofs.Cal.CancelContraction.ResidualDerivative
public import SigmaModel.Proofs.Cal.CancelContraction.TransportIdentity
public import SigmaModel.Proofs.Cal.CancelContraction.CompactExtension
public import SigmaModel.Proofs.Spin.Contraction.TangentAgreement
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import SigmaModel.Statements.Grad.Lift
public import SigmaModel.Defs.Spin.Harmonic
public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth

/-!
# The differentiated compact residual law on `C¹` tensor tests, P2:L4944
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace SigmaModel.CalCancelContraction

open Compact Stiff Grad Bg CompactMinimumTools

private theorem smooth_normalized_restriction {X E : Type} [Fintype X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {G : (X → Amb n) → E} (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (G ∘ ambientConfig))
      (ambientChart (univ : Set (Config X n))) := by
  intro v hv
  have hhat : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : X → Amb n => fun x => hat (t x)) v :=
    contDiffAt_pi.mpr fun x => by
      change ContDiffAt ℝ (⊤ : ℕ∞) (hat ∘ fun z : X → Amb n => z x) v
      exact (CompactMinimumComparison.hat_smooth (hv.choose x)).comp v
        (contDiff_apply ℝ (Amb n) x).contDiffAt
  apply ContDiffAt.contDiffWithinAt
  refine (hG.contDiffAt.comp v hhat).congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ t : X → Amb n in 𝓝 v, ∀ x, t x ≠ 0 := by
    rw [Filter.eventually_all]
    exact fun x => (continuous_apply x).continuousAt.eventually_ne (hv.choose x)
  filter_upwards [hnear] with t ht
  simp only [normalizedExtension, dite_eq_left ht]
  rfl

theorem normalized_continuous_restriction {X E : Type} [Fintype X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {F : Config X n → E}
    (hf : ∀ q, ContDiffAt ℝ 1 (normalizedExtension F) (ambientConfig q)) : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro q
  have hc : Continuous (ambientConfig (ι := X) (n := n)) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  apply ((hf q).continuousAt.comp (f := ambientConfig) hc.continuousAt).congr
  exact Filter.Eventually.of_forall fun v =>
    CompactMinimumComparison.normalizedExtension_coe F v

private theorem integrable_continuous_derivative {X E Ω Q : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] [TopologicalSpace Q] [CompactSpace Q]
    {μ : Measure Ω} {p : Ω → Q} {v : Ω → X} {g : Q → X} {G : X → E}
    (hp : AEStronglyMeasurable p μ) (hv : Integrable v μ) (hg : Continuous g)
    (hG : ContDiff ℝ 1 G) : Integrable (fun z => fderiv ℝ G (g (p z)) (v z)) μ := by
  have h := (hG.continuous_fderiv one_ne_zero).comp hg
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  refine (hv.norm.const_mul C).mono'
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((h.comp_aestronglyMeasurable hp).prodMk hv.aestronglyMeasurable))
    (ae_of_all _ fun z => ?_)
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hC (p z) (mem_univ _)) (norm_nonneg _))

/-- The compact lift differentiates a `C¹` test with its full tensor-valued directional
derivative. The proof extends the real transport identity by compact smooth approximation. -/
theorem coupled_derivative_tensor {g : Grid} {d l : ℕ} {D : ConditionalData g d}
    (R : RegularNinthDerivative.Regular D) {V : Config g.Y (d+1)} (hV : V ∈ chart (2*D.tests.τ))
    {E : Frame d g.X} {w : g.Y → Amb (d+1)}
    {u : EuclidCoords g.X d → EuclidCoords g.X d} {a B c : ℝ}
    {ν : Measure (EuclidCoords g.X d × Grad.SpinVelocity g d)}
    (hν : GradCompactCoupling D V E w u a B c ν) (F : Config g.X (d+1) → Tensor (d+1) l)
    (hF : ∀ q, ContDiffAt ℝ 1 (normalizedExtension F) (ambientConfig q)) :
    let P := fun V' => ∫ q, F q ∂compactResidual D V'
    ContDiffAt ℝ 1 (normalizedExtension P) (ambientConfig V) ∧
      Integrable (fun z => fderiv ℝ (normalizedExtension F) (ambientConfig z.2.1) z.2.2) ν ∧
      fderiv ℝ (normalizedExtension P) (ambientConfig V) w =
        ∫ z, fderiv ℝ (normalizedExtension F) (ambientConfig z.2.1) z.2.2 ∂ν := by
  intro P
  let μ := productUnif g.X (d+1)
  have : IsProbabilityMeasure ν := hν.1
  obtain ⟨ρ, hρ, hD⟩ := derivative_residual_density R V hV w
  have hcont := normalized_continuous_restriction hF
  obtain ⟨hdiff, hformula⟩ := hD F hcont
  refine ⟨hdiff, ?_⟩
  have hc : Continuous (ambientConfig (ι := g.X) (n := d+1)) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  let K := Set.range (ambientConfig (ι := g.X) (n := d+1))
  have hK : IsCompact K := isCompact_range hc
  obtain ⟨G, hG, hGs, hnear⟩ := exists_compact_cOne_extension_of_at hK
    (fun _ ⟨q,hq⟩ => hq ▸ hF q)
  have he (q : Config g.X (d+1)) : G (ambientConfig q) = F q :=
    ((hnear _ (Set.mem_range_self q)).eq_of_nhds).trans
      (CompactMinimumComparison.normalizedExtension_coe F q)
  have hd (q : Config g.X (d+1)) :
      fderiv ℝ G (ambientConfig q) = fderiv ℝ (normalizedExtension F) (ambientConfig q) :=
    (hnear _ (Set.mem_range_self q)).fderiv_eq
  have hspin : AEStronglyMeasurable
      (fun z : EuclidCoords g.X d × Grad.SpinVelocity g d => z.2.1) ν :=
    (continuous_fst.comp continuous_snd).aestronglyMeasurable
  have hv : Integrable (fun z : EuclidCoords g.X d × Grad.SpinVelocity g d => z.2.2) ν := by
    rw [integrable_pi_iff]
    exact fun x => (hν.2.2.2.2.1 x).1.integrable (by norm_num)
  refine ⟨?_, ?_⟩
  · simpa only [hd] using integrable_continuous_derivative hspin hv hc hG
  rw [hformula]
  simp_rw [← he, ← hd]
  refine transport_identity_of_smooth (hc.comp_aestronglyMeasurable hspin) hv
    hc.aestronglyMeasurable hρ ?_ hG hGs
  intro A hA
  have hA1 : ContDiff ℝ 1 A := hA.of_le (by simp)
  have hI := integrable_continuous_derivative hspin hv hc hA1
  have hB : Integrable (fun q => ρ q • A (ambientConfig q)) μ := by
    have h := hA.continuous.comp hc
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
    refine (hρ.norm.mul_const C).mono' (hρ.aestronglyMeasurable.smul h.aestronglyMeasurable)
      (ae_of_all _ fun q => ?_)
    change ‖ρ q • A (ambientConfig q)‖ ≤ ‖ρ q‖ * C
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC q (mem_univ _)) (norm_nonneg _)
  apply ext_inner_left ℝ
  intro T
  let L := innerSL ℝ T
  change L (∫ q, ρ q • A (ambientConfig q) ∂μ) = L (∫ z, _ ∂ν)
  rw [← L.integral_comp_comm hB, ← L.integral_comp_comm hI]
  let A' := L ∘ A
  let f := A' ∘ ambientConfig
  have hAs : ContDiff ℝ (⊤ : ℕ∞) A' := L.contDiff.comp hA
  have hs := smooth_normalized_restriction hAs
  have hf : Continuous f := hAs.continuous.comp hc
  have hpart := (hD f hf).2
  have hgrad := hν.2.2.2.2.2 f (hs.mono fun _ h => ⟨h.choose, mem_univ _⟩)
  have hint :
      (∫ q, L (ρ q • A (ambientConfig q)) ∂μ) =
        ∫ q, ρ q • f q ∂μ := integral_congr_ae (ae_of_all _ fun q => map_smul L _ _)
  dsimp only [Grad.derivative] at hgrad
  rw [hint, ← hpart, hgrad.2]
  refine integral_congr_ae ?_
  filter_upwards [hν.2.2.2.1] with z hz
  have hsub := (hs.contDiffAt ((isOpen_ambientChart isOpen_univ).mem_nhds
    (chart_ambient_coe _ (mem_univ z.2.1)))).differentiableAt (by simp)
  rw [SpinContraction.tangent_differential_agreement z.2.1 z.2.2 hz
    (normalizedExtension f) A' hsub (hAs.differentiable (by simp) _) ?_]
  · rw [((L.hasFDerivAt).comp (ambientConfig z.2.1)
      ((hA.differentiable (by simp) _).hasFDerivAt)).fderiv, ContinuousLinearMap.comp_apply]
  · intro q
    change normalizedExtension f (fun x => (q x : Amb (d+1))) = _
    rw [CompactMinimumComparison.normalizedExtension_coe]
    rfl

end SigmaModel.CalCancelContraction
