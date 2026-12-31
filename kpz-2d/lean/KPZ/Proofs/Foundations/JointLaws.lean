module

public import KPZ.Statements.Foundations.JointLaws
import KPZ.Proofs.Foundations.JointLaws.Evaluation
import KPZ.Proofs.Foundations.NoiseLaws.NoiseLaw
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Profile.Continuity
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# The joint law of the noise and a sampled path

For the weight and normalization in Definition 8.1 (Section 8.2), first
use a deterministic mixture of the bridges. Tonelli then identifies both
the weight and the mass with functions of the noise configuration. This
gives the joint-law identity used in Section 8.3 and
Step 3 of the proof of Lemma 9.11.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations

private theorem map_density_comp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) {f : A → B} (hf : Measurable f) {g : B → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext U hU
  rw [Measure.map_apply hf hU, withDensity_apply _ (hf hU), withDensity_apply _ hU,
    setLIntegral_map hU hg hf]
  rfl

private theorem sampled_map_eq_density {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {I : Set ℝ} (hI : MeasurableSet I) (s t : ℝ)
    (ν : Measure (Plane × Plane)) [IsProbabilityMeasure ν] {G : Path → ℝ≥0∞} (hG : Measurable G)
    {e : ℕ → NoiseSpace l} (he : Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i))
    (hspan : (Submodule.span ℝ (Set.range e)).topologicalClosure = ⊤) :
    let κ := bridgeKernel s t ∘ₘ ν
    let J := I ∩ Set.Icc s t
    let W := fun (c : NoiseSpace l → ℝ) (X : Path) =>
      G X * ENNReal.ofReal (Real.exp (JointLaws.evalConfig e (pathProfile η d v l J X) c -
        pairPotential η d v 0 * (volume J).toReal / 2))
    (pathSampledLaw η d v P ξ I s t (Kernel.const Ω ν) G).map
        (fun p : Ω × Path => ((fun h => ξ h p.1), p.2)) =
      ((P.map (fun ω h => ξ h ω)).prod κ).withDensity
        (fun p => (∫⁻ X, W p.1 X ∂κ)⁻¹ * W p.1 p.2) := by
  intro κ J W
  let c : Ω → NoiseSpace l → ℝ := fun ω h => ξ h ω
  let φ : Ω × Path → (NoiseSpace l → ℝ) × Path := Prod.map c id
  let U : Ω × Path → ℝ≥0∞ := fun p => G p.2 * ENNReal.ofReal (weight η d v ξ J p.2 p.1)
  let Ψ : (NoiseSpace l → ℝ) × Path → ℝ≥0∞ :=
    fun p => (∫⁻ X, W p.1 X ∂κ)⁻¹ * W p.1 p.2
  have hc : Measurable c := Measurable.of_eval (fun h => hξ.measurable_uncurry.of_uncurry_left)
  have hφ : Measurable φ := hc.prodMap measurable_id
  have hprofile : Measurable (pathProfile η d v l J) :=
    (Profile.continuous_profile η hd hv hl (hI.inter measurableSet_Icc)
      ((Metric.isBounded_Icc s t).subset Set.inter_subset_right).measure_lt_top).measurable
  have hW : Measurable (Function.uncurry W) := by
    have hm : Measurable fun p : (NoiseSpace l → ℝ) × Path =>
        JointLaws.evalConfig e (pathProfile η d v l J p.2) p.1 :=
      (JointLaws.measurable_evalConfig e).comp
        ((hprofile.comp measurable_snd).prodMk measurable_fst)
    exact (hG.comp measurable_snd).mul
      (ENNReal.measurable_ofReal.comp (hm.sub_const _).exp)
  have hU : Measurable U :=
    (Measurability.measurable_factor η hd hv hl hξ.measurable_uncurry hI s t hG).comp
      measurable_swap
  have hκ : IsProbabilityMeasure κ := by
    dsimp [κ]
    infer_instance
  have hΨ : Measurable Ψ :=
    ((hW.lintegral_prod_right.comp measurable_fst).inv).mul hW
  have hEq : ∀ᵐ ω ∂P, ∀ᵐ X ∂κ, U (ω, X) = W (c ω) X := by
    apply (Measure.ae_ae_comm (p := fun ω X => U (ω, X) = W (c ω) X)
      (measurableSet_eq_fun hU (hW.comp hφ))).2
    refine Eventually.of_forall fun X => ?_
    filter_upwards [JointLaws.evalConfig_ae_eq hξ he hspan (pathProfile η d v l J X)]
      with ω hω
    change JointLaws.evalConfig e (pathProfile η d v l J X) (c ω) =
      ξ (pathProfile η d v l J X) ω at hω
    simp only [U, W, weight, hω]
  have hmass (ω : Ω) : pathMass η d v ξ I s t (Kernel.const Ω ν) G ω =
      ∫⁻ X, U (ω, X) ∂κ := by
    have hsec (w : Ω) : Measurable (fun X => U (w, X)) :=
      hU.comp measurable_prodMk_left
    have hm := Measurability.pathMass_eq_lintegral_comp η ξ I s t (Kernel.const Ω ν)
      (G := G) hsec ω
    rw [Kernel.comp_const, Kernel.const_apply] at hm
    exact hm
  have hdensity : (fun p : Ω × Path =>
      (pathMass η d v ξ I s t (Kernel.const Ω ν) G p.1)⁻¹ * U p) =ᵐ[P.prod κ] Ψ ∘ φ := by
    have hmm := Measurability.measurable_pathMass η hd hv hl hξ.measurable_uncurry
      hI s t (Kernel.const Ω ν) hG
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun ((hmm.comp measurable_fst).inv.mul hU) (hΨ.comp hφ))).2
    filter_upwards [hEq] with ω hω
    have hm := lintegral_congr_ae hω
    filter_upwards [hω] with X hX
    change (pathMass η d v ξ I s t (Kernel.const Ω ν) G ω)⁻¹ * U (ω, X) =
      (∫⁻ Y, W (c ω) Y ∂κ)⁻¹ * W (c ω) X
    rw [hmass, hm, hX]
  change (pathSampledLaw η d v P ξ I s t (Kernel.const Ω ν) G).map φ =
    ((P.map c).prod κ).withDensity Ψ
  unfold pathSampledLaw
  rw [Kernel.comp_const, Measure.compProd_const, withDensity_congr_ae hdensity,
    map_density_comp _ hφ hΨ, ← Measure.map_prod_map P κ hc measurable_id, Measure.map_id]

public theorem sampledNoiseLaw : SampledNoiseLaw.Stmt := by
  intro η d v l hd hv hl Ω _ P _ ξ hξ Ω' _ P' _ ξ' hξ' I hI s t _ ν hν G hG
  let _ := hν
  obtain ⟨e, he, hspan⟩ := JointLaws.exists_noiseExpansion l
  rw [sampled_map_eq_density hξ η hd hv hl hI s t ν hG he hspan,
    sampled_map_eq_density hξ' η hd hv hl hI s t ν hG he hspan,
    noiseLaw l Ω P ξ hξ Ω' P' ξ' hξ']

end KPZ.Foundations
