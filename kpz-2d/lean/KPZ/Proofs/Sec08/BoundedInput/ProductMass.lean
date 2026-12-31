module

public import KPZ.Proofs.Sec08.BoundedInput.Mass
public import KPZ.Defs.StationaryLaw
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Mean
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Sec08.StationaryRemoval.Laws
import KPZ.Proofs.Sec08.Rough.Null

/-! Masses in the product experiment with the starting height independent of all noise. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.BoundedInputProof

open Foundations

/-- Average out the noise, leaving the free bridge expectation at the product-space start. -/
public theorem product_mass_mean {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (μ : Measure Height) [IsProbabilityMeasure μ]
    (κ : Kernel Height (Plane × Plane)) [IsMarkovKernel κ]
    {J : Set ℝ} (hJ : MeasurableSet J) (S : ℝ) {G : Path → ℝ≥0∞} (hG : Measurable G) :
    let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
    let ν := κ.comap Prod.fst measurable_fst
    (∫⁻ q, pathMass η d v ζ J 0 S ν G q ∂(μ.prod P)) =
      ∫⁻ h, ∫⁻ z, ∫⁻ X, G X ∂bridge 0 S z.1 z.2 ∂κ h ∂μ := by
  intro ζ ν
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hm := Measurability.measurable_pathMass η hd hv hl (StationaryProof.product_noise hξ μ).measurable_uncurry
    hJ 0 S ν hG
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro h
  have hsection (ω : Ω) : pathMass η d v ζ J 0 S ν G (h, ω) =
      pathMass η d v ξ J 0 S (Kernel.const Ω (κ h)) G ω := by
    rfl
  exact (lintegral_congr hsection).trans
    (Measurability.lintegral_pathMass_const η hd hv hdl hξ.toIsWhiteNoise hJ 0 S (κ h) hG)

/-- Null active time sets give unit mass almost surely, including a singleton active set. -/
public theorem null_path_mass {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) {J : Set ℝ} {S : ℝ} (hJ : volume (J ∩ Icc 0 S) = 0)
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν] :
    ∀ᵐ ω ∂P, pathMass η d v ξ J 0 S ν 1 ω = 1 := by
  filter_upwards [Rough.noise_zero_ae hξ] with ω hω
  have hw (X : Path) : weight η d v ξ (J ∩ Icc 0 S) X ω = 1 := by
    change ξ 0 ω = 0 at hω
    rw [weight, Rough.pathProfile_eq_zero hJ, hω, hJ, ENNReal.toReal_zero, mul_zero, zero_div,
      sub_zero, Real.exp_zero]
  simp only [pathMass, Pi.one_apply, hw, ENNReal.ofReal_one, mul_one, lintegral_const,
    ← Measurability.bridgeKernel_apply, measure_univ]

private theorem weighted_compProd_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (K : Kernel Ω Path) [IsMarkovKernel K]
    {M : Ω → ℝ≥0∞} (hm : Measurable M) {W : Ω × Path → ℝ≥0∞} (hw : Measurable W)
    {E : Set Path} (hE : MeasurableSet E) :
    ((P ⊗ₘ K).withDensity (fun p => (M p.1)⁻¹ * W p)) (Prod.snd ⁻¹' E) =
      ∫⁻ ω, (M ω)⁻¹ * (∫⁻ X, (E.indicator (1 : Path → ℝ≥0∞) X) * W (ω, X) ∂K ω) ∂P := by
  let G := E.indicator (1 : Path → ℝ≥0∞)
  have hg : Measurable G := measurable_const.indicator hE
  rw [withDensity_apply _ (measurable_snd hE), ← lintegral_indicator (measurable_snd hE)]
  have he (u : Ω × Path) :
      (Prod.snd ⁻¹' E).indicator (fun p => (M p.1)⁻¹ * W p) u =
        (M u.1)⁻¹ * (G u.2 * W u) := by
    by_cases h : u.2 ∈ E
    · simp [G, h]
    · simp [G, h]
  simp_rw [he]
  have hi : Measurable (fun u : Ω × Path => (M u.1)⁻¹ * (G u.2 * W u)) :=
    (hm.inv.comp measurable_fst).mul ((hg.comp measurable_snd).mul hw)
  rw [Measure.lintegral_compProd hi]
  apply lintegral_congr
  intro ω
  change (∫⁻ X, (M ω)⁻¹ * (G X * W (ω, X)) ∂K ω) =
    (M ω)⁻¹ * (∫⁻ X, G X * W (ω, X) ∂K ω)
  have hgω : Measurable (fun X => G X * W (ω, X)) := hg.mul (hw.comp measurable_prodMk_left)
  exact lintegral_const_mul _ hgω

private theorem sampled_measure_eq_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : Measurable (Function.uncurry ξ))
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    {J : Set ℝ} (hJ : MeasurableSet J) (S : ℝ) {E : Set Path} (hE : MeasurableSet E) :
    let M := pathMass η d v ξ J 0 S ν 1
    let N := pathMass η d v ξ J 0 S ν (E.indicator (1 : Path → ℝ≥0∞))
    sampledLaw η d v P ξ J 0 S ν (Prod.snd ⁻¹' E) = ∫⁻ ω, (M ω)⁻¹ * N ω ∂P := by
  intro M N
  have hm : Measurable M :=
    Measurability.measurable_pathMass η hd hv hl hξ hJ 0 S ν measurable_const
  let W (p : Ω × Path) := ENNReal.ofReal (weight η d v ξ (J ∩ Icc 0 S) p.2 p.1)
  have hJ' : MeasurableSet (J ∩ Icc 0 S) := hJ.inter measurableSet_Icc
  have hb : Bornology.IsBounded (J ∩ Icc 0 S) :=
    (Metric.isBounded_Icc 0 S).subset inter_subset_right
  have hW := Measurability.measurable_weight η hd hv hl hξ hJ' hb
  have hw : Measurable W := by
    change Measurable (ENNReal.ofReal ∘
      (fun p : Path × Ω => weight η d v ξ (J ∩ Icc 0 S) p.1 p.2) ∘
      (Prod.swap : Ω × Path → Path × Ω))
    exact ENNReal.measurable_ofReal.comp (hW.comp measurable_swap)
  have hmEq : mass η d v ξ J 0 S ν = M :=
    mass_eq_pathMass ξ J 0 S ν
  have he : sampledLaw η d v P ξ J 0 S ν =
      (P ⊗ₘ (bridgeKernel 0 S ∘ₖ ν)).withDensity (fun p => (M p.1)⁻¹ * W p) := by
    unfold sampledLaw
    rw [hmEq]
  rw [he]
  refine (weighted_compProd_apply (bridgeKernel 0 S ∘ₖ ν) hm hw hE).trans (lintegral_congr ?_)
  intro ω
  let G := E.indicator (1 : Path → ℝ≥0∞)
  have hg (ω : Ω) : Measurable (fun X => G X * W (ω, X)) :=
    (measurable_const.indicator hE).mul (hw.comp measurable_prodMk_left)
  have hN := Measurability.pathMass_eq_lintegral_comp η ξ J 0 S ν hg ω
  exact congrArg ((M ω)⁻¹ * ·) hN.symm

/-- A tilted and a free bridge experiment can be compared using the conditional
mass and the first moment of its inverse. -/
public theorem product_sampled_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (μ : Measure Height) [IsProbabilityMeasure μ]
    (κ : Kernel Height (Plane × Plane)) [IsMarkovKernel κ]
    {J : Set ℝ} (hJ : MeasurableSet J) (S : ℝ) {E : Set Path} (hE : MeasurableSet E)
    {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤) :
    let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
    let ν := κ.comap Prod.fst measurable_fst
    let M := pathMass η d v ζ J 0 S ν 1
    sampledLaw η d v (μ.prod P) ζ J 0 S ν (Prod.snd ⁻¹' E) ≤
      a * (∫⁻ h, ∫⁻ z, bridge 0 S z.1 z.2 E ∂κ h ∂μ) +
        a⁻¹ * (∫⁻ q, (M q)⁻¹ ∂(μ.prod P)) := by
  intro ζ ν M
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  let Q := μ.prod P
  have hζ := StationaryProof.product_noise hξ μ
  have hMm : Measurable M := Measurability.measurable_pathMass η hd hv hl hζ.measurable_uncurry hJ 0 S ν measurable_const
  let G := E.indicator (1 : Path → ℝ≥0∞)
  have hG : Measurable G := measurable_const.indicator hE
  let N := pathMass η d v ζ J 0 S ν G
  have hNm : Measurable N := Measurability.measurable_pathMass η hd hv hl hζ.measurable_uncurry hJ 0 S ν hG
  have hNle (q : Height × Ω) : N q ≤ M q := by
    unfold N M pathMass
    apply lintegral_mono fun _ => lintegral_mono fun X => ?_
    have hGle : G X ≤ 1 := indicator_le_self' (fun _ _ => by simp only [Pi.one_apply, zero_le]) _
    exact mul_le_mul_of_nonneg_right hGle (zero_le)
  have hMfin := StationaryRemovalProof.mass_positive_finite_product hξ (η := η)
    hd hv hdl μ κ hJ 0 S (G := 1) measurable_const (fun _ => zero_lt_one) (fun _ => le_rfl)
  rw [sampled_measure_eq_lintegral (η := η) hζ.measurable_uncurry hd hv hl ν hJ S hE]
  change (∫⁻ q, (M q)⁻¹ * N q ∂Q) ≤ _
  have hpoint : ∀ᵐ q ∂Q, (M q)⁻¹ * N q ≤ a * N q + a⁻¹ * (M q)⁻¹ := by
    filter_upwards [hMfin] with q hq
    by_cases h : (M q)⁻¹ ≤ a
    · exact (mul_le_mul_of_nonneg_right h (zero_le)).trans (le_self_add)
    · calc
        _ ≤ (M q)⁻¹ * M q := mul_le_mul_of_nonneg_left (hNle q) (zero_le)
        _ = 1 := ENNReal.inv_mul_cancel hq.1 hq.2
        _ = a⁻¹ * a := (ENNReal.inv_mul_cancel ha0 hat).symm
        _ ≤ a⁻¹ * (M q)⁻¹ := mul_le_mul_of_nonneg_left (le_of_not_ge h) (zero_le)
        _ ≤ _ := le_add_self
  refine (lintegral_mono_ae hpoint).trans_eq ?_
  have hml : Measurable (fun q => a * N q) := measurable_const.mul hNm
  have hInv : Measurable (fun q => (M q)⁻¹) := hMm.inv
  rw [lintegral_add_left hml, lintegral_const_mul _ hNm, lintegral_const_mul _ hInv]
  congr 1
  have H := product_mass_mean (η := η) hξ hd hv hdl μ κ hJ S hG
  exact congrArg (a * ·) (by simpa only [N, G, lintegral_indicator_one hE] using H)

end KPZ.BoundedInputProof
