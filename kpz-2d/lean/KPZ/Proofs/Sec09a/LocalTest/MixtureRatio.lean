module

public import KPZ.Defs.Products
import KPZ.Proofs.Sec09a.LocalTest.BridgeMixture
import KPZ.Proofs.Sec08.RemovalChange.Weights
import KPZ.Proofs.Sec08.RemovalChange.Freezing
import KPZ.Proofs.Foundations.Locality.Series
import Mathlib.Probability.Kernel.WithDensity
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Weight

/-!
# The ratio as a mixture of middle bridge masses

The factorization in Step 1 of the proof of Lemma 9.10. Removing the middle slab leaves a
weighted law on paths, and its pushforward under the two cut evaluations is the endpoint law
in the integral representation.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.LocalTest

open Foundations.Measurability

private theorem lintegral_weight_eq_mass {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : Measurable (Function.uncurry ξ))
    {I : Set ℝ} (hI : MeasurableSet I) (s t : ℝ) (ν : Kernel Ω (Plane × Plane))
    [IsMarkovKernel ν] (ω : Ω) :
    mass η d v ξ I s t ν ω =
      ∫⁻ X, ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω) ∂(bridgeKernel s t ∘ₖ ν) ω := by
  have hf (ω' : Ω) : Measurable (fun X => (1 : Path → ℝ≥0∞) X *
      ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s t) X ω')) := by
    simp only [Pi.one_apply, one_mul]
    exact ENNReal.measurable_ofReal.comp
      (measurable_weight_path η hd hv hl hξ (hI.inter measurableSet_Icc)
        ((Metric.isBounded_Icc s t).subset Set.inter_subset_right) ω')
  rw [mass_eq_pathMass, pathMass_eq_lintegral_comp η ξ I s t ν hf]
  simp only [Pi.one_apply, one_mul]

private theorem weighted_middle_mix (s a b t : ℝ) (hsa : s < a) (hab : a < b) (hbt : b < t)
    {μ : Measure (Plane × Plane)} (F G H : Path → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G) (hH : Measurable H) :
    let T := fun X : Path => ![X a, X b]
    let W := fun X => F (Path.clamp s a X) * H (Path.clamp b t X)
    let g := fun z : Fin 2 → Plane => ∫⁻ X, G X ∂bridge a b (z 0) (z 1)
    (∫⁻ X, W X * G (Path.clamp a b X) ∂μ.bind (bridgeKernel s t)) =
      ∫⁻ X, W X * g (T X) ∂μ.bind (bridgeKernel s t) := by
  dsimp only
  have hm (u w : ℝ) : Measurable (Path.clamp u w) :=
    ContinuousMap.measurable_iff_eval.2 fun z => ContinuousMap.measurable_eval (max u (min w z))
  have hW : Measurable (fun X => F (Path.clamp s a X) * H (Path.clamp b t X)) :=
    (hF.comp (hm s a)).mul (hH.comp (hm b t))
  have ht : Measurable (fun X : Path => ![X a, X b]) := by
    refine Measurable.of_eval fun i => ?_
    fin_cases i
    · exact ContinuousMap.measurable_eval a
    · exact ContinuousMap.measurable_eval b
  have hg₀ : Measurable (fun z : Plane × Plane => ∫⁻ X, G X ∂bridge a b z.1 z.2) := by
    simpa only [bridgeKernel_apply] using Measurable.lintegral_kernel (κ := bridgeKernel a b) hG
  have hz : Measurable (fun z : Fin 2 → Plane => (z 0, z 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hg : Measurable (fun z : Fin 2 → Plane => ∫⁻ X, G X ∂bridge a b (z 0) (z 1)) :=
    hg₀.comp hz
  have hgT : Measurable (fun X : Path => ∫⁻ Y, G Y ∂bridge a b (X a) (X b)) := hg.comp ht
  have hWG : Measurable (fun X => F (Path.clamp s a X) * H (Path.clamp b t X) * G (Path.clamp a b X)) :=
    hW.mul (hG.comp (hm a b))
  have hWg : Measurable (fun X => F (Path.clamp s a X) * H (Path.clamp b t X) *
      (∫⁻ Y, G Y ∂bridge a b (X a) (X b))) := hW.mul hgT
  rw [Measure.lintegral_bind (bridgeKernel s t).aemeasurable hWG.aemeasurable]
  change _ = ∫⁻ X, F (Path.clamp s a X) * H (Path.clamp b t X) *
      (∫⁻ Y, G Y ∂bridge a b (X a) (X b)) ∂μ.bind (bridgeKernel s t)
  rw [Measure.lintegral_bind (bridgeKernel s t).aemeasurable hWg.aemeasurable]
  refine lintegral_congr fun z => ?_
  simp only [bridgeKernel_apply]
  have he := middleBridge_integral s a b t hsa hab hbt z.1 z.2 F G H hF hG hH
  dsimp only at he
  rw [lintegral_map hg ht] at he
  change _ = ∫⁻ X, (∫⁻ Y, G Y ∂bridge a b (X a) (X b))
    ∂(bridge s t z.1 z.2).withDensity (fun X => F (Path.clamp s a X) * H (Path.clamp b t X)) at he
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hgT] at he
  exact he

/-- After removal, weighting the law of the two cut positions by their bridge mass recovers
the mass before removal. This is the unnormalized integral identity of Step 1. -/
public theorem mass_middle_mix {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hl : 0 < l) {I : Set ℝ} (hI : MeasurableSet I)
    {s a b t : ℝ} (hsa : s < a) (hab : a < b) (hbt : b < t)
    (hactive : Set.Icc a b ⊆ I) (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν] :
    let R := Set.Icc a b
    let W := fun (ω : Ω) (X : Path) =>
      ENNReal.ofReal (weight η d v ξ ((I \ R) ∩ Set.Icc s t) X ω)
    let g := fun (ω : Ω) (z : Fin 2 → Plane) =>
      ∫⁻ Y, ENNReal.ofReal (weight η d v ξ R Y ω) ∂bridge a b (z 0) (z 1)
    ∀ᵐ ω ∂P, mass η d v ξ I s t ν ω =
      ∫⁻ X, W ω X * g ω ![X a, X b] ∂(bridgeKernel s t ∘ₖ ν) ω := by
  let R := Set.Icc a b
  let L := ((I \ R) ∩ Set.Iio a) ∩ Set.Icc s t
  let U := ((I \ R) \ Set.Iio a) ∩ Set.Icc s t
  have hst := hsa.trans (hab.trans hbt)
  have hR : MeasurableSet R := measurableSet_Icc
  have hL : MeasurableSet L := ((hI.diff hR).inter measurableSet_Iio).inter measurableSet_Icc
  have hU : MeasurableSet U := ((hI.diff hR).diff measurableSet_Iio).inter measurableSet_Icc
  have hsR : R ⊆ Set.Icc s t := Set.Icc_subset_Icc hsa.le hbt.le
  have hmiddle : (I ∩ R) ∩ Set.Icc s t = R := by
    rw [Set.inter_eq_right.mpr hactive, Set.inter_eq_left.mpr hsR]
  have hsL : L ⊆ Set.Icc s a := fun _ hz => ⟨hz.2.1, hz.1.2.le⟩
  have hsU : U ⊆ Set.Icc b t := by
    intro z hz
    refine ⟨?_, hz.2.2⟩
    exact le_of_not_gt (fun h => hz.1.1.2 ⟨le_of_not_gt hz.1.2, h.le⟩)
  have hleft := Removal.weight_split hξ η hd hv hl hst
    (R := Set.Iio a) (hI.diff hR) measurableSet_Iio ν
  have hfull := Removal.weight_split hξ η hd hv hl hst (R := R) hI hR ν
  filter_upwards [hleft, hfull] with ω hleft hfull
  let F : Path → ℝ≥0∞ := fun X => ENNReal.ofReal (weight η d v ξ L X ω)
  let G : Path → ℝ≥0∞ := fun X => ENNReal.ofReal (weight η d v ξ R X ω)
  let H : Path → ℝ≥0∞ := fun X => ENNReal.ofReal (weight η d v ξ U X ω)
  have hm {A : Set ℝ} (hA : MeasurableSet A) (hs : A ⊆ Set.Icc s t) :
      Measurable (fun X => ENNReal.ofReal (weight η d v ξ A X ω)) :=
    ENNReal.measurable_ofReal.comp (measurable_weight_path η hd hv hl hξ.measurable_uncurry hA
      ((Metric.isBounded_Icc s t).subset hs) ω)
  rw [lintegral_weight_eq_mass η hd hv hl hξ.measurable_uncurry hI s t ν ω]
  calc
    _ = ∫⁻ X, (F (Path.clamp s a X) * H (Path.clamp b t X)) * G (Path.clamp a b X)
        ∂(bridgeKernel s t ∘ₖ ν) ω := by
      apply lintegral_congr_ae
      filter_upwards [hleft, hfull] with X h₁ h₂
      rw [h₂, h₁, hmiddle]
      change _ = (ENNReal.ofReal (weight η d v ξ L (Path.clamp s a X) ω) *
        ENNReal.ofReal (weight η d v ξ U (Path.clamp b t X) ω)) *
        ENNReal.ofReal (weight η d v ξ R (Path.clamp a b X) ω)
      rw [Foundations.Additivity.weight_clamp η hsL, Foundations.Additivity.weight_clamp η hsU,
        Foundations.Additivity.weight_clamp η (Set.Subset.rfl : R ⊆ Set.Icc a b)]
      rw [mul_comm (ENNReal.ofReal (weight η d v ξ U X ω))]
    _ = ∫⁻ X, (F (Path.clamp s a X) * H (Path.clamp b t X)) *
          (∫⁻ Y, G Y ∂bridge a b (X a) (X b)) ∂(bridgeKernel s t ∘ₖ ν) ω := by
      rw [Kernel.comp_apply]
      exact weighted_middle_mix s a b t hsa hab hbt F G H (hm hL Set.inter_subset_right)
        (hm hR hsR) (hm hU Set.inter_subset_right)
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hleft] with X h₁
      change (ENNReal.ofReal (weight η d v ξ L (Path.clamp s a X) ω) *
        ENNReal.ofReal (weight η d v ξ U (Path.clamp b t X) ω)) *
        (∫⁻ Y, G Y ∂bridge a b (X a) (X b)) = _
      rw [Foundations.Additivity.weight_clamp η hsL, Foundations.Additivity.weight_clamp η hsU]
      have h₁' : ENNReal.ofReal (weight η d v ξ ((I \ R) ∩ Set.Icc s t) X ω) =
          ENNReal.ofReal (weight η d v ξ U X ω) * ENNReal.ofReal (weight η d v ξ L X ω) := h₁
      rw [h₁', mul_comm (ENNReal.ofReal (weight η d v ξ U X ω))]
      rfl

/-- The probability law of the two ends of the removed slab under the retained path law. -/
@[expose] public noncomputable def retainedEnds {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ)
    (I : Set ℝ) (s a b t : ℝ) (ν : Kernel Ω (Plane × Plane)) (ω : Ω) :
    Measure (Fin 2 → Plane) :=
  (((bridgeKernel s t ∘ₖ ν) ω).withDensity (fun X =>
    (mass η d v ξ (I \ Set.Icc a b) s t ν ω)⁻¹ *
      ENNReal.ofReal (weight η d v ξ ((I \ Set.Icc a b) ∩ Set.Icc s t) X ω))).map
    (fun X => ![X a, X b])

/-- The normalized ratio identity in Step 1, with the mixing measure given by the sampled law
of the retained product at the two cut times. -/
public theorem ratio_middle_mix {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hl : 0 < l) {I : Set ℝ} (hI : MeasurableSet I)
    {s a b t : ℝ} (hsa : s < a) (hab : a < b) (hbt : b < t)
    (hactive : Set.Icc a b ⊆ I) (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν] :
    ∀ᵐ ω ∂P, mass η d v ξ I s t ν ω / mass η d v ξ (I \ Set.Icc a b) s t ν ω =
      ∫⁻ z, (∫⁻ Y, ENNReal.ofReal (weight η d v ξ (Set.Icc a b) Y ω) ∂bridge a b (z 0) (z 1))
        ∂retainedEnds η d v ξ I s a b t ν ω := by
  have ht : Measurable (fun X : Path => ![X a, X b]) := by
    refine Measurable.of_eval fun i => ?_
    fin_cases i
    · exact ContinuousMap.measurable_eval a
    · exact ContinuousMap.measurable_eval b
  have hz : Measurable (fun z : Fin 2 → Plane => (z 0, z 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  filter_upwards [mass_middle_mix hξ η hd hv hl hI hsa hab hbt hactive ν] with ω hω
  let W := fun X => ENNReal.ofReal (weight η d v ξ ((I \ Set.Icc a b) ∩ Set.Icc s t) X ω)
  let N := mass η d v ξ (I \ Set.Icc a b) s t ν ω
  let g := fun z : Fin 2 → Plane =>
    ∫⁻ Y, ENNReal.ofReal (weight η d v ξ (Set.Icc a b) Y ω) ∂bridge a b (z 0) (z 1)
  have hW : Measurable W :=
    ENNReal.measurable_ofReal.comp (measurable_weight_path η hd hv hl hξ.measurable_uncurry
      ((hI.diff measurableSet_Icc).inter measurableSet_Icc)
      ((Metric.isBounded_Icc s t).subset Set.inter_subset_right) ω)
  have hG : Measurable (fun Y => ENNReal.ofReal (weight η d v ξ (Set.Icc a b) Y ω)) :=
    ENNReal.measurable_ofReal.comp (measurable_weight_path η hd hv hl hξ.measurable_uncurry
      measurableSet_Icc (Metric.isBounded_Icc a b) ω)
  have hg₀ : Measurable (fun z : Plane × Plane =>
      ∫⁻ Y, ENNReal.ofReal (weight η d v ξ (Set.Icc a b) Y ω) ∂bridge a b z.1 z.2) := by
    simpa only [bridgeKernel_apply] using Measurable.lintegral_kernel (κ := bridgeKernel a b) hG
  have hg : Measurable g := hg₀.comp hz
  change _ / N = ∫⁻ z, g z ∂retainedEnds η d v ξ I s a b t ν ω
  rw [retainedEnds, lintegral_map hg ht]
  have hgT : Measurable (fun X : Path => g ![X a, X b]) := hg.comp ht
  change _ / N = ∫⁻ X, g ![X a, X b] ∂((bridgeKernel s t ∘ₖ ν) ω).withDensity (fun X => N⁻¹ * W X)
  rw [lintegral_withDensity_eq_lintegral_mul _ (hW.const_mul _) hgT]
  simp only [Pi.mul_apply, mul_assoc]
  have hWg : Measurable (fun X => W X * g ![X a, X b]) := hW.mul hgT
  rw [lintegral_const_mul _ hWg, div_eq_mul_inv, mul_comm N⁻¹]
  exact congrArg (fun M => M * N⁻¹) hω

/-- The mixing measure in Step 1 has a Markov kernel version on the retained σ-field. -/
public theorem exists_retained_ends_kernel {l : ℝ≥0∞} {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) {I : Set ℝ} (hI : MeasurableSet I)
    {s a b t : ℝ} (hst : s < t) (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    (hN : ∀ᵐ ω ∂P, mass η d v ξ (I \ Set.Icc a b) s t ν ω ≠ 0 ∧
      mass η d v ξ (I \ Set.Icc a b) s t ν ω ≠ ⊤) :
    ∃ κ : Kernel[(MeasurableSpace.comap (fun ω => ν ω) inferInstance ⊔
      noiseSigma ξ ((Set.Icc a b)ᶜ ×ˢ Set.univ))] Ω (Fin 2 → Plane),
      IsMarkovKernel κ ∧ (∀ᵐ ω ∂P, κ ω = retainedEnds η d v ξ I s a b t ν ω) := by
  classical
  let R := Set.Icc a b
  have hIR : MeasurableSet (I \ R) := hI.diff measurableSet_Icc
  obtain ⟨W, hW, -, hWae⟩ := Removal.slab_version hξ η hd hv hdl hst hIR
    (R := Rᶜ) (fun _ hx => hx.1.2) ν
  let H := MeasurableSpace.comap (fun ω => ν ω) inferInstance ⊔ noiseSigma ξ (Rᶜ ×ˢ Set.univ)
  let _ : MeasurableSpace Ω := mΩ
  let K := bridgeKernel s t ∘ₖ ν
  have hνH : Measurable[H] (fun ω => ν ω) := Measurable.of_comap_le le_sup_left
  have hK : Measurable[H] (fun ω => K ω) :=
    ((bridgeKernel s t) ∘ₖ @Removal.kernelOn Ω _ mΩ _ H ν hνH).measurable
  let KH := @Removal.kernelOn Ω Path mΩ _ H K hK
  have : IsMarkovKernel KH := ⟨fun ω => (inferInstance : IsProbabilityMeasure (K ω))⟩
  let N₀ := fun ω => ∫⁻ X, W (X, ω) ∂K ω
  have hWH : Measurable[H.prod inferInstance] (fun p : Ω × Path => W (p.2, p.1)) :=
    hW.comp (measurable_snd.prodMk (measurable_fst.mono le_rfl le_sup_right))
  have hN₀ : Measurable[H] N₀ := Measurable.lintegral_kernel_prod_right' (κ := KH) hWH
  have hNae : ∀ᵐ ω ∂P, N₀ ω = mass η d v ξ (I \ R) s t ν ω := by
    filter_upwards [hWae] with ω hω
    rw [lintegral_weight_eq_mass η hd hv ((ENNReal.ofReal_pos.2 hd).trans_le hdl)
      hξ.measurable_uncurry hIR s t ν ω]
    exact lintegral_congr_ae hω
  let A := {ω | N₀ ω ≠ 0 ∧ N₀ ω ≠ ⊤}
  have hA : MeasurableSet[H] A :=
    (hN₀ (measurableSet_singleton 0).compl).inter (hN₀ (measurableSet_singleton ⊤).compl)
  let ρ := fun (ω : Ω) (X : Path) => (N₀ ω)⁻¹ * W (X, ω)
  have hρ : Measurable[H.prod inferInstance] (Function.uncurry ρ) :=
    (hN₀.comp measurable_fst).inv.mul hWH
  let L : Kernel[H] Ω Path := KH.withDensity ρ
  have hL (ω : Ω) : L ω = (K ω).withDensity (ρ ω) := Kernel.withDensity_apply KH hρ ω
  let L' : Kernel[H] Ω Path :=
    @Kernel.mk Ω Path H _ (fun ω => if ω ∈ A then L ω else Measure.dirac 0)
      (L.measurable.ite hA measurable_const)
  have hL' (ω : Ω) : L' ω = if ω ∈ A then L ω else Measure.dirac 0 := rfl
  have hnorm (ω : Ω) (hω : ω ∈ A) : L ω Set.univ = 1 := by
    have hw : Measurable (fun X => W (X, ω)) := hWH.comp measurable_prodMk_left
    rw [hL, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ X, (N₀ ω)⁻¹ * W (X, ω) ∂K ω) = 1
    rw [lintegral_const_mul _ hw]
    exact ENNReal.inv_mul_cancel hω.1 hω.2
  have : IsMarkovKernel L' := ⟨fun ω => ⟨by
    by_cases h : ω ∈ A
    · rw [hL', ite_eq_left h, hnorm ω h]
    · rw [hL', ite_eq_right h, Measure.dirac_apply_of_mem (Set.mem_univ _)]⟩⟩
  let T := fun X : Path => ![X a, X b]
  have hT : Measurable T := by
    refine Measurable.of_eval fun i => ?_
    fin_cases i
    · exact ContinuousMap.measurable_eval a
    · exact ContinuousMap.measurable_eval b
  refine ⟨L'.map T, Kernel.IsMarkovKernel.map L' hT, ?_⟩
  filter_upwards [hNae, hN, hWae] with ω he hn hw
  have hω : ω ∈ A := by simpa only [A, Set.mem_ofPred_eq, he] using hn
  rw [Kernel.map_apply _ hT, hL', ite_eq_left hω, hL, retainedEnds]
  congr 1
  apply withDensity_congr_ae
  filter_upwards [hw] with X hx
  exact congrArg₂ (· * ·) (congrArg (·⁻¹) he) hx

end KPZ.LocalTest
