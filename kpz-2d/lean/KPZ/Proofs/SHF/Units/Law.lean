module

public import KPZ.Statements.SHF.Setting
import KPZ.Proofs.Foundations.Law.Mass
import KPZ.Proofs.Foundations.NoiseLaws.NoiseLaw
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Profile.Continuity
import KPZ.Proofs.SHF.Units.Pathwise
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# The laws of bridge masses and of flows do not depend on the white noise

For two white noises on `ℝ × 𝕋_L` (any side `L`, the trivial side `L = 0` included), on any two
probability spaces:

* `sameFddLaw_bridgeMass`: the bridge masses `∫ 𝒲_A(X) P^{x,y}_{s,t}(dX)` have the same
  finite-dimensional laws;
* `sameFddLaw_kernelFlow`: the integrals `∫ g dZ_{s,t}` of the flows against measurable `g` have
  the same finite-dimensional laws.

The proof follows `KPZ.Foundations.twoEndedLaw`: a bridge mass is almost surely a fixed
measurable functional `massFunSide` of the values of the noise at a dense sequence of test
functions. For the flow, by Fubini the density is almost surely equal, for almost every pair of
points, to the corresponding functional; the flow is then the value of a fixed s-finite kernel at
these values. The arguments of `Law.measurable_massFun` and `Law.ae_mass_eq_massFun` are copied
here with the measurability of the profile as a hypothesis, which also holds for `L = 0`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace KPZ.SHF.Units

open Foundations

variable (η : Mollifier) {d v : ℝ} {L : ℝ≥0∞}

/-- The profile `X ↦ f_X` is measurable for every side (trivially for `L = 0`). -/
public theorem measurable_pathProfile_side (hd : 0 < d) (hv : 0 ≤ v) {J : Set ℝ}
    (hJ : MeasurableSet J) (hb : volume J < ⊤) : Measurable (pathProfile η d v L J) := by
  rcases eq_or_ne L 0 with rfl | hL
  · exact measurable_const' fun _ _ => noiseSpace_zero_eq _ _
  · exact (Profile.continuous_profile η hd hv (pos_iff_ne_zero.mpr hL) hJ hb).measurable

/-- The functional of the values `z n = ξ(h n)` at the dense sequence that represents the bridge
mass (a copy of `KPZ.Foundations.massFunSide`, whose body is not exposed). -/
private noncomputable def massFunSide (η : Mollifier) (d v : ℝ) (L : ℝ≥0∞) (J : Set ℝ)
    (s t : ℝ) (x y : Plane) (z : ℕ → ℝ) : ℝ≥0∞ :=
  ∫⁻ X, limsup (fun k => ENNReal.ofReal (Real.exp (z (Law.sel (pathProfile η d v L J) k X) -
    pairPotential η d v 0 * (volume J).toReal / 2))) atTop ∂bridge s t x y

/-- `massFunSide` is jointly measurable in the end points and the values of the noise. -/
private theorem measurable_massFun_joint {J : Set ℝ} (hc : Measurable (pathProfile η d v L J))
    (s t : ℝ) :
    Measurable fun q : (Plane × Plane) × (ℕ → ℝ) =>
      massFunSide η d v L J s t q.1.1 q.1.2 q.2 := by
  have hev : Measurable fun q : (ℕ → ℝ) × ℕ => q.1 q.2 :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  have hf : Measurable fun p : ((Plane × Plane) × (ℕ → ℝ)) × Path => limsup (fun k =>
      ENNReal.ofReal (Real.exp (p.1.2 (Law.sel (pathProfile η d v L J) k p.2) -
        pairPotential η d v 0 * (volume J).toReal / 2))) atTop := by
    refine Measurable.limsup fun k => ENNReal.measurable_ofReal.comp (Measurable.exp ?_)
    exact (hev.comp (measurable_fst.snd.prodMk
      ((Law.measurable_sel hc k).comp measurable_snd))).sub_const _
  exact Measurability.measurable_lintegral_bridge s t hf

/-- The bridge mass is almost surely `massFunSide` of the values at the dense sequence (copy of
`Law.ae_mass_eq_massFun`, with the measurability of the profile as a hypothesis). -/
private theorem ae_mass_eq_massFun_side {J : Set ℝ} (hc : Measurable (pathProfile η d v L J))
    (s t : ℝ) (x y : Plane) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace L → Ω → ℝ} (hξ : IsWhiteNoise L ξ P) :
    ∀ᵐ ω ∂P, ∫⁻ X, ENNReal.ofReal (weight η d v ξ J X ω) ∂bridge s t x y =
      massFunSide η d v L J s t x y (fun n => ξ (Law.dense L n) ω) := by
  filter_upwards [Law.ae_tendsto_sel hξ (bridge s t x y) hc] with ω hω
  unfold massFunSide
  refine lintegral_congr_ae ?_
  filter_upwards [hω] with X hX
  have h1 : Tendsto (fun k => ENNReal.ofReal (Real.exp
      (ξ (Law.dense L (Law.sel (pathProfile η d v L J) k X)) ω -
        pairPotential η d v 0 * (volume J).toReal / 2))) atTop
      (nhds (ENNReal.ofReal (weight η d v ξ J X ω))) := by
    unfold weight
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp (hX.sub_const _))
  exact h1.limsup_eq.symm

private theorem measurable_read {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : NoiseSpace L → Ω → ℝ} (hξ : IsWhiteNoise L ξ P) :
    Measurable fun ω (h : NoiseSpace L) => ξ h ω :=
  measurable_pi_iff.2 fun _ => hξ.measurable_uncurry.of_uncurry_left

private theorem measurable_restrictDense :
    Measurable fun (c : NoiseSpace L → ℝ) (m : ℕ) => c (Law.dense L m) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

/-- **The law of bridge masses does not depend on the white noise.** -/
public theorem sameFddLaw_bridgeMass (hd : 0 < d) (hv : 0 ≤ v)
    {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁}
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {ξ₁ : NoiseSpace L → Ω₁ → ℝ} {ξ₂ : NoiseSpace L → Ω₂ → ℝ}
    (hξ₁ : IsWhiteNoise L ξ₁ P₁) (hξ₂ : IsWhiteNoise L ξ₂ P₂)
    {ι : Type*} (A : ι → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) (hAb : ∀ i, volume (A i) < ⊤)
    (s t : ι → ℝ) (x y : ι → Plane) :
    SameFddLaw P₁ (fun i ω => ∫⁻ X, ENNReal.ofReal (weight η d v ξ₁ (A i) X ω)
        ∂bridge (s i) (t i) (x i) (y i))
      P₂ (fun i ω => ∫⁻ X, ENNReal.ofReal (weight η d v ξ₂ (A i) X ω)
        ∂bridge (s i) (t i) (x i) (y i)) := by
  intro n j
  let G : (NoiseSpace L → ℝ) → Fin n → ℝ≥0∞ := fun c k =>
    massFunSide η d v L (A (j k)) (s (j k)) (t (j k)) (x (j k)) (y (j k))
      (fun m => c (Law.dense L m))
  have hG : Measurable G := measurable_pi_iff.2 fun k =>
    (measurable_massFun_joint η (measurable_pathProfile_side η hd hv (hA (j k)) (hAb (j k)))
      (s (j k)) (t (j k))).comp
      ((measurable_const (a := (x (j k), y (j k)))).prodMk measurable_restrictDense)
  have key {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace L → Ω → ℝ} (hξ : IsWhiteNoise L ξ P) :
      P.map (fun ω k => ∫⁻ X, ENNReal.ofReal (weight η d v ξ (A (j k)) X ω)
          ∂bridge (s (j k)) (t (j k)) (x (j k)) (y (j k))) =
        (P.map fun ω h => ξ h ω).map G := by
    rw [Measure.map_map hG (measurable_read hξ)]
    refine Measure.map_congr ?_
    filter_upwards [ae_all_iff.2 fun k => ae_mass_eq_massFun_side η
      (measurable_pathProfile_side η hd hv (hA (j k)) (hAb (j k))) (s (j k)) (t (j k)) (x (j k))
      (y (j k)) hξ] with ω hω
    exact funext hω
  rw [key hξ₁, key hξ₂, Foundations.noiseLaw L Ω₁ P₁ ξ₁ hξ₁ Ω₂ P₂ ξ₂ hξ₂]

private theorem volume_Icc_inter_lt (s t : ℝ) : volume (Icc s t ∩ Icc s t) < ⊤ :=
  (measure_mono inter_subset_left).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)

/-- The density of the flow as a function of the values of the noise at the dense sequence. -/
private noncomputable def flowDensity (η : Mollifier) (d v : ℝ) (L : ℝ≥0∞) (s t : ℝ)
    (w : ℕ → ℝ) (z : Plane × Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) *
    massFunSide η d v L (Icc s t ∩ Icc s t) s t z.1 z.2 w

private theorem measurable_flowDensity (hd : 0 < d) (hv : 0 ≤ v) (s t : ℝ) :
    Measurable (Function.uncurry (flowDensity η d v L s t)) := by
  have hm := measurable_massFun_joint η (L := L)
    (measurable_pathProfile_side η hd hv (measurableSet_Icc.inter measurableSet_Icc)
      (volume_Icc_inter_lt s t)) s t
  refine Measurable.mul ?_ (hm.comp (measurable_snd.prodMk measurable_fst))
  exact ENNReal.measurable_ofReal.comp (by unfold heatKernel; fun_prop)

/-- The flow as an s-finite kernel from the values of the noise at the dense sequence. -/
private noncomputable def flowKernelOf (η : Mollifier) (d v : ℝ) (L : ℝ≥0∞) (s t : ℝ) :
    Kernel (ℕ → ℝ) (Plane × Plane) :=
  Kernel.withDensity (Kernel.const (ℕ → ℝ) volume) (flowDensity η d v L s t)

/-- A kernel with a measurable density, possibly infinite, with respect to a constant s-finite
measure is s-finite: split the density as `f = ∑ₙ Fₙ` with finite `Fₙ`. -/
private theorem isSFiniteKernel_withDensity_const {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure β) [SFinite μ] (f : α → β → ℝ≥0∞) :
    IsSFiniteKernel (Kernel.withDensity (Kernel.const α μ) f) := by
  by_cases hf : ¬Measurable (Function.uncurry f)
  · rw [Kernel.withDensity_of_not_measurable _ hf]
    infer_instance
  push Not at hf
  let F : ℕ → α → β → ℝ≥0∞ := fun n a b => if f a b = ∞ then 1 else if n = 0 then f a b else 0
  have hs : MeasurableSet {p : α × β | f p.1 p.2 = ∞} := hf (measurableSet_singleton ∞)
  have hF : ∀ n, Measurable (Function.uncurry (F n)) := fun n =>
    Measurable.ite hs measurable_const (Measurable.ite (MeasurableSet.const _) hf measurable_const)
  have hsum : f = ∑' n, F n := by
    funext a b
    rw [Pi.tsum_apply (Pi.summable.mpr fun _ => Pi.summable.mpr fun _ => ENNReal.summable),
      ENNReal.tsum_apply]
    by_cases h : f a b = ∞
    · simp [F, h]
    · simp [F, h]
  rw [hsum, Kernel.withDensity_tsum _ hF]
  have : ∀ n, IsSFiniteKernel (Kernel.withDensity (Kernel.const α μ) (F n)) := fun n =>
    Kernel.IsSFiniteKernel.withDensity _ fun a b => by
      by_cases h : f a b = ∞ <;> by_cases hn : n = 0 <;> simp [F, h, hn]
  infer_instance

private instance (s t : ℝ) : IsSFiniteKernel (flowKernelOf η d v L s t) :=
  isSFiniteKernel_withDensity_const _ _

/-- The flow is almost surely the kernel `flowKernelOf` at the values of the noise. -/
private theorem ae_kernelFlow_eq (hd : 0 < d) (hv : 0 ≤ v) (s t : ℝ) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace L → Ω → ℝ}
    (hξ : IsWhiteNoise L ξ P) :
    ∀ᵐ ω ∂P, kernelFlow η d v ξ s t ω =
      flowKernelOf η d v L s t (fun n => ξ (Law.dense L n) ω) := by
  have hJ : MeasurableSet (Icc s t ∩ Icc s t) := measurableSet_Icc.inter measurableSet_Icc
  have hc := measurable_pathProfile_side η (L := L) hd hv hJ (volume_Icc_inter_lt s t)
  have hreadm : Measurable fun ω (n : ℕ) => ξ (Law.dense L n) ω :=
    measurable_restrictDense.comp (measurable_read hξ)
  have hM1 : Measurable fun q : (Plane × Plane) × Ω =>
      ∫⁻ X, ENNReal.ofReal (weight η d v ξ (Icc s t ∩ Icc s t) X q.2) ∂bridge s t q.1.1 q.1.2 := by
    have hw : Measurable fun p : Path × Ω => weight η d v ξ (Icc s t ∩ Icc s t) p.1 p.2 :=
      ((hξ.measurable_uncurry.comp ((hc.comp measurable_fst).prodMk measurable_snd)).sub_const
        _).exp
    exact Measurability.measurable_lintegral_bridge s t
      (hw.ennreal_ofReal.comp (measurable_snd.prodMk measurable_fst.snd))
  have hM2 : Measurable fun q : (Plane × Plane) × Ω =>
      massFunSide η d v L (Icc s t ∩ Icc s t) s t q.1.1 q.1.2 (fun n => ξ (Law.dense L n) q.2) :=
    (measurable_massFun_joint η hc s t).comp (measurable_fst.prodMk (hreadm.comp measurable_snd))
  have hall : ∀ᵐ z ∂(volume : Measure (Plane × Plane)), ∀ᵐ ω ∂P,
      ∫⁻ X, ENNReal.ofReal (weight η d v ξ (Icc s t ∩ Icc s t) X ω) ∂bridge s t z.1 z.2 =
        massFunSide η d v L (Icc s t ∩ Icc s t) s t z.1 z.2 (fun n => ξ (Law.dense L n) ω) :=
    Eventually.of_forall fun z => ae_mass_eq_massFun_side η hc s t z.1 z.2 hξ
  rw [Measure.ae_ae_comm (p := fun (z : Plane × Plane) (ω : Ω) =>
    ∫⁻ X, ENNReal.ofReal (weight η d v ξ (Icc s t ∩ Icc s t) X ω) ∂bridge s t z.1 z.2 =
      massFunSide η d v L (Icc s t ∩ Icc s t) s t z.1 z.2 (fun n => ξ (Law.dense L n) ω))
    (measurableSet_eq_fun hM1 hM2)] at hall
  filter_upwards [hall] with ω hω
  rw [flowKernelOf, Kernel.withDensity_apply _ (measurable_flowDensity η hd hv s t),
    Kernel.const_apply, kernelFlow]
  refine withDensity_congr_ae ?_
  filter_upwards [hω] with z hz
  rw [transitionKernel, hz, flowDensity]

/-- **The law of the flows does not depend on the white noise**: integrals of the flows against
strongly measurable functions have the same finite-dimensional laws. -/
public theorem sameFddLaw_kernelFlow (hd : 0 < d) (hv : 0 ≤ v)
    {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁}
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {ξ₁ : NoiseSpace L → Ω₁ → ℝ} {ξ₂ : NoiseSpace L → Ω₂ → ℝ}
    (hξ₁ : IsWhiteNoise L ξ₁ P₁) (hξ₂ : IsWhiteNoise L ξ₂ P₂)
    {ι : Type*} (s t : ι → ℝ) (g : ι → Plane × Plane → ℝ)
    (hg : ∀ i, StronglyMeasurable (g i)) :
    SameFddLaw P₁ (fun i ω => ∫ z, g i z ∂(kernelFlow η d v ξ₁ (s i) (t i) ω))
      P₂ (fun i ω => ∫ z, g i z ∂(kernelFlow η d v ξ₂ (s i) (t i) ω)) := by
  intro n j
  let G : (NoiseSpace L → ℝ) → Fin n → ℝ := fun c k =>
    ∫ z, g (j k) z ∂(flowKernelOf η d v L (s (j k)) (t (j k)) (fun m => c (Law.dense L m)))
  have hG : Measurable G := by
    refine measurable_pi_iff.2 fun k => ?_
    have hΦ := StronglyMeasurable.integral_kernel_prod_right
      (κ := flowKernelOf η d v L (s (j k)) (t (j k))) (f := fun _ z => g (j k) z)
      ((hg (j k)).comp_measurable measurable_snd)
    exact hΦ.measurable.comp measurable_restrictDense
  have key {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace L → Ω → ℝ} (hξ : IsWhiteNoise L ξ P) :
      P.map (fun ω k => ∫ z, g (j k) z ∂(kernelFlow η d v ξ (s (j k)) (t (j k)) ω)) =
        (P.map fun ω h => ξ h ω).map G := by
    rw [Measure.map_map hG (measurable_read hξ)]
    refine Measure.map_congr ?_
    filter_upwards [ae_all_iff.2 fun k => ae_kernelFlow_eq η hd hv (s (j k)) (t (j k)) hξ]
      with ω hω
    funext k
    simp only [Function.comp_apply, G, hω k]
  rw [key hξ₁, key hξ₂, Foundations.noiseLaw L Ω₁ P₁ ξ₁ hξ₁ Ω₂ P₂ ξ₂ hξ₂]

end KPZ.SHF.Units
