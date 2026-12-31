module

public import KPZ.Proofs.Foundations.Flow.Value.ProductPath
public import KPZ.Proofs.Foundations.Flow.Value.CellTransfer
import KPZ.Proofs.Foundations.FeynmanKac.PiSplit
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import KPZ.Proofs.Foundations.Weight.Profile
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Sec09a.LocalTest.EndpointDensities
import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Reading out periodic tests at a later time

Condition the deterministic bridges on the end of the active interval and
periodize the two-time law. The resulting transfer is the torus transfer
of Section 5.1.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace KPZ.Foundations.Value

open FeynmanKac

variable {n : ℕ} {l : ℝ≥0∞}

private theorem bridge_interior_lintegral {t r S : ℝ} (htr : t < r) (hrS : r < S)
    (z y : Fin n → Plane) {f : (Fin n → Plane) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ X, f (evalPositions r X) ∂Measure.pi (fun i => bridge t S (z i) (y i)) =
      ∫⁻ x, joinDensityPi t r S z y x * f x := by
  have he (X : Fin n → Path) : evalPositions r (fun i => Path.clamp r S (X i)) = evalPositions r X :=
    funext fun i => clamp_apply_of_mem (X i) le_rfl hrS.le
  have hsplit := piSplit htr hrS z y (F₁ := fun _ => 1) measurable_const
    (F₂ := fun X => f (evalPositions r X)) (hf.comp (measurable_evalPositions r))
  simp only [he, one_mul, lintegral_const, measure_univ, mul_one] at hsplit
  rw [hsplit]
  apply lintegral_congr
  intro x
  congr 1
  rw [lintegral_pi_bridge r S x y (F := fun X => f (evalPositions r X))
    (hf.comp (measurable_evalPositions r))]
  calc
    _ = ∫⁻ _b : Fin n → C(unitInterval, Plane), f x ∂Measure.pi (fun _ => stdBridge) := by
      apply lintegral_congr_ae
      filter_upwards [ae_pi_zero n] with b hb
      exact congrArg f (funext fun i => bridgePath_start r S (x i) (y i) (b i) (hb i))
    _ = _ := by simp

private theorem pi_smul_value {A : Type*} [MeasurableSpace A] (m : Measure A) [IsFiniteMeasure m]
    (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    Measure.pi (fun _ : Fin n => c • m) = c ^ n • Measure.pi (fun _ : Fin n => m) := by
  let := Measure.smul_finite m hc
  apply Measure.pi_eq
  intro A hA
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

variable {η : Mollifier} {d v : ℝ} {Ω : Type} [MeasurableSpace Ω]
variable {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}

private theorem suffix_readout_lintegral (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hlt : l < ⊤)
    (hξ : IsWhiteNoise l ξ P) {t r S : ℝ} (ht : 0 < t) (htr : t < r) (hrS : r < S)
    {h H : Height} (hH : IsPeriodic l H) [IsProbabilityMeasure (maximiser S h 0)]
    {ω : Ω} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : ((endpointBridge S h 0).withDensity
      (fun X => ENNReal.ofReal (weight η d v ξ (Icc 0 t) X ω))).map (fun X => X t) =
        c • maximiser (S-t) H 0)
    {k f : (Fin n → Plane) → ℝ≥0∞} (hk : Measurable k) (hf : Measurable f)
    (hkp : IsPeriodicTest l k) (hfp : IsPeriodicTest l f) :
    ∫⁻ X, k (evalPositions t X) * f (evalPositions r X) *
      (∏ i, ENNReal.ofReal (weight η d v ξ (Icc 0 t) (X i) ω))
        ∂Measure.pi (fun _ : Fin n => endpointBridge S h 0) =
    c ^ n * ∫⁻ z, k z * (∫⁻ x, f x ∂Trial.transferKernel l n ((S-r,S-t),z))
      ∂Measure.pi (fun _ : Fin n => maximiser (S-t) H 0) := by
  let μ := endpointBridge S h 0
  let m := maximiser (S-t) H 0
  let W (X : Path) := ENNReal.ofReal (weight η d v ξ (Icc 0 t) X ω)
  let K (X : Fin n → Path) := k (evalPositions t X) * ∏ i, W (X i)
  let Q (z : Fin n → Plane) := ∫⁻ X, joinDensityPi t r S z 0 X * f X
  have hW : Measurable W :=
    (measurable_valueWeight (η := η) hd hv hl hξ t ω).ennreal_ofReal
  let := periodicMaximiser_probability (sub_pos.mpr (htr.trans hrS)) hl hlt hH 0
  let hμ : IsProbabilityMeasure μ := by
    constructor
    change endpointBridge S h 0 univ = 1
    rw [endpointBridge, Measure.bind_apply MeasurableSet.univ]
    · simp
    · exact Kernel.aemeasurable _
  let := Measure.smul_finite m hc
  have hK : Measurable K :=
    (hk.comp (measurable_evalPositions t)).mul
      (Finset.measurable_prod _ fun i _ => hW.comp (measurable_pi_apply i))
  have hClamp (X : Fin n → Path) : K (fun i => Path.clamp 0 t (X i)) = K X := by
    unfold K
    have he : evalPositions t (fun i => Path.clamp 0 t (X i)) = evalPositions t X :=
      funext fun i => clamp_apply_of_mem (X i) ht.le le_rfl
    rw [he]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg ENNReal.ofReal (WeightAux.weight_congr η d v ξ
      (fun s hs => clamp_apply_of_mem (X i) hs.1 hs.2) ω)
  have hQ : Measurable Q := by
    have hPm (i : Fin n) : Measurable (fun p : (Fin n → Plane) × (Fin n → Plane) =>
        joinDensity t r S (p.1 i) 0 (p.2 i)) := by
      unfold joinDensity
      exact ((by
        have hcs : Continuous (heatKernel (r - t)) := by unfold heatKernel; fun_prop
        have hcr : Continuous (heatKernel (S - r)) := by unfold heatKernel; fun_prop
        have hct : Continuous (heatKernel (S - t)) := by unfold heatKernel; fun_prop
        fun_prop) : Measurable (fun p : (Fin n → Plane) × (Fin n → Plane) =>
          heatKernel (r - t) (p.2 i - p.1 i) * heatKernel (S - r) (0 - p.2 i) /
            heatKernel (S - t) (0 - p.1 i))).ennreal_ofReal
    exact ((Finset.measurable_prod _ (fun i _ => hPm i)).mul (hf.comp measurable_snd)
      (g := fun p : (Fin n → Plane) × (Fin n → Plane) => f p.2)).lintegral_prod_right'
  calc
    _ = ∫⁻ X, K X * f (evalPositions r X) ∂Measure.pi (fun _ : Fin n => μ) := by
      apply lintegral_congr
      intro X
      unfold K W
      ac_rfl
    _ = ∫⁻ X, K X * Q (evalPositions t X) ∂Measure.pi (fun _ : Fin n => μ) := by
      rw [lintegral_endpointBridge_pi S h 0 (F := fun X => K X * f (evalPositions r X))
        (hK.mul (hf.comp (measurable_evalPositions r))),
        lintegral_endpointBridge_pi S h 0 (F := fun X => K X * Q (evalPositions t X))
          (hK.mul (hQ.comp (measurable_evalPositions t)))]
      apply lintegral_congr
      intro z
      have hs := suffix_average_bridge ht htr.le hrS z (fun _ => 0) hK hClamp hf
      dsimp only at hs
      rw [hs]
      simp_rw [bridge_interior_lintegral htr hrS _ (fun _ => 0) hf]
      rfl
    _ = ∫⁻ X, (k (evalPositions t X) * Q (evalPositions t X)) * ∏ i, W (X i)
        ∂Measure.pi (fun _ : Fin n => μ) := by
      apply lintegral_congr
      intro X
      unfold K
      ac_rfl
    _ = c ^ n * ∫⁻ z, k z * Q z ∂Measure.pi (fun _ : Fin n => m) := by
      rw [lintegral_weightedEndpoint_pi μ hW hmap (F := fun z => k z * Q z) (hk.mul hQ),
        pi_smul_value m c hc, lintegral_smul_measure, smul_eq_mul]
    _ = _ := by
      unfold Q m
      rw [lintegral_maximiser_transfer hl hlt htr hrS hH hk hf hkp hfp]
      have hDiff : r - t = (S - t) - (S - r) := by ring
      simp_rw [hDiff, torusFree_lintegral_kernel hl hlt (sub_pos.mpr hrS) (sub_lt_sub_left htr S) f hf]

private theorem initial_readout_lintegral (hl : 0 < l) (hlt : l < ⊤)
    {r S : ℝ} (hr : 0 < r) (hrS : r < S) {h : Height} (hh : IsPeriodic l h)
    [IsProbabilityMeasure (maximiser S h 0)] {f : (Fin n → Plane) → ℝ≥0∞}
    (hf : Measurable f) (hfp : IsPeriodicTest l f) :
    ∫⁻ X, f (evalPositions r X) ∂Measure.pi (fun _ : Fin n => endpointBridge S h 0) =
      ∫⁻ z, (∫⁻ x, f x ∂Trial.transferKernel l n ((S-r,S),z))
        ∂Measure.pi (fun _ : Fin n => maximiser S h 0) := by
  rw [lintegral_endpointBridge_pi S h 0 (F := fun X => f (evalPositions r X))
    (hf.comp (measurable_evalPositions r))]
  simp_rw [bridge_interior_lintegral hr hrS _ (fun _ => 0) hf]
  have h := lintegral_maximiser_transfer hl hlt hr hrS hh
    (k := fun _ => 1) measurable_const hf (fun _ _ _ => rfl) hfp
  simp only [one_mul, sub_zero] at h
  simp only [← Pi.zero_def] at *
  rw [h]
  apply lintegral_congr
  intro z
  have hDiff : r = S - (S - r) := by ring
  calc
    _ = torusFree l (S - (S - r)) (S - r) f z :=
      congrArg (fun δ => torusFree l δ (S-r) f z) hDiff
    _ = _ := torusFree_lintegral_kernel hl hlt (sub_pos.mpr hrS) (by linarith) f hf z

private theorem bounded_integral_from_lintegral {A : Type*} [MeasurableSpace A]
    {μ ν : Measure A} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {H : A → ℝ}
    (hH : Measurable H) {B : ℝ} (hB : ∀ a, |H a| ≤ B)
    (hpos : (∫⁻ a, ENNReal.ofReal (H a) ∂μ) = ∫⁻ a, ENNReal.ofReal (H a) ∂ν)
    (hneg : (∫⁻ a, ENNReal.ofReal (-H a) ∂μ) = ∫⁻ a, ENNReal.ofReal (-H a) ∂ν) :
    ∫ a, H a ∂μ = ∫ a, H a ∂ν := by
  let G (a : A) := max (H a) 0
  let F (a : A) := max (-H a) 0
  have hB0 : ∀ a, 0 ≤ B := fun a => (abs_nonneg _).trans (hB a)
  have hG₀ (a) : 0 ≤ G a := le_max_right _ _
  have hF₀ (a) : 0 ≤ F a := le_max_right _ _
  have hG (μ' : Measure A) [IsFiniteMeasure μ'] : Integrable G μ' :=
    Integrable.of_bound (hH.max measurable_const).aestronglyMeasurable B
      (ae_of_all _ fun a => by
        rw [Real.norm_of_nonneg (hG₀ a)]
        exact max_le ((le_abs_self _).trans (hB a)) (hB0 a))
  have hF (μ' : Measure A) [IsFiniteMeasure μ'] : Integrable F μ' :=
    Integrable.of_bound (hH.neg.max measurable_const).aestronglyMeasurable B
      (ae_of_all _ fun a => by
        rw [Real.norm_of_nonneg (hF₀ a)]
        exact max_le ((neg_le_abs _).trans (hB a)) (hB0 a))
  have hG1 (a : A) : ENNReal.ofReal (G a) = ENNReal.ofReal (H a) := by simp [G]
  have hF1 (a : A) : ENNReal.ofReal (F a) = ENNReal.ofReal (-H a) := by simp [F]
  have eG := congrArg ENNReal.toReal hpos
  have eF := congrArg ENNReal.toReal hneg
  simp_rw [← hG1, ← ofReal_integral_eq_lintegral_ofReal (hG _) (ae_of_all _ hG₀),
    ENNReal.toReal_ofReal (integral_nonneg hG₀)] at eG
  simp_rw [← hF1, ← ofReal_integral_eq_lintegral_ofReal (hF _) (ae_of_all _ hF₀),
    ENNReal.toReal_ofReal (integral_nonneg hF₀)] at eF
  have hsplit : H = fun a => G a - F a := funext fun a => by
    rcases le_total 0 (H a) with h | h
    · simp [G, F, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [G, F, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  rw [hsplit, integral_sub (hG μ) (hF μ), integral_sub (hG ν) (hF ν), eG, eF]

theorem initial_readout (hl : 0 < l) (hlt : l < ⊤) {r S : ℝ} (hr : 0 < r) (hrS : r < S)
    {h : Height} (hh : IsPeriodic l h) {f : (Fin n → Plane) → ℝ}
    (hf : Measurable f) (hfp : IsPeriodicTest l f) {B : ℝ} (hB : ∀ X, |f X| ≤ B) :
    ∫ X, f (evalPositions r X) ∂Measure.pi (fun _ : Fin n => endpointBridge S h 0) =
      ∫ z, freeTransfer l (S-r) S f z ∂Measure.pi (fun _ : Fin n => maximiser S h 0) := by
  let m := maximiser S h 0
  let K := (Trial.transferKernel l n).comap (fun z : Fin n → Plane => ((S-r,S),z))
    measurable_prodMk_left
  let := periodicMaximiser_probability (hr.trans hrS) hl hlt hh 0
  let := endpointBridge_probability (hr.trans hrS) hl hlt hh 0
  let := Trial.transferKernel_markov hl hlt n
  let Λ := Measure.pi fun _ : Fin n => endpointBridge S h 0
  let ν := Measure.pi (fun _ : Fin n => m) ⊗ₘ K
  let e (X : Fin n → Path) : (Fin n → Plane) × (Fin n → Plane) := (evalPositions r X, evalPositions r X)
  have he : Measurable e := (measurable_evalPositions r).prodMk (measurable_evalPositions r)
  have heq {g : (Fin n → Plane) → ℝ≥0∞} (hg : Measurable g) (hgp : IsPeriodicTest l g) :
      ∫⁻ p, g p.2 ∂(Λ.map e) = ∫⁻ p, g p.2 ∂ν := by
    have hg' : Measurable (fun p : (Fin n → Plane) × (Fin n → Plane) => g p.2) :=
      hg.comp measurable_snd
    rw [lintegral_map hg' he, Measure.lintegral_compProd hg']
    simpa only [e, Λ, m, K, Kernel.comap_apply] using initial_readout_lintegral hl hlt hr hrS hh hg hgp
  have hF : Measurable (fun p : (Fin n → Plane) × (Fin n → Plane) => f p.2) :=
    hf.comp measurable_snd
  have hbb : ∀ p : (Fin n → Plane) × (Fin n → Plane), |f p.2| ≤ B := fun p => hB p.2
  have hR := bounded_integral_from_lintegral hF hbb (heq hf.ennreal_ofReal (fun β hβ X =>
    congrArg ENNReal.ofReal (hfp β hβ X))) (heq hf.neg.ennreal_ofReal (fun β hβ X =>
      congrArg (fun u => ENNReal.ofReal (-u)) (hfp β hβ X)))
  rw [integral_map he.aemeasurable hF.aestronglyMeasurable,
    Measure.integral_compProd (Integrable.of_bound hF.aestronglyMeasurable B (ae_of_all _ hbb))] at hR
  simpa only [e, Λ, m, K, Kernel.comap_apply, Trial.transferKernel_integral (sub_pos.mpr hrS) f hf]
    using hR

@[expose] def weightedPathMeasure (μ : Measure Path) (t : ℝ) (ω : Ω)
    (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) : Measure Path :=
  μ.withDensity fun X => ENNReal.ofReal (weight η d v ξ (Icc 0 t) X ω)

omit [MeasurableSpace Ω] in
theorem weightedPathMeasure_finite {t : ℝ} {μ : Measure Path} {ω : Ω}
    {ν : Measure Plane} [IsFiniteMeasure ν]
    (hmap : (weightedPathMeasure μ t ω η d v ξ).map (fun X => X t) = ν) :
    IsFiniteMeasure (weightedPathMeasure μ t ω η d v ξ) := by
  constructor
  have he : Measurable (fun X : Path => X t) := ContinuousMap.measurable_eval t
  calc
    _ = ((weightedPathMeasure μ t ω η d v ξ).map (fun X => X t)) univ := by
      rw [Measure.map_apply he MeasurableSet.univ, preimage_univ]
    _ = ν univ := congrArg (fun m : Measure Plane => m univ) hmap
    _ < ⊤ := measure_lt_top _ _

theorem suffix_readout (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hlt : l < ⊤)
    (hξ : IsWhiteNoise l ξ P) {t r S : ℝ} (ht : 0 < t) (htr : t < r) (hrS : r < S)
    {h H : Height} (hH : IsPeriodic l H) [IsProbabilityMeasure (maximiser S h 0)]
    {ω : Ω} {c : ℝ} (hc : 0 ≤ c)
    (hmap : (weightedPathMeasure (endpointBridge S h 0) t ω η d v ξ).map (fun X => X t) =
        ENNReal.ofReal c • maximiser (S-t) H 0)
    {k f : (Fin n → Plane) → ℝ} (hk : Measurable k) (hf : Measurable f)
    (hkp : IsPeriodicTest l k) (hfp : IsPeriodicTest l f)
    (hk0 : ∀ z, 0 ≤ k z) {B C : ℝ} (hB : ∀ z, |k z| ≤ B) (hC : ∀ z, |f z| ≤ C) :
    ∫ X, k (evalPositions t X) * f (evalPositions r X)
      ∂Measure.pi (fun _ : Fin n => weightedPathMeasure (endpointBridge S h 0) t ω η d v ξ) =
      c ^ n * ∫ z, k z * freeTransfer l (S-r) (S-t) f z
        ∂Measure.pi (fun _ : Fin n => maximiser (S-t) H 0) := by
  let μ := endpointBridge S h 0
  let m := maximiser (S-t) H 0
  let W (X : Path) := ENNReal.ofReal (weight η d v ξ (Icc 0 t) X ω)
  let wp := weightedPathMeasure μ t ω η d v ξ
  let K := (Trial.transferKernel l n).comap (fun z : Fin n → Plane => ((S-r,S-t),z))
    measurable_prodMk_left
  let := periodicMaximiser_probability (sub_pos.mpr (htr.trans hrS)) hl hlt hH 0
  let := Measure.smul_finite m (ENNReal.ofReal_ne_top (r := c))
  let := weightedPathMeasure_finite hmap
  let := Trial.transferKernel_markov hl hlt n
  let Λ := Measure.pi fun _ : Fin n => wp
  let ν := (ENNReal.ofReal c)^n • (Measure.pi (fun _ : Fin n => m) ⊗ₘ K)
  let _ := Measure.smul_finite (Measure.pi (fun _ : Fin n => m) ⊗ₘ K)
    (ENNReal.pow_ne_top (n := n) (ENNReal.ofReal_ne_top (r := c)))
  let e (X : Fin n → Path) := (evalPositions t X, evalPositions r X)
  have he : Measurable e := (measurable_evalPositions t).prodMk (measurable_evalPositions r)
  have hW : Measurable W :=
    (measurable_valueWeight (η := η) hd hv hl hξ t ω).ennreal_ofReal
  let hμ : IsProbabilityMeasure μ := by
    constructor
    change endpointBridge S h 0 univ = 1
    rw [endpointBridge, Measure.bind_apply MeasurableSet.univ]
    · simp
    · exact Kernel.aemeasurable _
  have hD : Measurable (fun X : Fin n → Path => ∏ i, W (X i)) :=
    Finset.measurable_prod _ fun i _ => hW.comp (measurable_pi_apply i)
  have hΛ : Λ = (Measure.pi fun _ : Fin n => μ).withDensity (fun X => ∏ i, W (X i)) :=
    LocalTest.pi_withDensity _ _ (fun _ => hW)
  have heq {g : (Fin n → Plane) → ℝ≥0∞} (hg : Measurable g) (hgp : IsPeriodicTest l g) :
      ∫⁻ p, ENNReal.ofReal (k p.1) * g p.2 ∂(Λ.map e) =
        ∫⁻ p, ENNReal.ofReal (k p.1) * g p.2 ∂ν := by
    have hF : Measurable (fun p : (Fin n → Plane) × (Fin n → Plane) =>
        ENNReal.ofReal (k p.1) * g p.2) :=
      (hk.ennreal_ofReal.comp measurable_fst).mul (hg.comp measurable_snd)
    rw [lintegral_map hF he, hΛ, lintegral_withDensity_eq_lintegral_mul _ hD
      (g := fun a => ENNReal.ofReal (k (e a).1) * g (e a).2) (hF.comp he)]
    change _ = ∫⁻ p, _ ∂((ENNReal.ofReal c)^n • (Measure.pi (fun _ : Fin n => m) ⊗ₘ K))
    rw [lintegral_smul_measure, smul_eq_mul, Measure.lintegral_compProd hF]
    simp_rw [Pi.mul_apply, e, K, Kernel.comap_apply, lintegral_const_mul _ hg]
    have h := suffix_readout_lintegral hd hv hl hlt hξ ht htr hrS hH ENNReal.ofReal_ne_top
      hmap hk.ennreal_ofReal hg (fun β hβ X => congrArg ENNReal.ofReal (hkp β hβ X)) hgp
    rw [← h]
    apply lintegral_congr
    intro X
    unfold W
    ac_rfl
  have hF : Measurable (fun p : (Fin n → Plane) × (Fin n → Plane) => k p.1 * f p.2) :=
    (hk.comp measurable_fst).mul (hf.comp measurable_snd)
  have hBC : ∀ p : (Fin n → Plane) × (Fin n → Plane), |k p.1 * f p.2| ≤ B*C := fun p => by
    rw [abs_mul]
    exact mul_le_mul (hB _) (hC _) (abs_nonneg _) ((abs_nonneg _).trans (hB p.1))
  have hpos := heq (g := fun z => ENNReal.ofReal (f z)) hf.ennreal_ofReal (fun β hβ X => congrArg ENNReal.ofReal (hfp β hβ X))
  have hneg := heq (g := fun z => ENNReal.ofReal (-f z)) hf.neg.ennreal_ofReal (fun β hβ X =>
    congrArg (fun u => ENNReal.ofReal (-u)) (hfp β hβ X))
  have hhpos (p : (Fin n → Plane) × (Fin n → Plane)) :
      ENNReal.ofReal (k p.1) * ENNReal.ofReal (f p.2) = ENNReal.ofReal (k p.1 * f p.2) :=
    (ENNReal.ofReal_mul (hk0 _)).symm
  have hhneg (p : (Fin n → Plane) × (Fin n → Plane)) :
      ENNReal.ofReal (k p.1) * ENNReal.ofReal (-f p.2) = ENNReal.ofReal (-(k p.1 * f p.2)) := by
    rw [← mul_neg, ENNReal.ofReal_mul (hk0 _)]
  simp_rw [hhpos] at hpos
  simp_rw [hhneg] at hneg
  have hR := bounded_integral_from_lintegral hF hBC hpos hneg
  rw [integral_map he.aemeasurable hF.aestronglyMeasurable] at hR
  change _ = ∫ p, _ ∂((ENNReal.ofReal c)^n • (Measure.pi (fun _ : Fin n => m) ⊗ₘ K)) at hR
  have hFi : Integrable (fun p : (Fin n → Plane) × (Fin n → Plane) => k p.1 * f p.2)
      (Measure.pi (fun _ : Fin n => m) ⊗ₘ K) :=
    Integrable.of_bound hF.aestronglyMeasurable (B*C) (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]
      exact hBC p)
  rw [integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal hc, smul_eq_mul,
    Measure.integral_compProd hFi] at hR
  simp_rw [integral_const_mul, K, Kernel.comap_apply,
    Trial.transferKernel_integral (sub_pos.mpr hrS) f hf] at hR
  exact hR

end KPZ.Foundations.Value
