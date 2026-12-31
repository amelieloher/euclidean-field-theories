module

import KPZ.Proofs.Sec05.Trial.Signed
public import KPZ.Proofs.Foundations.Flow.Value.Readout
import KPZ.Proofs.Foundations.FeynmanKac.Measurability
import KPZ.Proofs.Sec09a.LocalTest.EndpointDensities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Reading out the time-integrated source

The future path test is a terminal observation plus the integral of the
source. Fubini for the weighted path measures turns the two pieces into
the mild free transfer in Section 5.1.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.Value

variable {n : ℕ} {l : ℝ≥0∞}
variable {η : Mollifier} {d v : ℝ} {Ω : Type} [MeasurableSpace Ω]
variable {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}

private theorem freeTransfer_bound (hl : 0 < l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 0 < r) {f : (Fin n → Plane) → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ X, |f X| ≤ C) (Z : Fin n → Plane) : |freeTransfer l r t f Z| ≤ C := by
  let := Trial.transferKernel_markov hl hlt n
  rw [← Trial.transferKernel_integral hr f hf, ← Real.norm_eq_abs]
  have hh := norm_integral_le_of_norm_le_const (f := f) (μ := Trial.transferKernel l n ((r,t),Z))
    (C := C) (ae_of_all _ fun X => by simpa only [Real.norm_eq_abs] using hC X)
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using hh

private theorem measurable_transferredSource (hl : 0 < l) (hlt : l < ⊤) (S t : ℝ)
    {b : ℝ → (Fin n → Plane) → ℝ} (hb : Measurable (Function.uncurry b)) :
    Measurable (fun p : ℝ × (Fin n → Plane) =>
      ∫ x, b p.1 x ∂Trial.transferKernel l n ((S - p.1, S-t),p.2)) := by
  let k := Trial.transferKernel l n
  let f (p : ℝ × (Fin n → Plane)) : (ℝ × ℝ) × (Fin n → Plane) := ((S - p.1, S-t), p.2)
  have hf : Measurable f := ((measurable_const.sub measurable_fst).prodMk measurable_const).prodMk
    measurable_snd
  let K := k.comap f hf
  let := Trial.transferKernel_markov hl hlt n
  have h : Measurable (fun p : (ℝ × (Fin n → Plane)) × (Fin n → Plane) => b p.1.1 p.2) :=
    hb.comp (measurable_fst.fst.prodMk measurable_snd)
  exact (h.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable

private theorem integral_backward_source {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] {t T : ℝ} (ht : t ≤ T) {b : ℝ → A → ℝ}
    (hb : Measurable (Function.uncurry b)) {B : ℝ} (hB : ∀ r ∈ Ioc t T, ∀ a, |b r a| ≤ B)
    {k : A → ℝ} (hk : Measurable k) {C : ℝ} (hC : ∀ a, |k a| ≤ C) :
    (∫ a, k a * (∫ r in t..T, b r a) ∂μ) =
      ∫ r in t..T, ∫ a, k a * b r a ∂μ := by
  simp_rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht]
  symm
  let τ := (volume : Measure ℝ).restrict (Ioc t T)
  apply integral_integral_swap (μ := τ) (ν := μ)
  have hm : Measurable (fun p : ℝ × A => k p.2 * b p.1 p.2) := (hk.comp measurable_snd).mul hb
  apply Integrable.of_bound hm.aestronglyMeasurable (C * B)
  have htAE : ∀ᵐ r ∂τ, r ∈ Ioc t T := ae_restrict_mem measurableSet_Ioc
  have hAE : ∀ᵐ p : ℝ × A ∂τ.prod μ, p.1 ∈ Ioc t T :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
      (htAE.mono fun _ hr => ae_of_all _ fun _ => hr)
  filter_upwards [hAE] with p hp
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC p.2) (hB p.1 hp p.2) (abs_nonneg _) ((abs_nonneg _).trans (hC p.2))

private theorem integral_mild_eq {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] {t T : ℝ} (ht : t ≤ T)
    {g k : A → ℝ} (hg : Measurable g) (hk : Measurable k)
    {b : ℝ → A → ℝ} (hb : Measurable (Function.uncurry b))
    {B C : ℝ} (hB : ∀ r ∈ Ioc t T, ∀ a, |b r a| ≤ B)
    (hG : ∀ a, |g a| ≤ B) (hC : ∀ a, |k a| ≤ C) :
    (∫ a, k a * (g a + ∫ r in t..T, b r a) ∂μ) =
      (∫ a, k a * g a ∂μ) + ∫ r in t..T, ∫ a, k a * b r a ∂μ := by
  have hInt : Measurable (fun a => ∫ r in t..T, b r a) :=
    FeynmanKac.measurable_intervalIntegral (hb.comp measurable_swap) measurable_const measurable_const
  have hBound (a) : |∫ r in t..T, b r a| ≤ B * (T-t) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun r => b r a)
      (a := t) (b := T) (C := B) (by
        intro r hr
        simpa only [Real.norm_eq_abs] using hB r (uIoc_of_le ht ▸ hr) a)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht)] using hh
  simp_rw [mul_add]
  have hi₁ : Integrable (fun a => k a * g a) μ :=
    Trial.integrable_bounded (hk.mul hg) (B := C * B) (fun a => by
      rw [abs_mul]
      exact mul_le_mul (hC a) (hG a) (abs_nonneg _) ((abs_nonneg _).trans (hC a)))
  have hi₂ : Integrable (fun a => k a * (∫ r in t..T, b r a)) μ :=
    Trial.integrable_bounded (hk.mul hInt) (B := C * (B * (T-t))) (fun a => by
      rw [abs_mul]
      exact mul_le_mul (hC a) (hBound a) (abs_nonneg _) ((abs_nonneg _).trans (hC a)))
  rw [integral_add hi₁ hi₂, integral_backward_source ht hb hB hk hC]

omit [MeasurableSpace Ω] in
theorem testAt_as_weighted_integral {μ : Measure Path} [IsFiniteMeasure μ] {t : ℝ} {ω : Ω}
    (hW : Measurable (fun X => weight η d v ξ (Icc 0 t) X ω))
    (F : (Fin n → Path) → ℝ) :
    testAt η d v ξ t (Measure.pi fun _ : Fin n => μ) F ω =
      ∫ X, F X ∂Measure.pi (fun _ : Fin n => weightedPathMeasure μ t ω η d v ξ) := by
  have hD : Measurable (fun X : Fin n → Path =>
      ∏ i, ENNReal.ofReal (weight η d v ξ (Icc 0 t) (X i) ω)) :=
    Finset.measurable_prod _ fun i _ => hW.ennreal_ofReal.comp (measurable_pi_apply i)
  rw [weightedPathMeasure, LocalTest.pi_withDensity _ _ (fun _ => hW.ennreal_ofReal),
    integral_withDensity_eq_integral_toReal_smul hD
      (ae_of_all _ fun _ => (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top).lt_top)]
  simp only [testAt, ENNReal.toReal_prod, smul_eq_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun X => by
    have hp (i : Fin n) : (ENNReal.ofReal (weight η d v ξ (Icc 0 t) (X i) ω)).toReal =
        weight η d v ξ (Icc 0 t) (X i) ω := ENNReal.toReal_ofReal (Real.exp_nonneg _)
    simp only [hp, mul_comm]

omit [MeasurableSpace Ω] in
theorem weighted_integral_endpoint {t : ℝ} {μ : Measure Path} [IsFiniteMeasure μ] {ω : Ω}
    {m : Measure Plane} [IsFiniteMeasure m] {c : ℝ} (hc : 0 ≤ c)
    (hmap : (weightedPathMeasure μ t ω η d v ξ).map (fun X => X t) = ENNReal.ofReal c • m)
    {f : (Fin n → Plane) → ℝ} (hf : Measurable f) :
    ∫ X, f (evalPositions t X) ∂Measure.pi (fun _ : Fin n => weightedPathMeasure μ t ω η d v ξ) =
      c^n * ∫ z, f z ∂Measure.pi (fun _ : Fin n => m) := by
  let := Measure.smul_finite m (ENNReal.ofReal_ne_top (r := c))
  let := weightedPathMeasure_finite hmap
  let p := weightedPathMeasure μ t ω η d v ξ
  have he := ContinuousMap.measurable_eval (X := ℝ) (Y := Plane) t
  have hP : (Measure.pi fun _ : Fin n => p).map (evalPositions t) =
      Measure.pi (fun _ : Fin n => ENNReal.ofReal c • m) := by
    change (Measure.pi fun _ : Fin n => p).map (fun X i => X i t) = _
    rw [Measure.pi_map_pi (fun _ => he.aemeasurable)]
    exact congrArg Measure.pi (funext fun _ => hmap)
  have hS : Measure.pi (fun _ : Fin n => ENNReal.ofReal c • m) =
      (ENNReal.ofReal c)^n • Measure.pi (fun _ : Fin n => m) := by
    apply Measure.pi_eq
    intro A hA
    rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
    simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [← integral_map (measurable_evalPositions t).aemeasurable hf.aestronglyMeasurable, hP, hS,
    integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal hc, smul_eq_mul]

theorem mild_integral_readout (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hlt : l < ⊤)
    (hξ : IsWhiteNoise l ξ P) {t T S : ℝ} (ht : 0 < t) (htT : t < T) (hTS : T < S)
    {h H : Height} (hH : IsPeriodic l H) [IsProbabilityMeasure (maximiser S h 0)]
    {ω : Ω} {c : ℝ} (hc : 0 ≤ c)
    (hmap : (weightedPathMeasure (endpointBridge S h 0) t ω η d v ξ).map (fun X => X t) =
        ENNReal.ofReal c • maximiser (S-t) H 0)
    {k gT g : (Fin n → Plane) → ℝ} {b : ℝ → (Fin n → Plane) → ℝ}
    (hk : Measurable k) (hgT : Measurable gT) (hb : Measurable (Function.uncurry b))
    (hkp : IsPeriodicTest l k) (hgTp : IsPeriodicTest l gT)
    (hbp : ∀ r ∈ Ioc t T, IsPeriodicTest l (b r))
    (hk0 : ∀ z, 0 ≤ k z) {B C : ℝ} (hC : ∀ z, |k z| ≤ C)
    (hGT : ∀ z, |gT z| ≤ B) (hB : ∀ r ∈ Ioc t T, ∀ z, |b r z| ≤ B)
    (hMild : ∀ z, g z = freeTransfer l (S-T) (S-t) gT z +
      ∫ r in t..T, freeTransfer l (S-r) (S-t) (b r) z) :
    ∫ X, k (evalPositions t X) * mildPathTest T gT b t X
      ∂Measure.pi (fun _ : Fin n => weightedPathMeasure (endpointBridge S h 0) t ω η d v ξ) =
      c^n * ∫ z, k z * g z ∂Measure.pi (fun _ : Fin n => maximiser (S-t) H 0) := by
  let μ := endpointBridge S h 0
  let m := maximiser (S-t) H 0
  let := periodicMaximiser_probability (sub_pos.mpr (htT.trans hTS)) hl hlt hH 0
  let := Measure.smul_finite m (ENNReal.ofReal_ne_top (r := c))
  let := weightedPathMeasure_finite hmap
  let := Trial.transferKernel_markov hl hlt n
  let Λ := Measure.pi fun _ : Fin n => weightedPathMeasure μ t ω η d v ξ
  let ν := Measure.pi fun _ : Fin n => m
  let b₁ (r : ℝ) (X : Fin n → Path) := b r (evalPositions r X)
  let b₂ (r : ℝ) (z : Fin n → Plane) :=
    ∫ x, b r x ∂Trial.transferKernel l n ((S-r,S-t),z)
  let g₂ (z : Fin n → Plane) := freeTransfer l (S-T) (S-t) gT z
  have hb₁ : Measurable (Function.uncurry b₁) :=
    hb.comp (measurable_fst.prodMk measurable_evalPositions_joint)
  have hb₂ := measurable_transferredSource hl hlt S t hb
  have hb₂f (r : ℝ) (hr : r ≤ T) (z : Fin n → Plane) : b₂ r z = freeTransfer l (S-r) (S-t) (b r) z :=
    Trial.transferKernel_integral (sub_pos.mpr (hr.trans_lt hTS)) _ (hb.comp measurable_prodMk_left) z
  have hg₂ : Measurable g₂ := by
    have h := hgT.stronglyMeasurable.integral_kernel (κ := Trial.transferKernel l n)
    have hZ : Measurable (fun z : Fin n → Plane => ((S-T, S-t), z)) := measurable_prodMk_left
    have H := h.measurable.comp hZ
    simpa only [g₂, Function.comp_def, Trial.transferKernel_integral (sub_pos.mpr hTS) gT hgT] using H
  have hB₂ (r : ℝ) (hr : r ∈ Ioc t T) (z : Fin n → Plane) : |b₂ r z| ≤ B := by
    rw [hb₂f r hr.2]
    exact freeTransfer_bound hl hlt (sub_pos.mpr (hr.2.trans_lt hTS)) (hb.comp measurable_prodMk_left)
      (hB r hr) z
  have hmild (z) : g z = g₂ z + ∫ r in t..T, b₂ r z := by
    rw [hMild]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le htT.le] at hr
    exact (hb₂f r hr.2 z).symm
  simp_rw [mildPathTest, hmild]
  rw [integral_mild_eq (μ := Λ) (g := fun X => gT (evalPositions T X))
      (k := fun X => k (evalPositions t X)) (b := b₁) htT.le (hgT.comp (measurable_evalPositions T))
      (hk.comp (measurable_evalPositions t)) hb₁ (fun r hr X => hB r hr _) (fun X => hGT _)
        (fun X => hC _),
    integral_mild_eq (μ := ν) htT.le hg₂ hk (b := b₂) hb₂ hB₂
      (freeTransfer_bound hl hlt (sub_pos.mpr hTS) hgT hGT) hC,
    suffix_readout hd hv hl hlt hξ ht htT hTS hH hc hmap hk hgT hkp hgTp hk0 hC hGT,
    mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  rw [intervalIntegral.integral_of_le htT.le, intervalIntegral.integral_of_le htT.le]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  simp_rw [hb₂f r hr.2]
  exact suffix_readout hd hv hl hlt hξ ht hr.1 (hr.2.trans_lt hTS) hH hc hmap hk
    (hb.comp measurable_prodMk_left) hkp (hbp r hr) hk0 hC (hB r hr)

omit [MeasurableSpace Ω] in
theorem initial_mild_readout (hl : 0 < l) (hlt : l < ⊤) {T S : ℝ} (hT : 0 < T) (hTS : T < S)
    {h : Height} (hh : IsPeriodic l h)
    {gT g : (Fin n → Plane) → ℝ} {b : ℝ → (Fin n → Plane) → ℝ}
    (hgT : Measurable gT) (hb : Measurable (Function.uncurry b))
    (hgTp : IsPeriodicTest l gT) (hbp : ∀ r ∈ Ioc 0 T, IsPeriodicTest l (b r))
    {B : ℝ} (hGT : ∀ z, |gT z| ≤ B) (hB : ∀ r ∈ Ioc 0 T, ∀ z, |b r z| ≤ B)
    (hMild : ∀ z, g z = freeTransfer l (S-T) S gT z +
      ∫ r in (0 : ℝ)..T, freeTransfer l (S-r) S (b r) z) :
    ∫ X, mildPathTest T gT b 0 X ∂Measure.pi (fun _ : Fin n => endpointBridge S h 0) =
      ∫ z, g z ∂Measure.pi (fun _ : Fin n => maximiser S h 0) := by
  let := periodicMaximiser_probability (hT.trans hTS) hl hlt hh 0
  let := endpointBridge_probability (hT.trans hTS) hl hlt hh 0
  let := Trial.transferKernel_markov hl hlt n
  let Λ := Measure.pi fun _ : Fin n => endpointBridge S h 0
  let ν := Measure.pi fun _ : Fin n => maximiser S h 0
  let b₁ (r : ℝ) (X : Fin n → Path) := b r (evalPositions r X)
  let b₂ (r : ℝ) (z : Fin n → Plane) :=
    ∫ x, b r x ∂Trial.transferKernel l n ((S-r,S),z)
  let g₂ (z : Fin n → Plane) := freeTransfer l (S-T) S gT z
  have hb₁ : Measurable (Function.uncurry b₁) :=
    hb.comp (measurable_fst.prodMk measurable_evalPositions_joint)
  have hb₂ : Measurable (Function.uncurry b₂) := by
    change Measurable (fun p : ℝ × (Fin n → Plane) =>
      ∫ x, b p.1 x ∂Trial.transferKernel l n ((S-p.1,S),p.2))
    simpa only [sub_zero] using measurable_transferredSource hl hlt S 0 hb
  have hb₂f (r : ℝ) (hr : r ≤ T) (z : Fin n → Plane) : b₂ r z = freeTransfer l (S-r) S (b r) z :=
    Trial.transferKernel_integral (sub_pos.mpr (hr.trans_lt hTS)) _ (hb.comp measurable_prodMk_left) z
  have hg₂ : Measurable g₂ := by
    have h := hgT.stronglyMeasurable.integral_kernel (κ := Trial.transferKernel l n)
    have hZ : Measurable (fun z : Fin n → Plane => ((S-T, S), z)) := measurable_prodMk_left
    have H := h.measurable.comp hZ
    simpa only [g₂, Function.comp_def, Trial.transferKernel_integral (sub_pos.mpr hTS) gT hgT] using H
  have hB₂ (r : ℝ) (hr : r ∈ Ioc 0 T) (z : Fin n → Plane) : |b₂ r z| ≤ B := by
    rw [hb₂f r hr.2]
    exact freeTransfer_bound hl hlt (sub_pos.mpr (hr.2.trans_lt hTS)) (hb.comp measurable_prodMk_left)
      (hB r hr) z
  have hmild (z) : g z = g₂ z + ∫ r in (0 : ℝ)..T, b₂ r z := by
    rw [hMild]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hT.le] at hr
    exact (hb₂f r hr.2 z).symm
  simp_rw [mildPathTest, hmild]
  have h₁ := integral_mild_eq (μ := Λ) (g := fun X => gT (evalPositions T X))
    (k := fun _ => 1) (b := b₁) hT.le (hgT.comp (measurable_evalPositions T)) measurable_const
    hb₁ (fun r hr X => hB r hr _) (fun X => hGT _) (C := 1) (fun _ => by norm_num)
  have h₂ := integral_mild_eq (μ := ν) (g := g₂) (k := fun _ => 1) (b := b₂)
    hT.le hg₂ measurable_const hb₂ hB₂ (freeTransfer_bound hl hlt (sub_pos.mpr hTS) hgT hGT)
    (C := 1) (fun _ => by norm_num)
  simp only [one_mul, b₁] at h₁ h₂
  rw [h₁, h₂, initial_readout hl hlt hT hTS hh hgT hgTp hGT]
  congr 1
  rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  simp_rw [hb₂f r hr.2]
  exact initial_readout hl hlt hr.1 (hr.2.trans_lt hTS) hh
    (hb.comp measurable_prodMk_left) (hbp r hr) (hB r hr)

end KPZ.Foundations.Value
