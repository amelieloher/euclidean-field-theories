module

public import KPZ.Defs.SHF.Kernels
public import KPZ.Defs.Flow
import KPZ.Proofs.Common.Noise
import KPZ.Proofs.Foundations.Profile.Gaussian

/-!
# Corollary 4.2: the noise of the second future, and the locality of the flow

`paper-shf/sections/04-stationary.tex:58` and the proof `:194`: "The past `(H_t)_{t ≤ 0}` continued
by `H²`, with the noise before the time `0` continued by `W²`, has the law of `H` with its noise."

* `pastedNoise ξ ξ'`: the noise `ξ` on `(-∞, 0] × 𝕋` and `ξ'` after (`resampleNoise`);
* `pastedNoise_past`, `pastedNoise_future`: on a test supported in the past (in the future) the
  pasted noise is `ξ` (`ξ'`), up to the value of the other noise at the test `0`;
* `flow_pasted_past`: where `ξ'(0) = 0`, the flow of the pasted noise on `[s, t] ⊆ (-∞, 0]` is that
  of `ξ`; `flow_pasted_future`, `kernelFlow_pasted_future`: where `ξ(0) = 0`, the flow and the
  kernels on `[s, t] ⊆ [0, ∞)` are those of `ξ'`;
* `ae_noise_zero`: `ξ(0) = 0` almost surely.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.TwoFuturesProof

variable {l : ℝ≥0∞} {Ω : Type*}

/-- The noise of the second future: `ξ` up to the time `0` and `ξ'` after it. -/
@[expose] public noncomputable def pastedNoise (ξ ξ' : NoiseSpace l → Ω → ℝ) :
    NoiseSpace l → Ω → ℝ :=
  resampleNoise ξ ξ' (Iic 0 ×ˢ univ)

/-- The past region `(-∞, 0] × ℝ²` is measurable. -/
public theorem measurableSet_past : MeasurableSet (Iic (0 : ℝ) ×ˢ (univ : Set Plane)) :=
  measurableSet_Iic.prod MeasurableSet.univ

/-- On a test supported in the past, the pasted noise is `ξ` (plus `ξ'(0)`). -/
public theorem pastedNoise_past (ξ ξ' : NoiseSpace l → Ω → ℝ) {h : NoiseSpace l}
    (hh : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ Iic (0 : ℝ) ×ˢ (univ : Set Plane) → h p = 0) (ω : Ω) :
    pastedNoise ξ ξ' h ω = ξ h ω + ξ' 0 ω := by
  unfold pastedNoise resampleNoise
  rw [restrictTest_eq_of_supported measurableSet_past hh,
    restrictTest_eq_zero measurableSet_past.compl (by simpa only [compl_compl] using hh)]

/-- On a test supported in the future, the pasted noise is `ξ'` (plus `ξ(0)`). -/
public theorem pastedNoise_future (ξ ξ' : NoiseSpace l → Ω → ℝ) {h : NoiseSpace l}
    (hh : ∀ᵐ p ∂spaceTimeMeasure l, p ∈ Iic (0 : ℝ) ×ˢ (univ : Set Plane) → h p = 0) (ω : Ω) :
    pastedNoise ξ ξ' h ω = ξ 0 ω + ξ' h ω := by
  have hh' : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ (Iic (0 : ℝ) ×ˢ (univ : Set Plane))ᶜ → h p = 0 := by
    simpa only [mem_compl_iff, not_not] using hh
  unfold pastedNoise resampleNoise
  rw [restrictTest_eq_zero measurableSet_past hh',
    restrictTest_eq_of_supported measurableSet_past.compl hh']

/-- A path test on the times `I` vanishes off `I × ℝ²`. -/
public theorem pathProfile_ae_zero (η : Mollifier) (d v : ℝ) (I : Set ℝ) (X : Path) :
    ∀ᵐ p ∂spaceTimeMeasure l, p.1 ∉ I → (pathProfile η d v l I X : ℝ × Plane → ℝ) p = 0 := by
  unfold pathProfile
  split_ifs with h
  · filter_upwards [h.coeFn_toLp] with p hp hpI
    rw [hp]
    simp [pathProfileFun, hpI]
  · filter_upwards [Lp.coeFn_zero ℝ 2 (spaceTimeMeasure l)] with p hp _
    rw [hp]
    rfl

/-- The time `0` is a null set of space-time. -/
theorem ae_time_ne_zero : ∀ᵐ p ∂spaceTimeMeasure l, p.1 ≠ 0 := by
  have h1 : volume ({0} ×ˢ (univ : Set Plane) : Set (ℝ × Plane)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have h2 : spaceTimeMeasure l ({0} ×ˢ (univ : Set Plane)) = 0 :=
    le_antisymm ((Measure.restrict_le_self _).trans_eq h1) bot_le
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with p hp h0
  exact hp ⟨h0, mem_univ _⟩

/-- A path test on times in the past is supported in the past. -/
theorem pathProfile_past (η : Mollifier) (d v : ℝ) {I : Set ℝ} (hI : I ⊆ Iic 0) (X : Path) :
    ∀ᵐ p ∂spaceTimeMeasure l, p ∉ Iic (0 : ℝ) ×ˢ (univ : Set Plane) →
      (pathProfile η d v l I X : ℝ × Plane → ℝ) p = 0 := by
  filter_upwards [pathProfile_ae_zero (l := l) η d v I X] with p hp hp'
  exact hp fun h => hp' ⟨hI h, mem_univ _⟩

/-- A path test on times in the future vanishes on the past. -/
theorem pathProfile_future (η : Mollifier) (d v : ℝ) {I : Set ℝ} (hI : I ⊆ Ici 0) (X : Path) :
    ∀ᵐ p ∂spaceTimeMeasure l, p ∈ Iic (0 : ℝ) ×ˢ (univ : Set Plane) →
      (pathProfile η d v l I X : ℝ × Plane → ℝ) p = 0 := by
  filter_upwards [pathProfile_ae_zero (l := l) η d v I X, ae_time_ne_zero (l := l)]
    with p hp h0 hp'
  refine hp fun h => h0 (le_antisymm hp'.1 (hI h))

variable (η : Mollifier) (d v : ℝ)

/-- The kernel depends on the noise only through the path tests on its times. -/
theorem transitionKernel_congr {ξ₁ ξ₂ : NoiseSpace l → Ω → ℝ} {I : Set ℝ} {s t : ℝ} {ω : Ω}
    (h : ∀ X, ξ₁ (pathProfile η d v l (I ∩ Icc s t) X) ω =
      ξ₂ (pathProfile η d v l (I ∩ Icc s t) X) ω) (x y : Plane) :
    transitionKernel η d v ξ₁ I s t x y ω = transitionKernel η d v ξ₂ I s t x y ω := by
  simp only [transitionKernel, weight, h]

/-- **Locality in the past**: where `ξ'(0) = 0`, the flow of the pasted noise on `[s, t]`,
`t ≤ 0`, is that of `ξ`. -/
public theorem flow_pasted_past (ξ ξ' : NoiseSpace l → Ω → ℝ) {ω : Ω} (hω : ξ' 0 ω = 0)
    {s t : ℝ} (ht : t ≤ 0) (h : Height) :
    flow η d v (pastedNoise ξ ξ') s t h ω = flow η d v ξ s t h ω := by
  have hk : ∀ x y, transitionKernel η d v (pastedNoise ξ ξ') (Icc s t) s t x y ω =
      transitionKernel η d v ξ (Icc s t) s t x y ω := by
    refine transitionKernel_congr η d v fun X => ?_
    rw [pastedNoise_past ξ ξ' (pathProfile_past η d v (fun r hr => hr.1.2.trans ht) X), hω,
      add_zero]
  unfold flow evolve
  simp only [hk]

/-- **Locality in the future**: where `ξ(0) = 0`, the flow of the pasted noise on `[s, t]`,
`0 ≤ s`, is that of `ξ'`. -/
public theorem flow_pasted_future (ξ ξ' : NoiseSpace l → Ω → ℝ) {ω : Ω} (hω : ξ 0 ω = 0)
    {s t : ℝ} (hs : 0 ≤ s) (h : Height) :
    flow η d v (pastedNoise ξ ξ') s t h ω = flow η d v ξ' s t h ω := by
  have hk : ∀ x y, transitionKernel η d v (pastedNoise ξ ξ') (Icc s t) s t x y ω =
      transitionKernel η d v ξ' (Icc s t) s t x y ω := by
    refine transitionKernel_congr η d v fun X => ?_
    rw [pastedNoise_future ξ ξ' (pathProfile_future η d v (fun r hr => hs.trans hr.1.1) X), hω,
      zero_add]
  unfold flow evolve
  simp only [hk]

/-- **Locality of the kernels in the future**: where `ξ(0) = 0`, the kernels of the pasted noise
on `[s, t]`, `0 ≤ s`, are those of `ξ'`. -/
public theorem kernelFlow_pasted_future (ξ ξ' : NoiseSpace l → Ω → ℝ) {ω : Ω} (hω : ξ 0 ω = 0)
    {s t : ℝ} (hs : 0 ≤ s) :
    kernelFlow η d v (pastedNoise ξ ξ') s t ω = kernelFlow η d v ξ' s t ω := by
  have hk : ∀ x y, transitionKernel η d v (pastedNoise ξ ξ') (Icc s t) s t x y ω =
      transitionKernel η d v ξ' (Icc s t) s t x y ω := by
    refine transitionKernel_congr η d v fun X => ?_
    rw [pastedNoise_future ξ ξ' (pathProfile_future η d v (fun r hr => hs.trans hr.1.1) X), hω,
      zero_add]
  simp only [kernelFlow, hk]

/-- `ξ(0) = 0` almost surely (copied from `ModulusProof.ae_noise_zero`, private to its module). -/
public theorem ae_noise_zero [MeasurableSpace Ω] {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) : ∀ᵐ ω ∂P, ξ 0 ω = 0 := by
  filter_upwards [hξ.ae_eval_smul_add 1 0 0] with ω hω
  simp only [one_smul, add_zero, one_mul] at hω
  linarith

end KPZ.SHF.TwoFuturesProof
