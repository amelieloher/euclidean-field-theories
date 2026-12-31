module

public import KPZ.Proofs.Sec09a.LocalTest.Removal
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Real ratio moments and the exterior logarithm

The ratio is positive and finite on the full-measure set where both masses
are positive and finite. Conditional centring removes the retained log mass
from the covariance in Step 5 of the proof of Lemma 9.10.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.LocalTest

public theorem ratio_pos_finite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : Ω → ℝ≥0∞}
    (hM : ∀ᵐ ω ∂P, M ω ≠ 0 ∧ M ω ≠ ⊤) (hN : ∀ᵐ ω ∂P, N ω ≠ 0 ∧ N ω ≠ ⊤) :
    ∀ᵐ ω ∂P, M ω / N ω ≠ 0 ∧ M ω / N ω ≠ ⊤ := by
  filter_upwards [hM, hN] with ω hMω hNω
  rw [div_eq_mul_inv]
  exact ⟨mul_ne_zero hMω.1 (ENNReal.inv_ne_zero.2 hNω.2),
    ENNReal.mul_ne_top hMω.2 (ENNReal.inv_ne_top.2 hNω.1)⟩

public theorem ratio_second_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ≥0∞} (hZ : AEMeasurable Z P) {B : ℝ} (hB : 0 ≤ B)
    (hMoment : (∫⁻ ω, (Z ω ^ (2 : ℝ) + Z ω ^ (-(1 : ℝ))) ∂P) ≤ ENNReal.ofReal B) :
    MemLp (fun ω => (Z ω).toReal) 2 P ∧ (∫ ω, (Z ω).toReal ^ 2 ∂P) ≤ B := by
  have hp : (∫⁻ ω, Z ω ^ (2 : ℕ) ∂P) ≤ ENNReal.ofReal B := by
    refine le_trans (lintegral_mono fun ω => ?_) hMoment
    rw [ENNReal.rpow_ofNat]
    exact le_self_add
  have hZm := hZ.pow_const (2 : ℕ)
  have hFin := hp.trans_lt ENNReal.ofReal_lt_top
  have hI : Integrable (fun ω => (Z ω).toReal ^ 2) P := by
    simp_rw [← ENNReal.toReal_pow]
    exact integrable_toReal_of_lintegral_ne_top hZm hFin.ne
  refine ⟨(memLp_two_iff_integrable_sq
    (ENNReal.measurable_toReal.comp_aemeasurable hZ).aestronglyMeasurable).2 hI, ?_⟩
  simp_rw [← ENNReal.toReal_pow]
  rw [integral_toReal hZm (ae_lt_top' hZm hFin.ne)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hp).trans_eq (ENNReal.toReal_ofReal hB)

/-- Conditional centring removes the exterior logarithm from an integrated product. -/
public theorem log_ratio_pairing {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : MeasurableSpace Ω} (hH : H ≤ mΩ)
    {M N N₀ : Ω → ℝ≥0∞} (hM : ∀ᵐ ω ∂P, M ω ≠ 0 ∧ M ω ≠ ⊤)
    (hN : ∀ᵐ ω ∂P, N ω ≠ 0 ∧ N ω ≠ ⊤)
    (hN₀ : Measurable[H] N₀) (hNN₀ : N =ᵐ[P] N₀)
    {X : Ω → ℝ} (hX : Integrable X P) {A : ℝ} (hXA : ∀ᵐ ω ∂P, ‖X ω‖ ≤ A)
    (hcent : condExp H P X =ᵐ[P] 0)
    (hlogZ : Integrable (fun ω => Real.log (M ω / N ω).toReal) P)
    (hlogN : Integrable (fun ω => Real.log (N ω).toReal) P) :
    (∫ ω, X ω * Real.log (M ω).toReal ∂P) = ∫ ω, X ω * Real.log (M ω / N ω).toReal ∂P := by
  let V (ω : Ω) := Real.log (N₀ ω).toReal
  let L (ω : Ω) := Real.log (M ω / N ω).toReal
  have hVm : StronglyMeasurable[H] V :=
    (Real.measurable_log.comp (ENNReal.measurable_toReal.comp hN₀)).stronglyMeasurable
  have hNlog : (fun ω => Real.log (N ω).toReal) =ᵐ[P] V :=
    hNN₀.fun_comp (fun z => Real.log z.toReal)
  have hVI : Integrable V P := hlogN.congr hNlog
  have hVX : Integrable (fun ω => X ω * V ω) P := hVI.bdd_mul hX.aestronglyMeasurable hXA
  have hLX : Integrable (fun ω => X ω * L ω) P := hlogZ.bdd_mul hX.aestronglyMeasurable hXA
  have hzero : (∫ ω, X ω * V ω ∂P) = 0 := by
    have he := condExp_mul_of_stronglyMeasurable_right hVm hVX hX
    rw [← integral_condExp hH]
    have hh : condExp H P (X * V) =ᵐ[P] (0 : Ω → ℝ) :=
      he.trans (hcent.mono fun ω hw => by
        change condExp H P X ω * V ω = 0
        rw [hw, Pi.zero_apply, zero_mul])
    change (∫ ω, condExp H P (X * V) ω ∂P) = 0
    rw [integral_congr_ae hh]
    exact integral_zero Ω ℝ
  have hreal : (fun ω => X ω * Real.log (M ω).toReal) =ᵐ[P]
      fun ω => X ω * L ω + X ω * V ω := by
    filter_upwards [hM, hN, hNlog] with ω hMω hNω hlog
    have hm := ENNReal.toReal_pos hMω.1 hMω.2
    have hn := ENNReal.toReal_pos hNω.1 hNω.2
    dsimp only [L]
    rw [← hlog, ENNReal.toReal_div, Real.log_div hm.ne' hn.ne']
    ring
  rw [integral_congr_ae hreal, integral_add hLX hVX, hzero, add_zero]

end KPZ.LocalTest
