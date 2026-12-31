module

public import KPZ.Proofs.Sec08.BoundedInput.ProductMass
import KPZ.Proofs.Sec08.Rough.Moments
import KPZ.Proofs.Sec08.StationaryRemoval.Laws
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Bridge

/-! The bounded-time height change from the first and inverse first mass moments
(Step 6 of the proof of Lemma 8.11). -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.BoundedInputProof

open Foundations

private theorem log_mass_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → ℝ≥0∞} (hM : Measurable M) (hfin : ∀ᵐ ω ∂P, M ω ≠ 0 ∧ M ω ≠ ⊤)
    {B p : ℝ} (hB : 0 ≤ B) (hp : 1 ≤ p)
    (hmean : ∫⁻ ω, M ω ∂P = 1) (hinv : ∫⁻ ω, (M ω)⁻¹ ∂P ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω => Real.log (M ω).toReal) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (p * (1 + B) ^ (1 / p : ℝ)) := by
  have he : ∫⁻ ω, ENNReal.ofReal (Real.exp (1 * |Real.log (M ω).toReal| / 1)) ∂P ≤
      ENNReal.ofReal (1 + B) := by
    calc
      _ ≤ ∫⁻ ω, M ω + (M ω)⁻¹ ∂P := by
        apply lintegral_mono_ae
        filter_upwards [hfin] with ω hω
        have hpos := ENNReal.toReal_pos hω.1 hω.2
        simp only [one_mul, div_one]
        by_cases h : 0 ≤ Real.log (M ω).toReal
        · rw [abs_of_nonneg h, Real.exp_log hpos, ENNReal.ofReal_toReal hω.2]
          exact le_self_add
        · rw [abs_of_neg (lt_of_not_ge h), Real.exp_neg, Real.exp_log hpos,
            ← ENNReal.toReal_inv, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hω.1)]
          exact le_add_self
      _ ≤ _ := by
        have hInv : Measurable (fun ω => (M ω)⁻¹) := hM.inv
        rw [lintegral_add_right _ hInv, hmean, ENNReal.ofReal_add zero_le_one hB, ENNReal.ofReal_one]
        exact add_le_add_right hinv _
  simpa only [one_mul, div_one] using Rough.eLpNorm_le_of_exp_moment hM.ennreal_toReal.log one_pos one_pos
    (by linarith : 0 < 1 + B) he hp

/-- Under the product law, the difference between the noisy and free smoothed
outputs is the logarithm of the full mass. -/
public theorem product_noisy_height_bound {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {μ : Measure Height} [IsProbabilityMeasure μ] (hper : ∀ᵐ h : Height ∂μ, IsPeriodic l h)
    {t b p B : ℝ} (ht : 0 ≤ t) (hb : 0 < b) (hp : 1 ≤ p) (hB : 0 ≤ B) (y : Plane)
    (κ : Kernel Height (Plane × Plane)) [IsMarkovKernel κ]
    (hκ : ∀ h : Height, IsPeriodic l h → κ h = (maximiser (t + b) h y).prod (Measure.dirac y)) :
    let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
    let ν := κ.comap Prod.fst measurable_fst
    (∫⁻ q, (pathMass η d v ζ (Icc 0 t) 0 (t + b) ν 1 q)⁻¹ ∂(μ.prod P)) ≤ ENNReal.ofReal B →
    eLpNorm (fun q : Height × Ω => smoothedHeight b (flow η d v ζ 0 t q.1 q) y -
      smoothedHeight (t + b) q.1 y) (ENNReal.ofReal p) (μ.prod P) ≤
      ENNReal.ofReal (p * (1 + B) ^ (1 / p : ℝ)) := by
  intro ζ ν hinv
  let Q := μ.prod P
  let J := Icc (0 : ℝ) t
  let S := t + b
  let M := pathMass η d v ζ J 0 S ν 1
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  have hζ := StationaryProof.product_noise hξ μ
  have hm : Measurable M :=
    Measurability.measurable_pathMass η hd hv hl hζ.measurable_uncurry measurableSet_Icc 0 S ν measurable_const
  have hfin : ∀ᵐ q ∂Q, M q ≠ 0 ∧ M q ≠ ⊤ :=
    StationaryRemovalProof.mass_positive_finite_product hξ (η := η)
      hd hv hdl μ κ measurableSet_Icc 0 S (G := 1) measurable_const (fun _ => zero_lt_one) (fun _ => le_rfl)
  have hmean : ∫⁻ q, M q ∂Q = 1 := by
    refine (product_mass_mean (η := η) hξ hd hv hdl μ κ measurableSet_Icc S
      (G := 1) measurable_const).trans ?_
    have he (z : Plane × Plane) : bridge 0 S z.1 z.2 univ = 1 := by
      rw [← Measurability.bridgeKernel_apply, measure_univ]
    simp only [Pi.one_apply, lintegral_const, he, mul_one, measure_univ]
  have hper' : ∀ᵐ q ∂Q, IsPeriodic l q.1 :=
    (measurePreserving_fst (μ := μ) (ν := P)).quasiMeasurePreserving.ae hper
  have hνeq : ∀ᵐ q ∂Q, ν q = (maximiser (t + b) q.1 y).prod (Measure.dirac y) :=
    hper'.mono fun q hq => hκ q.1 hq
  have ha : (fun q : Height × Ω => smoothedHeight b (flow η d v ζ 0 t q.1 q) y -
      smoothedHeight (t + b) q.1 y) =ᵐ[Q] fun q => Real.log (M q).toReal := by
    by_cases h : t = 0
    · have hJ0 : volume (J ∩ Icc 0 S) = 0 := by
        refine measure_mono_null inter_subset_left ?_
        simp only [J, h, Icc_self, measure_singleton]
      filter_upwards [null_path_mass (η := η) (d := d) (v := v) hζ.toIsWhiteNoise hJ0 ν] with q hq
      have hflow : flow η d v ζ 0 0 q.1 q = q.1 := by
        unfold flow
        have he : evolve η d v ζ 0 0 q.1 q = q.1 := by
          funext x
          simp only [evolve, lt_irrefl, ite_false]
        rw [he]
        exact ContinuousMap.coe_injective (toHeight_of_continuous q.1.continuous)
      change smoothedHeight b (flow η d v ζ 0 t q.1 q) y - smoothedHeight (t + b) q.1 y =
        Real.log (pathMass η d v ζ J 0 S ν 1 q).toReal
      rw [hq, h, hflow, zero_add, sub_self, ENNReal.toReal_one, Real.log_one]
    · have ht0 := lt_of_le_of_ne ht (Ne.symm h)
      filter_upwards [mass_full (η := η) hζ hd hv hdl hlt ht0 hb y hper' hνeq] with q hq
      have hMq : M q = mass η d v ζ J 0 S ν q := (congrFun (mass_eq_pathMass ζ J 0 S ν) q).symm
      rw [hMq, hq, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  exact (eLpNorm_congr_ae ha).le.trans (log_mass_moment hm hfin hB hp hmean hinv)

end KPZ.BoundedInputProof
