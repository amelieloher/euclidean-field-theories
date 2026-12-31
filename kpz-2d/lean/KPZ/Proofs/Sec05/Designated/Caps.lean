module

import KPZ.Proofs.Common.Coupling
public import KPZ.Proofs.Sec05.Designated.Tail
public import KPZ.Proofs.Sec05.Designated.Marks
import KPZ.Proofs.Sec05.Grid
import KPZ.Proofs.Sec05.Grid.Heat
import KPZ.Proofs.Sec05.Kernel.Coupling
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Capped contact probabilities

The cap (X_h) in Step 3 of the proof of Proposition 5.10 controls both the incoming
contact event and the mean of a single Gaussian mark.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Designated

public theorem pairDensity_nonneg (η : Mollifier) (l : ℝ≥0∞) (r : ℝ) (A : Measure Plane) :
    0 ≤ pairDensity η l r A :=
  integral_nonneg fun _ => integral_nonneg fun _ =>
    tsum_nonneg fun _ => resolvent_rescale_autocorr_nonneg η _

public theorem measurable_pairDensity {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Measure Plane}
    (hA : Measurable A) (hAp : ∀ ω, IsProbabilityMeasure (A ω)) (η : Mollifier)
    {l : ℝ≥0∞} (hl : 0 < l) {r : ℝ} (hr : 0 < r) :
    Measurable (fun ω => pairDensity η l r (A ω)) := by
  let κ : Kernel Ω Plane := ⟨A, hA⟩
  let κ' : Kernel (Ω × Plane) Plane := ⟨fun p => A p.1, hA.comp measurable_fst⟩
  let : IsMarkovKernel κ := ⟨hAp⟩
  let : IsMarkovKernel κ' := ⟨fun p => hAp p.1⟩
  let F (p : (Ω × Plane) × Plane) :=
    periodize l (rescale r η.autocorr) (p.1.2 - p.2)
  have hF : Measurable F :=
    (resolvent_continuous_periodize_autocorr η hr hl).measurable.comp
      ((measurable_snd.comp measurable_fst).sub measurable_snd)
  have hg := hF.stronglyMeasurable.integral_kernel_prod_right' (κ := κ')
  exact (hg.integral_kernel_prod_right' (κ := κ)).measurable

/-- The probability cap is uniform in the law of the inputs. -/
@[expose] public noncomputable def cap (η : Mollifier) (C : ℝ) (l : ℝ≥0∞) (r : ℝ)
    (A : Measure Plane) : ℝ :=
  min 1 (C * r ^ 2 * pairDensity η l r A)

public theorem cap_nonneg (η : Mollifier) {C : ℝ} (hC : 0 ≤ C) (l : ℝ≥0∞) (r : ℝ)
    (A : Measure Plane) : 0 ≤ cap η C l r A :=
  le_min zero_le_one (mul_nonneg (mul_nonneg hC (sq_nonneg _)) (pairDensity_nonneg η l r A))

public theorem cap_le_one (η : Mollifier) (C : ℝ) (l : ℝ≥0∞) (r : ℝ)
    (A : Measure Plane) : cap η C l r A ≤ 1 := min_le_left _ _

/-- One constant in the two applications of Lemma 5.9. -/
public theorem exists_contact_cap (η : Mollifier) :
    ∃ C : ℝ, 0 < C ∧ ∀ {l : ℝ≥0∞}, 1 ≤ l → l < ⊤ → ∀ {r : ℝ}, 0 < r → r ≤ 1 →
      ∀ (A : Measure Plane) [IsProbabilityMeasure A],
        A.prod A {p | torusNorm l (p.1 - p.2) ≤ r} ≤ ENNReal.ofReal (cap η C l r A) ∧
        (∫⁻ p, mark l (r ^ 2) p ∂A.prod A) ≤ ENNReal.ofReal (cap η C l r A) := by
  obtain ⟨C, hC⟩ := pairsAtDistance η
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro l hl hlt r hr hr₁ A hA
  have hL : 0 < l.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne
  have hR := pairDensity_nonneg η l r A
  have hK : C * r ^ 2 * pairDensity η l r A ≤ max 1 C * r ^ 2 * pairDensity η l r A :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hR
  unfold cap
  rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
  obtain ⟨hclose, hgauss⟩ := hC l hl hlt r hr hr₁
  constructor
  · have H := hclose A A inferInstance inferInstance
    rw [← sq, Real.sqrt_sq hR] at H
    exact le_min (prob_le_one) (H.trans (ENNReal.ofReal_le_ofReal hK))
  · have hr₂ : 0 < r ^ 2 := by positivity
    refine le_min ?_ ?_
    · simpa only [lintegral_const, measure_univ, mul_one] using
        (lintegral_mono (μ := A.prod A) fun p => mark_le_one hL.ne' hr₂ p)
    have hS₀ : 1 ≤ 1 + r ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    have hS₁ : 1 + r ^ 2 ≤ 2 := by nlinarith only [pow_le_pow_left₀ hr.le hr₁ 2]
    let ν := liftedMeans l (1 + r ^ 2) A
    let : IsProbabilityMeasure ν :=
      grid_liftedMeans_probability hL (zero_lt_one.trans_le hS₀) A
    let g (y z : Plane) := centreWeight l (r ^ 2) y z
    have hg : Measurable (Function.uncurry g) := measurable_centreWeight l _
    have hi (y : Plane) : (∫⁻ z, g y z ∂ν) ≤ 1 := by
      simpa only [lintegral_const, measure_univ, mul_one] using
        (lintegral_mono (μ := ν) fun z => centreWeight_le_one l hr₂ y z)
    have hj : (∫⁻ y, ∫⁻ z, g y z ∂ν ∂ν) ≤ 1 := by
      simpa only [lintegral_const, measure_univ, mul_one] using (lintegral_mono (μ := ν) hi)
    have hgm (y : Plane) : Measurable (g y) := by
      change Measurable (Function.uncurry g ∘ Prod.mk y)
      exact hg.comp measurable_prodMk_left
    have hg' : Measurable (fun y => ∫⁻ z, g y z ∂ν) := by
      apply Measurable.lintegral_prod_right
      exact hg
    have h2 : (∫ y, ∫ z, (g y z).toReal ∂ν ∂ν) =
        (∫⁻ y, ∫⁻ z, g y z ∂ν ∂ν).toReal := by
      have he (y : Plane) : (∫ z, (g y z).toReal ∂ν) = (∫⁻ z, g y z ∂ν).toReal :=
        integral_toReal (hgm y).aemeasurable
          (ae_of_all _ fun z => (centreWeight_le_one l hr₂ y z).trans_lt ENNReal.one_lt_top)
      rw [integral_congr_ae (ae_of_all ν he)]
      exact integral_toReal hg'.aemeasurable
        (ae_of_all _ fun y => (hi y).trans_lt ENNReal.one_lt_top)
    have H := hgauss A hA (1 + r ^ 2) hS₀ hS₁
    rw [lintegral_mark hL hr₂ A, ← ENNReal.ofReal_toReal (ne_of_lt (hj.trans_lt ENNReal.one_lt_top)),
      ← h2]
    apply ENNReal.ofReal_le_ofReal
    have he (y z : Plane) : (g y z).toReal = Real.exp (-torusNorm l (y - z) ^ 2 / (16 * r ^ 2)) := by
      unfold g centreWeight
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
    simp_rw [he]
    exact H.trans hK

/-- The (k)-th moment of the cap is bounded by the coefficient of the
tail assumption times the scale to the power (p). -/
public theorem cap_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {A : Ω → Measure Plane} (hA : Measurable A) (hAp : ∀ ω, IsProbabilityMeasure (A ω))
    {η : Mollifier} {l : ℝ≥0∞} (hl : 0 < l) {d v r : ℝ}
    (hw : WeakCoupling η (2 * Real.pi) d v) (hdr : d ≤ r) (hr : r ≤ 1)
    {C : ℝ} (hC : 0 < C) {p k M : ℝ} (hp : 0 ≤ p) (hpk : p < k)
    (htail : ∀ K : ℝ, 0 < K →
      P {ω | K * gammaFactor η d v r < pairDensity η l r (A ω)} ≤ ENNReal.ofReal (M / K ^ p)) :
    (∫⁻ ω, ENNReal.ofReal (cap η C l r (A ω)) ^ k ∂P) ≤
      ENNReal.ofReal (1 / (1 - p / k)) * ENNReal.ofReal M *
        ENNReal.ofReal (C * (r ^ 2 * gammaFactor η d v r)) ^ p := by
  let R := r ^ 2 * gammaFactor η d v r
  have hr₀ := hw.d_pos.trans_le hdr
  have hΓ := zero_lt_one.trans_le (KPZ.one_le_gammaFactor hw hr)
  have hR : 0 < R := mul_pos (by positivity) hΓ
  have hm : Measurable (fun ω => cap η C l r (A ω)) :=
    measurable_const.min ((measurable_pairDensity hA hAp η hl hr₀).const_mul _)
  have hK (t : ℝ) (ht : 0 < t) :
      P {ω | t < cap η C l r (A ω)} ≤
        (ENNReal.ofReal M * ENNReal.ofReal (C * R) ^ p) * ENNReal.ofReal (t ^ (-p)) := by
    have hCR := mul_pos hC hR
    refine (measure_mono ?_).trans ((htail (t / (C * R)) (div_pos ht hCR)).trans_eq ?_)
    · intro ω hω
      change t < cap η C l r (A ω) at hω
      unfold cap at hω
      have hh := (lt_min_iff.mp hω).2
      have hc : 0 < C * r ^ 2 := by positivity
      have he : t / (C * R) * gammaFactor η d v r = t / (C * r ^ 2) := by
        dsimp only [R]
        field_simp [hΓ.ne']
      rw [mem_ofPred_eq, he, div_lt_iff₀ hc]
      linarith only [hh, mul_comm (C * r ^ 2) (pairDensity η l r (A ω))]
    · have he : M / (t / (C * R)) ^ p = M * (C * R) ^ p * t ^ (-p) := by
        rw [Real.div_rpow ht.le hCR.le, Real.rpow_neg ht.le]
        field_simp
      rw [he, ENNReal.ofReal_mul' (Real.rpow_nonneg ht.le _),
        ENNReal.ofReal_mul' (Real.rpow_nonneg hCR.le _), ← ENNReal.ofReal_rpow_of_pos hCR]
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (cap η C l r (A ω) ^ k) ∂P := by
      simp_rw [ENNReal.ofReal_rpow_of_nonneg (cap_nonneg η hC.le l r _) (hp.trans hpk.le)]
    _ ≤ _ := (capped_power_moment P hm (fun _ => cap_nonneg η hC.le l r _)
      (fun _ => cap_le_one η C l r _) hp hpk hK).trans_eq (by change _ = _ * _ * ENNReal.ofReal (C * R) ^ p; ac_rfl)

end KPZ.Designated
