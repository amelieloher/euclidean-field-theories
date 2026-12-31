module

public import KPZ.Proofs.Sec06.FirstOrder.Density
public import KPZ.Statements.Foundations.Value
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.Value.Centres
import KPZ.Proofs.Foundations.Flow.Value.Path
import KPZ.Proofs.Foundations.Flow.Value.MomentEstimates
import KPZ.Proofs.Common.Moments

/-!
# Uniform first moment of the value increment

At fixed cutoff the energy bound from the proof of Lemma 6.9 is linear
in the strength. The (q=1) value moment estimate, applied to a Dirac
initial law, bounds the increment uniformly over periodic initial heights.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.FirstOrder

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ}

public theorem flow_pairing_bound (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hh : IsPeriodic l h)
    {r S : ℝ} (hr : 0 ≤ r) (hrS : r < S) (x y : Plane) :
    let m := fun z => fun ω => maximiser (S - r) (flow η d v ξ 0 r h ω) z
    ∀ᵐ ω ∂P, 0 ≤ pairing η d v l (m x ω) (m y ω) ∧
      pairing η d v l (m x ω) (m y ω) ≤ v * rescale d η.autocorr 0 := by
  dsimp only
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  filter_upwards [(Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 r hr).2.2.1]
    with ω hω
  let (z : Plane) : IsProbabilityMeasure (maximiser (S - r) (flow η d v ξ 0 r h ω) z) :=
    Foundations.Value.periodicMaximiser_probability (sub_pos.mpr hrS) hl hlt (hω h hh).1 z
  exact pairing_bound η hd hv hdl _ _

public theorem value_increment_bound (hV : Foundations.ValueMoment.Stmt)
    (η : Mollifier) {d : ℝ} {l : ℝ≥0∞} (hd : 0 < d) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {v : ℝ}, 0 ≤ v → v ≤ 1 →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ξ : NoiseSpace l → Ω → ℝ}, IsRegularWhiteNoise l ξ P →
      ∀ {h : Height}, IsPeriodic l h → ∀ {S T : ℝ}, 0 ≤ T → T ≤ 1 → T < S →
      ∀ r ∈ Icc 0 T, ∀ x : Plane,
        let Y := fun ω => valueAlong η d v ξ S r h x ω
        MemLp Y 2 P ∧ (∫ ω, |Y ω| ∂P) ≤ B * Real.sqrt v := by
  obtain ⟨C, hC⟩ := hV 1 le_rfl
  let W := max 0 (rescale d η.autocorr 0)
  let A := max 0 C * (W + W ^ 2)
  have hW : 0 ≤ W := le_max_left _ _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨Real.sqrt A, Real.sqrt_nonneg _, ?_⟩
  intro v hv hv1 Ω _ P _ ξ hξ h hh S T hT hT1 hTS r hr x
  dsimp only
  let Y := fun ω => valueAlong η d v ξ S r h x ω
  let K := W * v
  have hK : 0 ≤ K := mul_nonneg hW hv
  have hm := hC η d v l hd hv hdl hlt Ω P ξ hξ (Measure.dirac h) inferInstance
    (by simpa only [ae_dirac_eq, eventually_pure] using hh) x S T K hT hTS hK
  have hbound : (∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂P) ≤ ENNReal.ofReal (C * ((K * T) + (K * T) ^ 2)) := by
    have H := hm (fun u hu => ?_) r hr
    · simpa only [lintegral_dirac, pow_one, Nat.reduceMul] using H
    · rw [lintegral_dirac]
      · calc
          _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal (K ^ (2 * 1)) ∂P := by
            refine lintegral_mono_ae ?_
            filter_upwards [flow_pairing_bound hd hv hdl hlt hξ hh hu.1 (hu.2.trans_lt hTS) x x]
              with ω hω
            apply ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hω.1 ?_ _)
            exact hω.2.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hv)
          _ = _ := by simp
  have hsmall : C * ((K * T) + (K * T) ^ 2) ≤ A * v := by
    have hKT : 0 ≤ K * T := mul_nonneg hK hT
    have hKT' : K * T ≤ W * v := mul_le_of_le_one_right hK hT1
    have hv2 : v ^ 2 ≤ v := by nlinarith only [mul_nonneg hv (sub_nonneg.mpr hv1)]
    calc
      _ ≤ max 0 C * (W * v + (W * v) ^ 2) :=
        mul_le_mul (le_max_right _ _) (add_le_add hKT' (pow_le_pow_left₀ hKT hKT' _))
          (by positivity) (le_max_left _ _)
      _ ≤ A * v := by
        dsimp only [A]
        rw [mul_assoc, add_mul, mul_pow]
        gcongr
  have hy : Measurable Y := by
    simpa only [Y, Function.comp_def, id_eq, max_eq_right hr.1] using
      (Foundations.measurable_valueAt (η := η) hd hv hdl hξ.toIsWhiteNoise S x).comp
        (measurable_const (a := (r, h)) |>.prodMk measurable_id)
  have he : eLpNorm Y 2 P ^ (2 : ℕ) ≤ ENNReal.ofReal (A * v) := by
    change eLpNorm Y ((2 : ℕ) : ℝ≥0∞) P ^ (2 : ℕ) ≤ _
    rw [← KPZ.lintegral_norm_pow_eq_eLpNorm hy.aestronglyMeasurable
      (by decide : (2 : ℕ) ≠ 0)]
    simpa only [Real.norm_eq_abs, sq_abs] using hbound.trans (ENNReal.ofReal_le_ofReal hsmall)
  have he' : eLpNorm Y 2 P ≤ ENNReal.ofReal (Real.sqrt A * Real.sqrt v) := by
    have hs : ENNReal.ofReal (Real.sqrt A * Real.sqrt v) ^ (2 : ℕ) = ENNReal.ofReal (A * v) := by
      rw [← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hv]
    rw [← hs] at he
    simp only [← ENNReal.rpow_natCast, Nat.cast_ofNat] at he
    exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp he
  have hLp : MemLp Y 2 P := memLp_iff.mpr (he'.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hLp, ?_⟩
  have h1 := (eLpNorm_le_eLpNorm_of_exponent_le (f := Y) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans he'
  rw [eLpNorm_one_eq_lintegral_enorm hy.aestronglyMeasurable] at h1
  have hY (ω : Ω) : ‖Y ω‖ₑ = ENNReal.ofReal |Y ω| := by rw [← ofReal_norm, Real.norm_eq_abs]
  simp_rw [hY, ← ofReal_integral_eq_lintegral_ofReal (hLp.integrable (by norm_num)).abs (ae_of_all _ fun _ => abs_nonneg _)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1

end KPZ.FirstOrder
