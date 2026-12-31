module

public import KPZ.Statements.Foundations.Stationary
public import KPZ.Statements.Foundations.FlowLaw
public import KPZ.Statements.Foundations.Kernel
import KPZ.Proofs.Foundations.Flow.Stationary.Transport
import KPZ.Proofs.Foundations.Flow.Stationary.SmoothMeasurable
import KPZ.Proofs.Foundations.Flow.Tools
import KPZ.Proofs.Foundations.Locality.Series
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Moments under the stationary height law

For the estimates in Proposition 5.1 (Step 3 of its proof), run the stationary input
for one unit of time and apply `FlowSmoothing` to an independent start.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations

open StationaryProof

private theorem osc_center {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {h : Height} (hp : IsPeriodic l h) : osc (center l h) = osc h := by
  obtain ⟨C, hC⟩ := (heightBasics l hl hlt).2.2.2.2.1 h hp |>.1
  have ha : BddAbove (range h) := ⟨C, by rintro _ ⟨x, rfl⟩; exact (abs_le.1 (hC x)).2⟩
  have hb : BddBelow (range h) := ⟨-C, by rintro _ ⟨x, rfl⟩; exact (abs_le.1 (hC x)).1⟩
  let c := -cellMean l h
  have he : (center l h : Plane → ℝ) = fun x => h x + c := by
    funext x
    exact sub_eq_add_neg _ _
  unfold osc
  rw [he]
  change (⨆ x, h x + c) - (⨅ x, h x + c) = (⨆ x, h x) - (⨅ x, h x)
  have hsup := (OrderIso.addRight c).map_ciSup ha
  have hinf := (OrderIso.addRight c).map_ciInf hb
  simp only [OrderIso.addRight_apply] at hsup hinf
  rw [← hsup, ← hinf]
  ring

private theorem smooth_center {l : ℝ≥0∞} {h : Height}
    (hs : ContDiff ℝ (⊤ : ℕ∞) h) : ContDiff ℝ (⊤ : ℕ∞) (center l h) :=
  hs.sub contDiff_const

private theorem deriv_center {l : ℝ≥0∞} {h : Height} (hs : ContDiff ℝ (⊤ : ℕ∞) h)
    {i : ℕ} (hi : 1 ≤ i) (x : Plane) :
    iteratedFDeriv ℝ i (center l h) x = iteratedFDeriv ℝ i h x := by
  change iteratedFDeriv ℝ i (⇑h - fun _ => cellMean l h) x = _
  rw [iteratedFDeriv_sub_apply ((hs.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ i h).contDiffAt)
    contDiffAt_const, iteratedFDeriv_const_of_ne (by omega : i ≠ 0), Pi.zero_apply, sub_zero]

private theorem exp_le_one_add {p : ℝ} (hp : 0 ≤ p) {n : ℕ} (hn : p ≤ n) (A : ℝ) :
    ENNReal.ofReal (Real.exp (p * A)) ≤ 1 + ENNReal.ofReal (Real.exp (n * A)) := by
  by_cases hA : 0 ≤ A
  · exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn hA))).trans
      le_add_self
  · have h : Real.exp (p * A) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hp (le_of_not_ge hA))
    have he : ENNReal.ofReal (Real.exp (p * A)) ≤ 1 := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h
    exact he.trans le_self_add

theorem stationaryMoments_of
    (h3 : FlowSmoothing.Stmt) : StationaryMoments.Stmt := by
  intro η d l hd hdl hlt j p V hp
  have hl := lt_of_lt_of_le (ENNReal.ofReal_pos.2 hd) hdl
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  let n := ⌈p⌉₊
  let I := Finset.Icc 1 j
  let M : ℕ := 1 + I.card
  obtain ⟨C, _, _, hC⟩ := h3 η d l hd hdl hlt j 1 V zero_lt_one
  refine ⟨M * (1 + max (C n) 0), ?_⟩
  intro v hv hvV μ hμ
  let : IsProbabilityMeasure μ := hμ.1
  obtain ⟨Ω, mΩ, P, ξ, hP, hξ⟩ := exists_regular l hl
  let := mΩ
  let := hP
  let ζ : NoiseSpace l → Height × Ω → ℝ := fun f q => ξ f q.2
  have hζ : IsRegularWhiteNoise l ζ (μ.prod P) := product_noise hξ μ
  have hfst : (μ.prod P).map Prod.fst = μ := measurePreserving_fst.map_eq
  let U : Height × Ω → Height := fun q => flow η d v ζ 0 1 q.1 q
  have hU : Measurable U := measurable_random_flow hd hv hdl hζ zero_le_one measurable_fst
  have hcU : Measurable (center l ∘ U) := (measurable_center hl hlt).comp hU
  have hmap : (μ.prod P).map (center l ∘ U) = μ :=
    hμ.2.2 _ _ ζ hζ Prod.fst measurable_fst hfst (product_indep hξ μ _) 1 zero_lt_one
  obtain ⟨A, _, hA, _, _, _, hExp, hPath⟩ :=
    hC v hv hvV _ _ ζ hζ 0 1 (by norm_num) (by norm_num)
  have hAm : Measurable A := hA.mono (Regional.noiseSigma_le hζ.toIsWhiteNoise) le_rfl
  have hstart := start_support hl hlt hμ measurable_fst hfst
  have hs : ∀ᵐ q ∂(μ.prod P), ContDiff ℝ (⊤ : ℕ∞) (U q) := by
    filter_upwards [hPath, hstart] with q hq hpq
    exact (hq q.1 hpq.1).2.2.1
  constructor
  · rw [← hmap]
    exact (ae_map_iff hcU.aemeasurable measurableSet_smooth).2
      (hs.mono fun _ h => smooth_center h)
  let B : Height × Ω → ℝ≥0∞ := fun q => ENNReal.ofReal (Real.exp ((n : ℝ) * A q))
  have hB : Measurable B := ((measurable_const.mul hAm).exp).ennreal_ofReal
  let Φ : Height → ℝ≥0∞ := fun h =>
    ENNReal.ofReal (Real.exp (p * osc h)) + ∑ i ∈ I, (⨆ x, ‖iteratedFDeriv ℝ i h x‖ₑ) ^ p
  have hdom : ∀ᵐ q ∂(μ.prod P), Φ (center l (U q)) ≤ (M : ℝ≥0∞) * (1 + B q) := by
    filter_upwards [hPath, hstart, flow_periodic_of_center_law hl hlt hμ hU hmap]
      with q hq hpq hper
    obtain ⟨ho, _, hsm, hder, _⟩ := hq q.1 hpq.1
    have hosc : ENNReal.ofReal (Real.exp (p * osc (center l (U q)))) ≤ 1 + B q := by
      rw [osc_center hl hlt hper]
      exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ho hp0))).trans (exp_le_one_add hp0 (Nat.le_ceil _) _)
    have hD (i : ℕ) (hi : i ∈ I) :
        (⨆ x, ‖iteratedFDeriv ℝ i (center l (U q)) x‖ₑ) ^ p ≤ 1 + B q := by
      obtain ⟨hi₀, hij⟩ := Finset.mem_Icc.1 hi
      have hb : (⨆ x, ‖iteratedFDeriv ℝ i (center l (U q)) x‖ₑ) ≤
          ENNReal.ofReal (Real.exp (A q)) := by
        apply iSup_le
        intro x
        rw [deriv_center hsm hi₀, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hder i hi₀ hij x)
      refine (ENNReal.rpow_le_rpow hb hp0).trans ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hp0, ← Real.exp_mul, mul_comm (A q) p]
      exact exp_le_one_add hp0 (Nat.le_ceil _) _
    calc
      Φ (center l (U q)) ≤ (1 + B q) + ∑ _i ∈ I, (1 + B q) :=
        add_le_add hosc (Finset.sum_le_sum hD)
      _ = (M : ℝ≥0∞) * (1 + B q) := by
        simp only [M, Nat.cast_add, Nat.cast_one, Finset.sum_const, nsmul_eq_mul, add_mul, one_mul]
  change ∫⁻ h, Φ h ∂μ ≤ _
  calc
    _ ≤ ∫⁻ q, Φ (center l (U q)) ∂(μ.prod P) := by
      conv_lhs => rw [← hmap]
      exact lintegral_map_le Φ hcU.aemeasurable
    _ ≤ ∫⁻ q, (M : ℝ≥0∞) * (1 + B q) ∂(μ.prod P) := lintegral_mono_ae hdom
    _ ≤ ENNReal.ofReal (M * (1 + max (C n) 0)) := by
      have hB' : Measurable (fun q => (1 : ℝ≥0∞) + B q) := measurable_const.add hB
      rw [lintegral_const_mul _ hB', lintegral_add_left (f := fun _ => 1) measurable_const B,
        lintegral_const, measure_univ, mul_one, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_add zero_le_one (le_max_right _ _), ENNReal.ofReal_one, ENNReal.ofReal_natCast]
      gcongr
      exact (hExp n).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

end KPZ.Foundations
