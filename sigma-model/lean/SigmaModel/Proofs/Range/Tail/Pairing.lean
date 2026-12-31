module

public import SigmaModel.Proofs.Range.Tail.Calculus
public import SigmaModel.Proofs.Bg.Oper.HeatTime.HeatTime
public import SigmaModel.Proofs.Bg.Oper.Heat.HeatSemigroup
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# RelaxHeatPairingTail
P2:L6445–6450, L6589–6593. Integrate the split-time derivative using
the bounded cutoff multiplier of the shifted generator.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal InnerProductSpace Topology
namespace SigmaModel
open Bg.Spectrum

namespace RangeTail

variable {ι : Type} [MeasurableSpace ι] {n : ℕ} {μ : Measure (Config ι n)}
variable {P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ}

private theorem split_derivative (hP : IsFormCalculus (gradGraph μ) P)
    (hh : ∀ t, heat μ t = Bg.Spectrum.heat P t)
    {F G : FunL2 μ} {U V : ℝ → FormL2 μ}
    (hU : IsRelaxHeatOrbit F U) (hV : IsRelaxHeatOrbit G V) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ⟪G, Bg.Spectrum.heat P s F⟫_ℂ)
      (-⟪V (t / 2), U (t / 2)⟫_ℂ) t := by
  apply Bg.SpectrumCorrelationDerivative.proof _ _ _ P hP t G F _ _ ht
  · simpa only [← hh] using hV.2 (t / 2) (by positivity)
  · simpa only [← hh] using hU.2 (t / 2) (by positivity)

private theorem split_energy (hP : IsFormCalculus (gradGraph μ) P)
    (hh : ∀ t, heat μ t = Bg.Spectrum.heat P t)
    {F : FunL2 μ} {U : ℝ → FormL2 μ} (hU : IsRelaxHeatOrbit F U) :
    IntegrableOn (fun t => ‖U (t / 2)‖ ^ 2) (Ioi (0 : ℝ)) := by
  obtain ⟨hc, _, hp, hm⟩ := Bg.SpectrumHeatSemigroup.proof _ _ _ P hP
  let Q : ℝ → ℝ := fun t => -(⟪F, Bg.Spectrum.heat P t F⟫_ℂ).re
  have hcont : Continuous Q := by
    have h := hc F
    unfold Q
    fun_prop
  have hmono : Monotone Q := fun a b hab => neg_le_neg (hm F hab)
  have hlim := tendsto_atTop_ciSup hmono
    (show BddAbove (range Q) from ⟨0, by
      rintro _ ⟨t, rfl⟩
      exact neg_nonpos.mpr (Complex.nonneg_iff.mp ((hp t).1.inner_nonneg_right F)).1⟩)
  refine integrableOn_Ioi_deriv_of_nonneg hcont.continuousWithinAt
    (fun t ht => ?_) (fun t _ => sq_nonneg _) hlim
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (split_derivative hP hh hU hU ht)
  convert hd.neg using 1
  · rfl
  · change _ = -(-⟪U (t / 2), U (t / 2)⟫_ℂ).re
    rw [Complex.neg_re, neg_neg]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

theorem split_integrable (hP : IsFormCalculus (gradGraph μ) P)
    (hh : ∀ t, heat μ t = Bg.Spectrum.heat P t)
    {F G : FunL2 μ} {U V : ℝ → FormL2 μ}
    (hU : IsRelaxHeatOrbit F U) (hV : IsRelaxHeatOrbit G V)
    {v S : ℝ} (hv : 0 ≤ v) (hS : 0 ≤ S) :
    IntegrableOn (fun t => (Real.exp (-v * t) : ℂ) * ⟪V (t / 2), U (t / 2)⟫_ℂ)
      (Ioi S) := by
  have hU' : ContinuousOn (fun t : ℝ => U (t / 2)) (Ioi S) :=
    hU.1.comp (continuous_id.div_const 2).continuousOn
      (fun t ht => show 0 < t / 2 from by linarith [show S < t from ht])
  have hV' : ContinuousOn (fun t : ℝ => V (t / 2)) (Ioi S) :=
    hV.1.comp (continuous_id.div_const 2).continuousOn
      (fun t ht => show 0 < t / 2 from by linarith [show S < t from ht])
  have hc : ContinuousOn
      (fun t : ℝ => (Real.exp (-v * t) : ℂ) * ⟪V (t / 2), U (t / 2)⟫_ℂ)
      (Ioi S) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn.mul (hV'.inner hU')
  have h := ((split_energy hP hh hU).add (split_energy hP hh hV)).mono_set
    (Ioi_subset_Ioi hS)
  refine h.mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := S))] with t ht
  have ht' : 0 ≤ t := hS.trans ht.le
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ 1 * (‖V (t / 2)‖ * ‖U (t / 2)‖) :=
      mul_le_mul (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) ht'))
        (norm_inner_le_norm _ _) (norm_nonneg _) zero_le_one
    _ ≤ _ := by
      change _ ≤ ‖U (t / 2)‖ ^ 2 + ‖V (t / 2)‖ ^ 2
      nlinarith [sq_nonneg (‖V (t / 2)‖ - ‖U (t / 2)‖)]

private noncomputable def ratio (g v : ℝ) (r : ℝ≥0) : ℂ :=
  if g ≤ (r : ℝ) then (r : ℝ) / ((r : ℝ) + v) else 0

private theorem ratio_bound {g v : ℝ} (hv : 0 ≤ v) (r : ℝ≥0) :
    ‖ratio g v r‖ ≤ 1 := by
  unfold ratio
  split
  · rw [← Complex.ofReal_add, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    by_cases h : (r : ℝ) + v = 0
    · simp [h]
    · exact (div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h))).2
        (le_add_of_nonneg_right hv)
  · simp

private theorem ratio_symbol {g v : ℝ} (hv : 0 ≤ v) : IsSymbol (ratio g v) := by
  refine ⟨?_, 1, ratio_bound hv⟩
  unfold ratio
  exact (NNReal.continuous_coe.measurable.complex_ofReal.div
    (NNReal.continuous_coe.measurable.complex_ofReal.add measurable_const)).ite
    (measurableSet_le measurable_const NNReal.continuous_coe.measurable) measurable_const

omit [MeasurableSpace ι] in
private theorem ratio_generator (hP : IsCalculus P) {g v : ℝ} (hv : 0 ≤ v)
    (hgv : 0 < g + v) {F : FunL2 μ} (hF : RelaxSpectralSupport P g F)
    {t : ℝ} (ht : 0 < t) :
    P (ratio g v) (P (fun r => (r : ℂ) * Bg.Spectrum.heatSymbol t r) F +
      (v : ℂ) • Bg.Spectrum.heat P t F) =
      P (fun r => (r : ℂ) * Bg.Spectrum.heatSymbol t r) F := by
  let m : ℝ≥0 → ℂ := fun r => (r : ℂ) * Bg.Spectrum.heatSymbol t r
  let h := Bg.Spectrum.heatSymbol t
  have hm : IsSymbol m := generator_symbol ht
  have hh := heat_symbol t
  have hk := ratio_symbol (g := g) hv
  have hhv : IsSymbol (fun r => (v : ℂ) * h r) :=
    symbol_mul ⟨measurable_const, _, fun _ => le_rfl⟩ hh
  have hsum : IsSymbol (fun r => m r + (v : ℂ) * h r) := by
    obtain ⟨M, hM⟩ := hm.2
    obtain ⟨N, hN⟩ := hhv.2
    exact ⟨hm.1.add hhv.1, M + N, fun r =>
      (norm_add_le _ _).trans (add_le_add (hM r) (hN r))⟩
  have he : (fun r => ratio g v r * (m r + (v : ℂ) * h r)) =
      fun r : ℝ≥0 => if g ≤ (r : ℝ) then m r else 0 := by
    funext r
    by_cases hr : g ≤ (r : ℝ)
    · have hn : (r : ℂ) + (v : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_add]
        exact_mod_cast (show (r : ℝ) + v ≠ 0 by linarith)
      simp only [ratio, hr, ite_true, m]
      rw [← add_mul]
      field_simp
    · simp [ratio, hr]
  have ha := hP.add _ _ hm hhv
  rw [hP.smul _ _ hh] at ha
  have hb := hP.mul _ _ hk hsum
  rw [he, ha] at hb
  have hc := DFunLike.congr_fun hb F
  change P (fun r => if g ≤ (r : ℝ) then m r else 0) F = _ at hc
  rw [cutoff_apply hP hF hm] at hc
  exact hc.symm

private theorem pairing_primitive_deriv (hP : IsFormCalculus (gradGraph μ) P)
    (hh : ∀ t, heat μ t = Bg.Spectrum.heat P t)
    {g v : ℝ} (hv : 0 ≤ v) (hgv : 0 < g + v)
    {F G : FunL2 μ} {U V : ℝ → FormL2 μ}
    (hF : RelaxSpectralSupport P g F) (hU : IsRelaxHeatOrbit F U)
    (hV : IsRelaxHeatOrbit G V) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => (Real.exp (-v * s) : ℂ) *
      ⟪G, P (ratio g v) (Bg.Spectrum.heat P s F)⟫_ℂ)
      (-((Real.exp (-v * t) : ℂ) * ⟪V (t / 2), U (t / 2)⟫_ℂ)) t := by
  obtain ⟨d, _, _, _, _, hd⟩ := Bg.SpectrumSmoothing.proof _ _ _ P hP t F ht
  let A := P (fun r => (r : ℂ) * Bg.Spectrum.heatSymbol t r) F
  have hd' : HasDerivAt (fun s => Bg.Spectrum.heat P s F) (-A) t := hd
  have hpair := ((innerSL ℂ G).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd'
  have heq := hpair.unique (split_derivative hP hh hU hV ht)
  have hinner : ⟪G, A⟫_ℂ = ⟪V (t / 2), U (t / 2)⟫_ℂ := by
    simpa using heq
  let L := ((innerSL ℂ G).comp (P (ratio g v))).restrictScalars ℝ
  have hder := L.hasFDerivAt.comp_hasDerivAt t hd'
  have hexp : HasDerivAt (fun s : ℝ => (Real.exp (-v * s) : ℂ))
      ((Real.exp (-v * t) : ℂ) * (-(v : ℂ))) t := by
    convert (((hasDerivAt_id t).const_mul (-v)).exp.ofReal_comp) using 1 <;>
      simp only [id_eq, mul_comm]
    push_cast
    ring
  convert hexp.mul hder using 1
  · rfl
  change -((Real.exp (-v * t) : ℂ) * _) =
    ((Real.exp (-v * t) : ℂ) * (-(v : ℂ))) * ⟪G, P (ratio g v) _⟫_ℂ +
      (Real.exp (-v * t) : ℂ) * ⟪G, P (ratio g v) (-A)⟫_ℂ
  have hr := ratio_generator hP.calculus hv hgv hF ht
  change P (ratio g v) (A + (v : ℂ) • Bg.Spectrum.heat P t F) = A at hr
  have hr' := congrArg (fun x => ⟪G, x⟫_ℂ) hr
  rw [map_add, map_smul, inner_add_right, inner_smul_right] at hr'
  rw [← hinner, ← hr', map_neg, inner_neg_right]
  ring

private theorem pairing_tail (hP : IsFormCalculus (gradGraph μ) P)
    (hh : ∀ t, heat μ t = Bg.Spectrum.heat P t)
    {g v : ℝ} (hv : 0 ≤ v) (hgv : 0 < g + v)
    {F G : FunL2 μ} {U V : ℝ → FormL2 μ}
    (hF : RelaxSpectralSupport P g F) (hU : IsRelaxHeatOrbit F U)
    (hV : IsRelaxHeatOrbit G V) {S : ℝ} (hS : 0 ≤ S) :
    let H := fun t => (Real.exp (-v * t) : ℂ) * ⟪V (t / 2), U (t / 2)⟫_ℂ
    IntegrableOn H (Ioi S) ∧
      (∫ t in Ioi S, H t) =
        (Real.exp (-v * S) : ℂ) * ⟪G, P (ratio g v) (heat μ S F)⟫_ℂ ∧
      ‖∫ t in Ioi S, H t‖ ≤ ‖G‖ * ‖heat μ S F‖ := by
  intro H
  have hi := split_integrable hP hh hU hV hv hS
  let Q : ℝ → ℂ := fun s => (Real.exp (-v * s) : ℂ) *
    ⟪G, P (ratio g v) (Bg.Spectrum.heat P s F)⟫_ℂ
  have hc := (Bg.SpectrumHeatSemigroup.proof _ _ _ P hP).1 F
  have hQ : Continuous Q :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).mul
      (continuous_const.inner ((P (ratio g v)).continuous.comp hc))
  have hnorm : ‖P (ratio g v)‖ ≤ 1 :=
    hP.calculus.norm_le _ (ratio_symbol hv) _ zero_le_one (ratio_bound hv)
  have hcontract (f : FunL2 μ) : ‖P (ratio g v) f‖ ≤ ‖f‖ :=
    ((P (ratio g v)).le_opNorm f).trans (by
      simpa using mul_le_mul_of_nonneg_right hnorm (norm_nonneg f))
  have hlim : Tendsto Q atTop (𝓝 0) := by
    have hb : Tendsto (fun t : ℝ => ‖G‖ * (Real.exp (-(g + v) * t) * ‖F‖))
        atTop (𝓝 0) := by
      have h := Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hgv)).2 tendsto_id)
      simpa using (h.mul_const ‖F‖).const_mul ‖G‖
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have heq : Q t = ⟪G, P (ratio g v)
        ((Real.exp (-v * t) : ℂ) • Bg.Spectrum.heat P t F)⟫_ℂ := by
      simp [Q, inner_smul_right]
    rw [heq]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((hcontract _).trans (cutoff_weighted_heat_norm hP.calculus hF ht)) (norm_nonneg _))
  have hd (t : ℝ) (ht : t ∈ Ioi S) : HasDerivAt Q (-(H t)) t :=
    pairing_primitive_deriv hP hh hv hgv hF hU hV (hS.trans_lt ht)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto hQ.continuousWithinAt hd hi.neg hlim
  change (∫ t in Ioi S, -H t) = _ at he
  rw [integral_neg, zero_sub, neg_inj] at he
  refine ⟨hi, by simpa only [Q, hh] using he, ?_⟩
  rw [he]
  dsimp only [Q]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hh]
  calc
    _ ≤ 1 * (‖G‖ * ‖Bg.Spectrum.heat P S F‖) :=
      mul_le_mul (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) hS))
        ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hcontract _) (norm_nonneg _))) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

end RangeTail

theorem RelaxHeatPairingTail.proof : RelaxHeatPairingTail.Stmt := by
  intro ι _ _ _ n μ P hP hh g v _ hv hgv F G U V hF hU hV S hS
  exact RangeTail.pairing_tail hP hh hv hgv hF hU hV hS

end SigmaModel

