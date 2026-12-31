module

public import KPZ.Statements.SHF.Transfer
public import KPZ.Defs.Strong.Units
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Sec08.Rough.Null
import KPZ.Proofs.SHF.KernelLimit.Bounds
import KPZ.Proofs.SHF.Units
import Mathlib.Probability.Moments.Variance

/-!
# Proposition 2.4 of the SHF paper: common facts

Source: `paper-shf/sections/02-setting.tex:176-213` (Proposition 2.4 `p.transfer`).

* `RefSeqLimit η v N P Z`: the standing data of Proposition 2.4(i): strengths `v_k > 0`,
  `v_k → 0`, and the plane kernels of the noises `N` in units of `R_*` converge in law to the
  random flow `Z`. Such a `Z` is a reference limit point (`RefSeqLimit.isRefLimitPoint`).
* The gain `G^1_{0,T}(x,y)` (`smoothedGain … 1 0 T x y`) is the two-ended height
  `twoEndedHeight … 0 T x y` almost surely, at all `x, y` at once (`ae_smoothedGain_one_eq`).
* For `T ≤ 2` the two-ended height is `0` almost surely and the gain of every flow is `0`
  (`ae_twoEndedHeight_eq_zero`, `flowGain_of_not_lt`).
* Measurability of the gains of a random flow (`measurable_flowGain`).
* Lemma 2.3(d) gives the convergence of the means and of the variances of the gains
  (`tendsto_mean_variance`), and of `E[Ψ(G)]` for bounded continuous `Ψ` (`tendsto_integral_bdd`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.Transfer

/-- The cutoff in units of `R_*` of the SHF paper is that of paper 2. -/
public theorem refCutoff_eq_starCutoff (v : ℝ) : refCutoff v = Strong.starCutoff v := rfl

/-- The standing data of Proposition 2.4(i): `v_k > 0`, `v_k → 0`, `Z` a random flow, and the
plane kernels in units of `R_*` converge in law to `Z`. -/
@[expose] public def RefSeqLimit (η : Mollifier) (v : ℕ → ℝ) (N : NoiseSequence) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Flow Ω) : Prop :=
  (∀ k, 0 < v k) ∧ Tendsto v atTop (𝓝 0) ∧ IsRandomFlow Z ∧
    FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P Z

section Seq

variable {η : Mollifier} {v : ℕ → ℝ} {N : NoiseSequence} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : Flow Ω}

/-- The limit of a sequence as in `RefSeqLimit` is a reference limit point. -/
public theorem RefSeqLimit.isRefLimitPoint (h : RefSeqLimit η v N P Z) : IsRefLimitPoint η P Z :=
  ⟨h.2.2.1, v, h.1, h.2.1, N, h.2.2.2⟩

/-- Eventually `v_k ≤ 1`. -/
public theorem RefSeqLimit.eventually_le_one (h : RefSeqLimit η v N P Z) :
    ∀ᶠ k in atTop, v k ≤ 1 :=
  h.2.1.eventually (ge_mem_nhds one_pos)

/-- A reference limit point is the limit of a sequence as in `RefSeqLimit`. -/
public theorem exists_refSeqLimit (h : IsRefLimitPoint η P Z) :
    ∃ (v : ℕ → ℝ) (N : NoiseSequence), RefSeqLimit η v N P Z := by
  obtain ⟨hZ, v, hv, hv0, N, hN⟩ := h
  exact ⟨v, N, hv, hv0, hZ, hN⟩

end Seq

/-- The gain `G^1_{0,T}` of the mollified equation is the two-ended height, almost surely at all
ends at once (`Foundations.TwoEndedConvex`). -/
public theorem ae_smoothedGain_one_eq {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ} (hT : 2 ≤ T) :
    ∀ᵐ ω ∂P, ∀ x y : Plane,
      smoothedGain η d v ξ 1 0 T x y ω = twoEndedHeight η d v ξ 0 T x y ω := by
  have hc := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ 0 T (by linarith)).1
  filter_upwards [hc] with ω hω x y
  change Real.log (twoEndedMass η d v ξ 0 T x y ω).toReal = _
  rw [hω x y, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

/-- For `T ≤ 2` the two-ended height `𝔉_{0,T}` vanishes almost surely, at all ends at once (its
active set `[1, T-1]` is null). A copy of the argument of `Strong.twoEndedGrowthSize_eq_one`. -/
public theorem ae_twoEndedHeight_eq_zero {η : Mollifier} {d v : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ} (hT : T ≤ 2) :
    ∀ᵐ ω ∂P, ∀ x y : Plane, twoEndedHeight η d v ξ 0 T x y ω = 0 := by
  have hnull : volume (Set.Icc (0 + 1) (T - 1) ∩ Set.Icc 0 T) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (Real.volume_Icc (a := (1 : ℝ)) (b := 1) ▸
      by simp : volume (Set.Icc (1 : ℝ) 1) = 0)
    exact ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  filter_upwards [Rough.noise_zero_ae hξ] with ω hω x y
  have h (x y : Plane) : twoEndedMass η d v ξ 0 T x y ω = 1 := by
    unfold twoEndedMass
    rw [Rough.log_mass_null hnull]
    simp [hω]
  simp [twoEndedHeight, h]

/-- For `T ≤ 2` the mean height vanishes. -/
public theorem meanHeight_of_le_two {η : Mollifier} {d v : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ} (hT : T ≤ 2) :
    meanHeight η d v P ξ T = 0 := by
  unfold meanHeight
  rw [integral_congr_ae (g := fun _ => (0 : ℝ))
    ((ae_twoEndedHeight_eq_zero hξ hT).mono fun ω hω => hω 0 0)]
  simp

/-- The gain of a flow is `0` when `t - s ≤ 2b` (the kernel is then `p_{t-s}(y-x)`). -/
public theorem flowGain_of_not_lt {Ω : Type*} (Z : Flow Ω) {b s t : ℝ} (h : ¬ s + 2 * b < t)
    (x y : Plane) (ω : Ω) : flowGain Z b s t x y ω = 0 := by
  unfold flowGain flowKernel
  rw [ite_eq_right h]
  rcases le_or_gt (heatKernel (t - s) (y - x)) 0 with hp | hp
  · rw [ENNReal.ofReal_of_nonpos hp]
    simp
  · rw [ENNReal.toReal_ofReal hp.le, div_self hp.ne', Real.log_one]

/-- `A_*(T) = 1` for `T ≤ 2`. -/
public theorem flowSize_of_le_two {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Flow Ω)
    {T : ℝ} (hT : T ≤ 2) : flowSize P Z 1 T = 1 := by
  unfold flowSize
  rw [ite_eq_right (by linarith)]

/-- `A_*(T) ≥ 1`. -/
public theorem one_le_flowSize {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Flow Ω)
    (b T : ℝ) : 1 ≤ flowSize P Z b T := by
  unfold flowSize
  split_ifs
  · linarith [Real.sqrt_nonneg (variance (flowGain Z b 0 T 0 0) P)]
  · exact le_rfl

/-- `A^∞(T) ≥ 1`. -/
public theorem one_le_twoEndedGrowthSize (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) (T : ℝ) :
    1 ≤ twoEndedGrowthSize η d v P ξ T := by
  unfold twoEndedGrowthSize
  linarith [Real.sqrt_nonneg (variance (twoEndedHeight η d v ξ 0 T 0 0) P)]

/-- The heat kernel is continuous in space. -/
public theorem continuous_heatKernel (t : ℝ) : Continuous (heatKernel t) := by
  unfold heatKernel
  fun_prop

/-- The smoothed kernel of a random flow is measurable. -/
public theorem measurable_flowKernel {Ω : Type*} [MeasurableSpace Ω] {Z : Flow Ω}
    (hZ : IsRandomFlow Z) (b s t : ℝ) (x y : Plane) : Measurable (flowKernel Z b s t x y) := by
  unfold flowKernel
  split_ifs
  · refine (Measure.measurable_lintegral ?_).comp (hZ.measurable _ _)
    exact ENNReal.measurable_ofReal.comp (Continuous.measurable
      (((continuous_heatKernel b).comp (continuous_fst.sub continuous_const)).mul
        ((continuous_heatKernel b).comp (continuous_const.sub continuous_snd))))
  · exact measurable_const

/-- The gain of a random flow is measurable. -/
public theorem measurable_flowGain {Ω : Type*} [MeasurableSpace Ω] {Z : Flow Ω}
    (hZ : IsRandomFlow Z) (b s t : ℝ) (x y : Plane) : Measurable (flowGain Z b s t x y) :=
  Real.measurable_log.comp
    ((measurable_flowKernel hZ b s t x y).ennreal_toReal.div_const _)

/-- The gain `G^b_{s,t}(x,y)` of the mollified equation is measurable. -/
public theorem measurable_smoothedGain {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) {b s t : ℝ} (hst : s < t)
    (x y : Plane) : Measurable (smoothedGain η d v ξ b s t x y) := by
  have hm := (Foundations.measurability η d v ⊤ hd hv le_top Ω P ξ hξ s t hst).2
    (Set.Icc (s + b) (t - b)) measurableSet_Icc
  exact Real.measurable_log.comp ((hm.2.2 (Measure.dirac (x, y)) inferInstance).1.ennreal_toReal)

/-- The gain of the mollified equation is square integrable (it has the law of a two-ended
height, Lemma 2.1, and `Foundations.TwoEndedIntegrable`). -/
public theorem memLp_two_smoothedGain (η : Mollifier) {v b : ℝ} (hv : 0 < v) (hb : 0 < b)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P) {s t : ℝ} (hst : s + 2 * b ≤ t)
    (x y : Plane) : MemLp (smoothedGain η (refCutoff v) v ξ b s t x y) 2 P := by
  have hid := identDistrib_smoothedGain units_partMass η hv hb hξ hst x y
  have hR : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hm := Foundations.twoEndedIntegrable η (refCutoff v / Real.sqrt b) v ⊤
    (div_pos (Real.exp_pos _) hR) hv.le le_top Ω P ξ hξ.toIsWhiteNoise (s / b) (t / b)
    (div_add_two_le hb hst) ((Real.sqrt b)⁻¹ • x) ((Real.sqrt b)⁻¹ • y) 2 ENNReal.ofNat_ne_top
  exact hid.symm.memLp_snd hm

section Moments

variable {η : Mollifier} {v : ℕ → ℝ} {N : NoiseSequence} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : Flow Ω}

/-- Lemma 2.3(d) for a bounded continuous function. -/
public theorem tendsto_integral_bdd (hd : KernelLimit.partMoments.Stmt)
    (h : RefSeqLimit η v N P Z) (q : SmoothingTriple) (x y : Plane) {Ψ : ℝ → ℝ}
    (hΨ : Continuous Ψ) {B : ℝ} (hB : ∀ g, |Ψ g| ≤ B) :
    Tendsto (fun k => ∫ ω, Ψ (smoothedGain η (refCutoff (v k)) (v k) (N.ξ k)
        q.1.1 q.1.2.1 q.1.2.2 x y ω) ∂N.P k) atTop
      (𝓝 (∫ ω, Ψ (flowGain Z q.1.1 q.1.2.1 q.1.2.2 x y ω) ∂P)) := by
  refine hd.1 η v h.1 h.2.1 N Ω P Z h.2.2.1 h.2.2.2 q x y Ψ B 0 hΨ fun g => ?_
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  simp only [pow_zero]
  linarith [hB g]

/-- The gain of a reference limit point is square integrable (Lemma 2.3(d), second part). -/
public theorem memLp_two_flowGain (hd : KernelLimit.partMoments.Stmt)
    (hZ : IsRefLimitPoint η P Z) (q : SmoothingTriple) (x y : Plane) :
    MemLp (flowGain Z q.1.1 q.1.2.1 q.1.2.2 x y) 2 P := by
  obtain ⟨C, -, Cp, hCp, hb⟩ := hd.2 η (max 1 q.1.1) (le_max_left _ _)
  have h2 := (hb Ω P Z hZ q (le_max_right _ _) x y).2.2.1 2 one_le_two
  set G := flowGain Z q.1.1 q.1.2.1 q.1.2.2 x y
  have hc : MemLp (fun ω => G ω - ∫ ω', G ω' ∂P) 2 P := by
    rw [ENNReal.ofReal_ofNat] at h2
    exact memLp_iff.2 (h2.trans_lt ENNReal.ofReal_lt_top)
  have : G = fun ω => (G ω - ∫ ω', G ω' ∂P) + ∫ ω', G ω' ∂P := by
    funext ω
    ring
  rw [this]
  exact hc.add (memLp_const _)

/-- Lemma 2.3(d) with `Ψ(g) = g` and `Ψ(g) = g²`: the means and the variances of the gains
converge to those of the gains of the limit. -/
public theorem tendsto_mean_variance (hd : KernelLimit.partMoments.Stmt)
    (h : RefSeqLimit η v N P Z) (q : SmoothingTriple) (x y : Plane) :
    Tendsto (fun k => ∫ ω, smoothedGain η (refCutoff (v k)) (v k) (N.ξ k)
        q.1.1 q.1.2.1 q.1.2.2 x y ω ∂N.P k) atTop
      (𝓝 (∫ ω, flowGain Z q.1.1 q.1.2.1 q.1.2.2 x y ω ∂P)) ∧
    Tendsto (fun k => variance (smoothedGain η (refCutoff (v k)) (v k) (N.ξ k)
        q.1.1 q.1.2.1 q.1.2.2 x y) (N.P k)) atTop
      (𝓝 (variance (flowGain Z q.1.1 q.1.2.1 q.1.2.2 x y) P)) := by
  have hmom := hd.1 η v h.1 h.2.1 N Ω P Z h.2.2.1 h.2.2.2 q x y
  have h1 := hmom id 1 1 continuous_id fun g => by simp
  have h2 := hmom (fun g => g ^ 2) 1 2 (continuous_pow 2) fun g => by
    rw [abs_pow]
    linarith
  simp only [id] at h1
  refine ⟨h1, ?_⟩
  have hst : q.1.2.1 + 2 * q.1.1 ≤ q.1.2.2 := q.2.2.le
  have hvar : ∀ k, variance (smoothedGain η (refCutoff (v k)) (v k) (N.ξ k)
      q.1.1 q.1.2.1 q.1.2.2 x y) (N.P k) =
      (∫ ω, smoothedGain η (refCutoff (v k)) (v k) (N.ξ k) q.1.1 q.1.2.1 q.1.2.2 x y ω ^ 2
        ∂N.P k) -
        (∫ ω, smoothedGain η (refCutoff (v k)) (v k) (N.ξ k) q.1.1 q.1.2.1 q.1.2.2 x y ω
          ∂N.P k) ^ 2 := fun k =>
    variance_eq_sub (memLp_two_smoothedGain η (h.1 k) q.2.1 (N.white k) hst x y)
  have hvarZ := variance_eq_sub (memLp_two_flowGain hd h.isRefLimitPoint q x y)
  simp only [hvar, hvarZ, Pi.pow_apply]
  exact h2.sub (h1.pow 2)

end Moments

end KPZ.SHF.Transfer
