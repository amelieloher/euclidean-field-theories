module

public import KPZ.Proofs.SHF.Transfer.Basic
public import KPZ.Proofs.SHF.Transfer.Limits
import KPZ.Proofs.Closed.ConcavityTailsPartHeight
import KPZ.Proofs.Foundations.Law.Invariance
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.SHF.KernelLimit.Bounds
import KPZ.Proofs.SHF.Units

/-!
# Proposition 2.4(iv) of the SHF paper

Source: `paper-shf/sections/02-setting.tex:190-192` (Proposition 2.4(iv)), proof at
`02-setting.tex:199-200` and `:207`:

"(iv) is [ALstrong, Lemma 4.1], whose constants are absolute, applied in the unit of length `√b`
(Lemma 2.1). ... (iv) By Lemma 2.3, the gains `G^b_{s,t}(x,y)` at strength `v` converge to `G` in
law, with convergence of the mean and of the variance. The exponential moment passes to the limit
by Fatou's lemma, and the bound on `P[G ∈ J]` holds for open intervals by the portmanteau theorem,
hence for all intervals. The law of `G + E` has a density, so `P[G^b_{s,t}(x,y) + E ≥ z] → P[G + E ≥ z]
> 0` for every `z`, and a pointwise limit of log-concave functions is log-concave."

Lean inputs: [ALstrong, Lemma 4.1] is Lemma 8.2 of the original paper (`KPZ.ConcavityTails.partHeight.Stmt`,
proved as `KPZ.concavityTails_partHeight`) for the two-ended height; Lemma 2.1 gives the law of
`G^b_{s,t}(x,y)` as that of a two-ended height (`identDistrib_smoothedGain`), whose standard
deviation is that at `(0, t-s, 0, 0)` (`Foundations.TwoEndedInvariance`; `shear_map` is a copy of
the private lemma of `Proofs/Sec09a/SizeGrows/Fallback.lean`). Lemma 2.3(d) is the hypothesis
`KernelLimit.partMoments.Stmt`.

Constants: the limit statement has `c₁ = c/2` and `C₁ = 4e^{c/2} C` with the absolute constants
`C, c` of Lemma 8.2; the slack absorbs the convergence of the means and the variances (no
`ε → 0` limit is needed).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF.Transfer

/-- The law of `𝔉_{r,r+s}(x,y)` is that of `𝔉_{0,s}(0,0)` (a copy of the private `shear_map` of
`Proofs/Sec09a/SizeGrows/Fallback.lean`). -/
theorem shear_map {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (r : ℝ) {s : ℝ} (hs : 2 ≤ s) (x y : Plane) :
    P.map (twoEndedHeight η d v ξ r (r + s) x y) =
      P.map (twoEndedHeight η d v ξ 0 s 0 0) := by
  let α : Plane := s⁻¹ • (y - x)
  have hy : x + s • α = y := by
    dsimp only [α]
    rw [smul_smul, mul_inv_cancel₀ (by linarith : s ≠ 0), one_smul, add_sub_cancel]
  have h := (Foundations.twoEndedInvariance η d v ⊤ hd hv le_top Ω P ξ hξ x α r 1
    (fun _ => 0) (fun _ => s) (fun _ => 0) (fun _ => 0)
    (fun _ => by simpa only [zero_add] using hs)).1
  simp only [zero_add, zero_smul, add_zero, hy, add_comm s r] at h
  have hm := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ
    r (r + s) (by linarith)).2.1 x y
  have hm' := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ
    0 s (by simpa only [zero_add] using hs)).2.1 0 0
  have hh := congrArg (Measure.map fun a : Fin 1 → ℝ => a 0) h
  rw [Measure.map_map (measurable_pi_apply 0) (Measurable.of_eval fun _ => hm),
    Measure.map_map (measurable_pi_apply 0) (Measurable.of_eval fun _ => hm')] at hh
  exact hh

/-- `A^∞(t-s) = 1 + sd[𝔉_{s,t}(x,y)]` for `t ≥ s + 2`. -/
theorem twoEndedGrowthSize_eq_variance {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {s t : ℝ} (hst : s + 2 ≤ t)
    (x y : Plane) :
    twoEndedGrowthSize η d v P ξ (t - s) =
      1 + Real.sqrt (variance (twoEndedHeight η d v ξ s t x y) P) := by
  have hmap := shear_map (η := η) hξ hd hv s (s := t - s) (by linarith) x y
  rw [add_sub_cancel] at hmap
  have hm := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ s t hst).2.1 x y
  have hm' := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ 0 (t - s)
    (by linarith)).2.1 0 0
  have hid : IdentDistrib (twoEndedHeight η d v ξ s t x y) (twoEndedHeight η d v ξ 0 (t - s) 0 0)
      P P := ⟨hm.aemeasurable, hm'.aemeasurable, hmap⟩
  rw [twoEndedGrowthSize, hid.variance_eq]

/-- **[ALstrong, Lemma 4.1] for the gains `G^b_{s,t}(x,y)`** of the plane equation in units of
`R_*`, with absolute constants: the concavity of `z ↦ log P[G + E ≥ z]`, the exponential moment and
the bound on intervals, on the scale `A = 1 + sd[G]`. -/
public theorem exists_gain_tails : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (η : Mollifier) (v : ℝ), 0 < v →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ b s t : ℝ, 0 < b → s + 2 * b ≤ t → ∀ x y : Plane,
      ConcaveOn ℝ univ
          (fun z => Real.log (Tails.tailG P (smoothedGain η (refCutoff v) v ξ b s t x y) z)) ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp (c * |smoothedGain η (refCutoff v) v ξ b s t x y ω -
          ∫ ω', smoothedGain η (refCutoff v) v ξ b s t x y ω' ∂P| /
          (1 + Real.sqrt (variance (smoothedGain η (refCutoff v) v ξ b s t x y) P)))) ∂P) ≤
        ENNReal.ofReal C ∧
      ∀ a a' : ℝ, P {ω | smoothedGain η (refCutoff v) v ξ b s t x y ω ∈ Icc a a'} ≤
        ENNReal.ofReal (C * (1 + (a' - a)) /
          (1 + Real.sqrt (variance (smoothedGain η (refCutoff v) v ξ b s t x y) P))) := by
  obtain ⟨C, c, hC, hc, hCT⟩ := KPZ.concavityTails_partHeight
  refine ⟨C, c, hC, hc, ?_⟩
  intro η v hv Ω _ P _ ξ hξ b s t hb hst x y
  have hR : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hd' : 0 < refCutoff v / Real.sqrt b := div_pos (Real.exp_pos _) hR
  have hst' : s / b + 2 ≤ t / b := div_add_two_le hb hst
  have hid := identDistrib_smoothedGain units_partMass η hv hb hξ hst x y
  set G := smoothedGain η (refCutoff v) v ξ b s t x y
  set F := twoEndedHeight η (refCutoff v / Real.sqrt b) v ξ (s / b) (t / b)
    ((Real.sqrt b)⁻¹ • x) ((Real.sqrt b)⁻¹ • y)
  obtain ⟨hconc, hexp, -, hint⟩ := hCT η (refCutoff v / Real.sqrt b) v ⊤ hd' hv le_top Ω P ξ hξ
    (s / b) (t / b) hst' ((Real.sqrt b)⁻¹ • x) ((Real.sqrt b)⁻¹ • y)
  have hA : twoEndedGrowthSize η (refCutoff v / Real.sqrt b) v P ξ (t / b - s / b) =
      1 + Real.sqrt (variance G P) := by
    rw [twoEndedGrowthSize_eq_variance hξ.toIsWhiteNoise hd' hv.le hst', hid.variance_eq]
  have hmean : ∫ ω, G ω ∂P = ∫ ω, F ω ∂P := hid.integral_eq
  have hGm : Measurable G := measurable_smoothedGain (Real.exp_pos _) hv.le hξ.toIsWhiteNoise
    (by linarith) x y
  have hFm : Measurable F := (Foundations.twoEndedConvex η (refCutoff v / Real.sqrt b) v ⊤ hd'
    hv.le le_top Ω P ξ hξ.toIsWhiteNoise (s / b) (t / b) hst').2.1 _ _
  refine ⟨?_, ?_, fun a a' => ?_⟩
  · have htail : ∀ z, Tails.tailG P G z = Tails.tailG P F z := by
      intro z
      rw [tailG_eq_integral hGm, tailG_eq_integral hFm]
      exact (hid.comp (continuous_expTail.comp (continuous_const.sub continuous_id)).measurable
        ).integral_eq
    simp only [htail]
    exact hconc
  · have hφ : Measurable fun g : ℝ => ENNReal.ofReal (Real.exp (c * |g - ∫ ω', F ω' ∂P| /
        (1 + Real.sqrt (variance G P)))) :=
      ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun g : ℝ => Real.exp
        (c * |g - ∫ ω', F ω' ∂P| / (1 + Real.sqrt (variance G P)))).measurable
    have hl := (hid.comp hφ).lintegral_eq
    simp only [Function.comp_apply] at hl
    rw [hmean, hl, ← hA]
    exact hexp
  · rw [← hA]
    exact (hid.measure_mem_eq measurableSet_Icc).trans_le (hint a a')

/-- **Proposition 2.4(iv)** for every reference limit point, with absolute constants, given
Lemma 2.3(d). -/
public theorem transfer_tails_of (hd : KernelLimit.partMoments.Stmt) :
    ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧
    ∀ (η : Mollifier) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Flow Ω), IsRefLimitPoint η P Z → ∀ q : SmoothingTriple, ∀ x y : Plane,
      let G := flowGain Z q.1.1 q.1.2.1 q.1.2.2 x y
      let A := 1 + Real.sqrt (variance G P)
      ConcaveOn ℝ Set.univ
          (fun z => Real.log ((P.prod (expMeasure 1)) {p | z ≤ G p.1 + p.2}).toReal) ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp (c₁ * |G ω - ∫ ω', G ω' ∂P| / A)) ∂P) ≤
        ENNReal.ofReal C₁ ∧
      ∀ a b : ℝ, P {ω | G ω ∈ Set.Icc a b} ≤ ENNReal.ofReal (C₁ * (1 + (b - a)) / A) := by
  obtain ⟨C, c, hC, hc, hpre⟩ := exists_gain_tails
  refine ⟨4 * Real.exp (c / 2) * C, c / 2, by positivity, by positivity, ?_⟩
  intro η Ω _ P _ Z hZ q x y G A
  obtain ⟨v, N, h⟩ := exists_refSeqLimit hZ
  set Gk := fun k => smoothedGain η (refCutoff (v k)) (v k) (N.ξ k) q.1.1 q.1.2.1 q.1.2.2 x y
    with hGk
  have hL : LawConv N.P Gk P G := fun f hf ⟨B, hB⟩ => tendsto_integral_bdd hd h q x y hf hB
  have hGm : Measurable G := measurable_flowGain h.2.2.1 _ _ _ x y
  have hst : q.1.2.1 + 2 * q.1.1 ≤ q.1.2.2 := q.2.2.le
  have hpk := fun k => hpre η (v k) (h.1 k) (N.Ω k) (N.P k) (N.ξ k) (N.white k) q.1.1 q.1.2.1
    q.1.2.2 q.2.1 hst x y
  obtain ⟨hm, hvar⟩ := tendsto_mean_variance hd h q x y
  set m := ∫ ω, G ω ∂P
  have hA1 : 1 ≤ A := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hAk : Tendsto (fun k => 1 + Real.sqrt (variance (Gk k) (N.P k))) atTop (𝓝 A) :=
    hvar.sqrt.const_add 1
  -- for large `k` the means are close and the scales comparable
  have hev : ∀ᶠ k in atTop, |∫ ω, Gk k ω ∂N.P k - m| ≤ 1 ∧
      A / 2 ≤ 1 + Real.sqrt (variance (Gk k) (N.P k)) ∧
      1 + Real.sqrt (variance (Gk k) (N.P k)) ≤ 2 * A := by
    have h1 := hm.eventually (Metric.closedBall_mem_nhds m one_pos)
    have h2 := hAk.eventually (Icc_mem_nhds (by linarith : A / 2 < A) (by linarith : A < 2 * A))
    filter_upwards [h1, h2] with k hk1 hk2
    exact ⟨by simpa [Real.dist_eq] using hk1, hk2.1, hk2.2⟩
  refine ⟨?_, ?_, fun a b => ?_⟩
  · -- concavity
    refine concaveOn_of_tendsto (fun k => (hpk k).1) fun z => ?_
    have hpos := Tails.tailG_pos (P := P) (Y := G) z
    have hconv : Tendsto (fun k => Tails.tailG (N.P k) (Gk k) z) atTop
        (𝓝 (Tails.tailG P G z)) := by
      have hlim := hL (fun g => expTail (z - g))
        (continuous_expTail.comp (continuous_const.sub continuous_id))
        ⟨1, fun g => by rw [abs_of_pos (expTail_pos _)]; exact expTail_le_one _⟩
      rw [tailG_eq_integral hGm]
      refine hlim.congr fun k => ?_
      exact (tailG_eq_integral (measurable_smoothedGain (show 0 < refCutoff (v k) from
        Real.exp_pos _) (h.1 k).le (N.white k).toIsWhiteNoise (by linarith [q.2.1]) x y) z).symm
    exact ((Real.continuousAt_log hpos.ne').tendsto).comp hconv
  · -- the exponential moment
    refine hL.lintegral_le hGm.aemeasurable (f := fun g => Real.exp (c / 2 * |g - m| / A))
      (by fun_prop) (fun g => (Real.exp_pos _).le) ?_
    filter_upwards [hev] with k hk
    obtain ⟨hk1, -, hk3⟩ := hk
    set mk := ∫ ω, Gk k ω ∂N.P k
    set Ak := 1 + Real.sqrt (variance (Gk k) (N.P k))
    have hAk1 : 1 ≤ Ak := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hpt : ∀ g : ℝ, Real.exp (c / 2 * |g - m| / A) ≤
        Real.exp (c / 2) * Real.exp (c * |g - mk| / Ak) := by
      intro g
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have htri : |g - m| ≤ |g - mk| + 1 := by
        calc |g - m| = |(g - mk) + (mk - m)| := by ring_nf
          _ ≤ |g - mk| + |mk - m| := abs_add_le _ _
          _ ≤ |g - mk| + 1 := by linarith
      have hA0 : 0 < A := by linarith
      have hAk0 : 0 < Ak := by linarith
      have e1 : c / 2 * |g - m| / A ≤ c / 2 * (|g - mk| + 1) / A := by gcongr
      have e2 : c / 2 * (|g - mk| + 1) / A = c / 2 * |g - mk| / A + c / 2 / A := by ring
      have e3 : c / 2 * |g - mk| / A ≤ c * |g - mk| / Ak := by
        rw [div_le_div_iff₀ hA0 hAk0]
        have := mul_nonneg (mul_nonneg hc.le (abs_nonneg (g - mk))) (sub_nonneg.2 hk3)
        nlinarith
      have e4 : c / 2 / A ≤ c / 2 := div_le_self (by positivity) hA1
      linarith
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (c / 2 * |Gk k ω - m| / A)) ∂N.P k
        ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (c / 2)) *
            ENNReal.ofReal (Real.exp (c * |Gk k ω - mk| / Ak)) ∂N.P k := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          exact ENNReal.ofReal_le_ofReal (hpt _)
      _ = ENNReal.ofReal (Real.exp (c / 2)) *
            ∫⁻ ω, ENNReal.ofReal (Real.exp (c * |Gk k ω - mk| / Ak)) ∂N.P k :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp (c / 2)) * ENNReal.ofReal C := by
          gcongr
          exact (hpk k).2.1
      _ ≤ ENNReal.ofReal (4 * Real.exp (c / 2) * C) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          have := Real.exp_pos (c / 2)
          nlinarith
  · -- intervals
    rcases lt_or_ge b a with hab | hab
    · have : {ω | G ω ∈ Set.Icc a b} = ∅ := by
        ext ω
        simp only [mem_ofPred_eq, mem_Icc, mem_empty_iff_false, iff_false, not_and, not_le]
        intro h1
        linarith
      rw [this, measure_empty]
      exact zero_le
    refine hL.measure_Icc_le hGm.aemeasurable (by norm_num : (0 : ℝ) < 1 / 2) ?_
    filter_upwards [hev] with k hk
    obtain ⟨-, hk2, -⟩ := hk
    set Ak := 1 + Real.sqrt (variance (Gk k) (N.P k))
    refine ((hpk k).2.2 (a - 1 / 2) (b + 1 / 2)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hA0 : 0 < A := by linarith
    have hAk0 : 0 < Ak := by linarith
    have hex : 1 ≤ Real.exp (c / 2) := Real.one_le_exp (by positivity)
    rw [div_le_div_iff₀ hAk0 hA0]
    have hba : 0 ≤ b - a := by linarith
    have key : C * (1 + (b + 1 / 2 - (a - 1 / 2))) * A ≤ 4 * C * (1 + (b - a)) * Ak := by
      have : C * (1 + (b + 1 / 2 - (a - 1 / 2))) ≤ 2 * C * (1 + (b - a)) := by nlinarith
      nlinarith
    have : 4 * C * (1 + (b - a)) * Ak ≤ 4 * Real.exp (c / 2) * C * (1 + (b - a)) * Ak := by
      have h0 : 0 ≤ C * (1 + (b - a)) * Ak := by positivity
      nlinarith
    linarith

end KPZ.SHF.Transfer
