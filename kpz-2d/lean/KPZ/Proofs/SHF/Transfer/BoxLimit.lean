module

public import KPZ.Proofs.SHF.Transfer.Box
import KPZ.Proofs.Strong.BoxPlane
import KPZ.Proofs.Strong.BoxPlaneSteps
import KPZ.Proofs.Strong.Velocity
import KPZ.Proofs.Strong.Size
import KPZ.Proofs.Strong.Units
import KPZ.Proofs.Foundations.TwoEnded.Convex

/-!
# Proposition 2.4(vi) of the SHF paper: the limit

Source: `paper-shf/sections/02-setting.tex:194-196`, proof at `02-setting.tex:211` (see
`KPZ.Proofs.SHF.Transfer.Box` for the quotation and the Lean form).

* `box_finite_limit`: for finitely many ends, the `p`-th moment of the maximum of the quotients
  of the limit is at most `(2^α C(p,α)(A_*(T) + 1) + 1)^p` (Fatou's lemma in law, from the bound
  of Corollary 7.3 at large `k`).
* `box_limit_main`: the supremum over all ends, through a dense sequence of ends, using the
  continuity of `G^*_{0,T}` (`ae_continuous_flowGain`).
* `transfer_box_of`: Proposition 2.4(vi), given Lemma 2.3(c), (d).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF.Transfer

section Main

variable {η : Mollifier} {v : ℕ → ℝ} {N : NoiseSequence} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : Flow Ω}

/-- Corollary 7.3 of paper 2 at the time `T`, for every `0 < v ≤ 1`, with the constant `CB`. -/
def BoxBound (η : Mollifier) (T α p CB : ℝ) : Prop :=
  ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (ξ : NoiseSpace ⊤ → Ω' → ℝ), IsWhiteNoise ⊤ ξ P' → ∀ v' : ℝ, 0 < v' → v' ≤ 1 →
    MemLp (fun ω => ⨆ x : Plane, ⨆ y : Plane, ENNReal.ofReal
        (|twoEndedHeight η (Strong.starCutoff v') v' ξ 0 T
            (growthRadius η (Strong.starCutoff v') v' P' ξ T • x)
            (growthRadius η (Strong.starCutoff v') v' P' ξ T • y) ω -
          velocity η (Strong.starCutoff v') v' P' ξ * T| / (1 + ‖x‖ + ‖y‖) ^ α))
        (ENNReal.ofReal p) P' ∧
      eLpNorm (fun ω => ⨆ x : Plane, ⨆ y : Plane, ENNReal.ofReal
        (|twoEndedHeight η (Strong.starCutoff v') v' ξ 0 T
            (growthRadius η (Strong.starCutoff v') v' P' ξ T • x)
            (growthRadius η (Strong.starCutoff v') v' P' ξ T • y) ω -
          velocity η (Strong.starCutoff v') v' P' ξ * T| / (1 + ‖x‖ + ‖y‖) ^ α))
        (ENNReal.ofReal p) P' ≤ ENNReal.ofReal (CB * Strong.size η v' P' ξ T)

/-- The quotient of the limit at the ends `(𝔯_* z.1, 𝔯_* z.2)`. -/
noncomputable def limitQuot (P : Measure Ω) (Z : Flow Ω) (T α : ℝ) (z : Plane × Plane)
    (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (|flowGain Z 1 0 T (flowRadius P Z 1 T • z.1) (flowRadius P Z 1 T • z.2) ω -
    flowFreeEnergy P Z 1 * T| / (1 + ‖z.1‖ + ‖z.2‖) ^ α)

/-- **Finitely many ends.** -/
theorem box_finite_limit (hc : KernelLimit.partFunctions.Stmt)
    (hd : KernelLimit.partMoments.Stmt) (h : RefSeqLimit η v N P Z) {T α p CB : ℝ}
    (hT : 2 < T) (hα : 0 < α) (hp : 1 ≤ p) (hCB : 0 < CB) (hbox : BoxBound η T α p CB)
    (n : ℕ) (u : Fin n → Plane × Plane) :
    ∫⁻ ω, (⨆ i, limitQuot P Z T α (u i) ω) ^ p ∂P ≤
      ENNReal.ofReal (2 ^ α * CB * (flowSize P Z 1 T + 1) + 1) ^ p := by
  have hp0 : 0 < p := by linarith
  set r := flowRadius P Z 1 T with hrdef
  set γ := flowFreeEnergy P Z 1
  set A := flowSize P Z 1 T
  set c := γ * T
  set w : Fin n → ℝ := fun i => (1 + ‖(u i).1‖ + ‖(u i).2‖) ^ α
  have hw1 : ∀ i, 1 ≤ w i := fun i =>
    Real.one_le_rpow (by linarith [norm_nonneg (u i).1, norm_nonneg (u i).2]) hα.le
  set zz : Fin n → Plane × Plane := fun i => (r • (u i).1, r • (u i).2)
  have hL := lawConv_heights hc h hT zz
  set φ : (Fin n → ℝ) → (Fin n → ℝ) := fun g i => (g i - c) / w i
  have hφc : Continuous φ :=
    continuous_pi fun i => ((continuous_apply i).sub continuous_const).div_const _
  have hfc : Continuous fun g => ‖φ g‖ ^ p :=
    (continuous_norm.comp hφc).rpow_const fun _ => Or.inr hp0.le
  have hf0 : ∀ g, 0 ≤ ‖φ g‖ ^ p := fun g => Real.rpow_nonneg (norm_nonneg _) _
  have hYm : Measurable fun ω (i : Fin n) => flowGain Z 1 0 T (zz i).1 (zz i).2 ω :=
    measurable_pi_iff.2 fun i => measurable_flowGain h.2.2.1 _ _ _ _ _
  set B := 2 ^ α * CB * (A + 1) + 1
  have hA1 : 1 ≤ A := one_le_flowSize P Z 1 T
  have hr0 : 0 < r := Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith))
  have h2α : 0 < (2 : ℝ) ^ α := by positivity
  -- the numbers along the sequence
  have hγ : Tendsto (fun k => velocity η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) * T) atTop
      (𝓝 c) := (tendsto_velocity hd h).1.mul_const T
  have hAk := tendsto_twoEndedGrowthSize hd h T hT.le
  have hrk : Tendsto (fun k => growthRadius η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) T) atTop
      (𝓝 r) := (hAk.const_mul T).sqrt
  have hpre : ∀ᶠ k in atTop, ∫⁻ ω, ENNReal.ofReal (‖φ (fun i => twoEndedHeight η
      (refCutoff (v k)) (v k) (N.ξ k) 0 T (zz i).1 (zz i).2 ω)‖ ^ p) ∂N.P k ≤
      ENNReal.ofReal B ^ p := by
    filter_upwards [h.eventually_le_one, hγ.eventually (Metric.closedBall_mem_nhds c one_pos),
      hrk.eventually (lt_mem_nhds (by linarith : r / 2 < r)),
      hAk.eventually (gt_mem_nhds (by linarith : A < A + 1))] with k hk1 hk2 hk3 hk4
    set rk := growthRadius η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) T
    set ck := velocity η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) * T
    set Ak := twoEndedGrowthSize η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) T
    have hrk0 : 0 < rk := by linarith
    have hcc : |c - ck| ≤ 1 := by
      rw [abs_sub_comm]
      simpa [Metric.mem_closedBall, Real.dist_eq] using hk2
    obtain ⟨hmem, hnorm⟩ := hbox (N.Ω k) (N.P k) (N.ξ k) (N.white k).toIsWhiteNoise (v k)
      (h.1 k) hk1
    rw [Strong.size_eq_twoEndedGrowthSize (N.white k).toIsWhiteNoise] at hnorm
    set Xb := fun ω => ⨆ x : Plane, ⨆ y : Plane, ENNReal.ofReal
        (|twoEndedHeight η (Strong.starCutoff (v k)) (v k) (N.ξ k) 0 T (rk • x) (rk • y) ω -
          ck| / (1 + ‖x‖ + ‖y‖) ^ α) with hXb
    -- the pointwise comparison
    have hpt : ∀ ω, ENNReal.ofReal (‖φ (fun i => twoEndedHeight η (refCutoff (v k)) (v k)
        (N.ξ k) 0 T (zz i).1 (zz i).2 ω)‖ ^ p) ≤ (ENNReal.ofReal (2 ^ α) * Xb ω + 1) ^ p := by
      intro ω
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      refine ENNReal.rpow_le_rpow ?_ hp0.le
      by_cases hX : Xb ω = ⊤
      · rw [hX, ENNReal.mul_top (ENNReal.ofReal_pos.2 h2α).ne', top_add]
        exact le_top
      set R := 2 ^ α * (Xb ω).toReal + 1
      have hR0 : 0 ≤ R := by positivity
      have hRe : ENNReal.ofReal (2 ^ α) * Xb ω + 1 = ENNReal.ofReal R := by
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul h2α.le,
          ENNReal.ofReal_toReal hX, ENNReal.ofReal_one]
      rw [hRe]
      refine ENNReal.ofReal_le_ofReal ((pi_norm_le_iff_of_nonneg hR0).2 fun i => ?_)
      set x' := (r / rk) • (u i).1
      set y' := (r / rk) • (u i).2
      have hx' : rk • x' = r • (u i).1 := by
        rw [smul_smul, mul_div_cancel₀ _ hrk0.ne']
      have hy' : rk • y' = r • (u i).2 := by
        rw [smul_smul, mul_div_cancel₀ _ hrk0.ne']
      have hratio : r / rk ≤ 2 := by rw [div_le_iff₀ hrk0]; linarith
      have hratio0 : 0 ≤ r / rk := by positivity
      have hww : (1 + ‖x'‖ + ‖y'‖) ^ α ≤ 2 ^ α * w i := by
        have hb : 1 + ‖x'‖ + ‖y'‖ ≤ 2 * (1 + ‖(u i).1‖ + ‖(u i).2‖) := by
          simp only [x', y', norm_smul, Real.norm_eq_abs, abs_of_nonneg hratio0]
          have h1 := mul_le_mul_of_nonneg_right hratio (norm_nonneg (u i).1)
          have h2 := mul_le_mul_of_nonneg_right hratio (norm_nonneg (u i).2)
          linarith [norm_nonneg (u i).1, norm_nonneg (u i).2]
        calc (1 + ‖x'‖ + ‖y'‖) ^ α ≤ (2 * (1 + ‖(u i).1‖ + ‖(u i).2‖)) ^ α :=
              Real.rpow_le_rpow (by positivity) hb hα.le
          _ = 2 ^ α * w i := Real.mul_rpow (by norm_num) (by positivity)
      have hXle : ENNReal.ofReal (|twoEndedHeight η (refCutoff (v k)) (v k) (N.ξ k) 0 T
          (r • (u i).1) (r • (u i).2) ω - ck| / (1 + ‖x'‖ + ‖y'‖) ^ α) ≤ Xb ω := by
        rw [← hx', ← hy']
        exact le_iSup₂_of_le (f := fun x y : Plane => ENNReal.ofReal
          (|twoEndedHeight η (Strong.starCutoff (v k)) (v k) (N.ξ k) 0 T (rk • x) (rk • y) ω -
            ck| / (1 + ‖x‖ + ‖y‖) ^ α)) x' y' le_rfl
      have hq := quot_bound (hw1 i) (Real.rpow_pos_of_pos (by positivity) α) hww hcc hXle
      rw [hRe] at hq
      have hq' := (ENNReal.ofReal_le_ofReal_iff hR0).1 hq
      simp only [φ, Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le one_pos (hw1 i))]
      exact hq'
    refine (lintegral_mono hpt).trans ?_
    have hXm : AEMeasurable Xb (N.P k) := hmem.aestronglyMeasurable.aemeasurable
    have hXB : (∫⁻ ω, Xb ω ^ p ∂N.P k) ^ (1 / p) ≤ ENNReal.ofReal (CB * Ak) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
        hmem.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at hnorm
      simp only [enorm_eq_self] at hnorm
      exact hnorm
    have hAk1 : 1 ≤ Ak := one_le_twoEndedGrowthSize _ _ _ _ _ _
    refine (lintegral_affine_rpow_le hXm hp h2α.le (by positivity) hXB).trans ?_
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hp0.le
    have : CB * Ak ≤ CB * (A + 1) := mul_le_mul_of_nonneg_left hk4.le hCB.le
    have := mul_le_mul_of_nonneg_left this h2α.le
    simp only [B]
    nlinarith
  have hfat := hL.lintegral_le hYm.aemeasurable hfc hf0 hpre
  refine le_trans (lintegral_mono fun ω => ?_) hfat
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  refine ENNReal.rpow_le_rpow (iSup_le fun i => ENNReal.ofReal_le_ofReal ?_) hp0.le
  refine le_trans (le_of_eq ?_) (norm_le_pi_norm (φ fun i =>
    flowGain Z 1 0 T (zz i).1 (zz i).2 ω) i)
  simp only [φ, Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le one_pos (hw1 i))]
  rfl

/-- The quotient of the limit is continuous in the ends where the gain is. -/
theorem continuous_limitQuot {P : Measure Ω} {Z : Flow Ω} {T α : ℝ} (hα : 0 < α) {ω : Ω}
    (hω : Continuous fun z : Plane × Plane => flowGain Z 1 0 T z.1 z.2 ω) :
    Continuous fun z : Plane × Plane => limitQuot P Z T α z ω := by
  have h1 : Continuous fun z : Plane × Plane =>
      flowGain Z 1 0 T (flowRadius P Z 1 T • z.1) (flowRadius P Z 1 T • z.2) ω :=
    hω.comp (f := fun z : Plane × Plane => (flowRadius P Z 1 T • z.1, flowRadius P Z 1 T • z.2))
      (by fun_prop)
  have h2 : Continuous fun z : Plane × Plane => (1 + ‖z.1‖ + ‖z.2‖) ^ α :=
    ((continuous_const.add (continuous_norm.comp continuous_fst)).add
      (continuous_norm.comp continuous_snd)).rpow_const fun _ => Or.inr hα.le
  exact ENNReal.continuous_ofReal.comp (((h1.sub continuous_const).abs).div h2
    fun z => (Real.rpow_pos_of_pos (by positivity) α).ne')

/-- The quotient of the limit is measurable. -/
theorem measurable_limitQuot {P : Measure Ω} {Z : Flow Ω} (hZ : IsRandomFlow Z) (T α : ℝ)
    (z : Plane × Plane) : Measurable (limitQuot P Z T α z) :=
  ENNReal.measurable_ofReal.comp
    ((continuous_abs.measurable.comp ((measurable_flowGain hZ _ _ _ _ _).sub_const _)).div_const _)

/-- A bound on the quotient at the ends `(x, y)` is a bound on the gain there. -/
theorem abs_le_of_limitQuot_le {P : Measure Ω} {Z : Flow Ω} {T α : ℝ} {ω : Ω} {S : ℝ≥0∞}
    (hS : S ≠ ⊤) {x y : Plane} (h : limitQuot P Z T α (x, y) ω ≤ S) :
    |flowGain Z 1 0 T (flowRadius P Z 1 T • x) (flowRadius P Z 1 T • y) ω -
      flowFreeEnergy P Z 1 * T| ≤ S.toReal * (1 + ‖x‖ + ‖y‖) ^ α := by
  have hw : 0 < (1 + ‖x‖ + ‖y‖) ^ α := Real.rpow_pos_of_pos (by positivity) α
  exact (div_le_iff₀ hw).1 ((ENNReal.ofReal_le_iff_le_toReal hS).1 h)

/-- Monotone convergence for the `p`-th power of the supremum of a sequence: a bound on the
maxima of the first `m` terms, uniform in `m`, bounds the supremum. -/
theorem lintegral_iSup_rpow_le {W : Type} [MeasurableSpace W] {Q : Measure W}
    {f : ℕ → W → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) {p : ℝ} (hp : 0 < p) {K : ℝ≥0∞}
    (hK : ∀ m : ℕ, ∫⁻ ω, (⨆ i : Fin m, f i ω) ^ p ∂Q ≤ K) :
    ∫⁻ ω, (⨆ n, f n ω) ^ p ∂Q ≤ K := by
  set F : ℕ → W → ℝ≥0∞ := fun m ω => (⨆ i : Fin m, f i ω) ^ p with hF
  have hFm : ∀ m, Measurable (F m) := fun m =>
    (Measurable.iSup fun i : Fin m => hf i).pow_const p
  have hFmono : Monotone F := by
    intro m m' hmm' ω
    refine ENNReal.rpow_le_rpow (iSup_le fun i => ?_) hp.le
    exact le_iSup (fun j : Fin m' => f j ω) (Fin.castLE hmm' i)
  have hsup : ∀ ω, (⨆ n, f n ω) ^ p = ⨆ m, F m ω := by
    intro ω
    have hs : (⨆ n, f n ω) = ⨆ m, ⨆ i : Fin m, f i ω := by
      refine le_antisymm (iSup_le fun n => ?_)
        (iSup_le fun m => iSup_le fun i => le_iSup (fun n => f n ω) i)
      exact le_iSup_of_le (n + 1) (le_iSup_of_le (Fin.last n) le_rfl)
    rw [hs]
    have := (ENNReal.orderIsoRpow p hp).map_iSup (fun m => ⨆ i : Fin m, f i ω)
    simpa only [ENNReal.orderIsoRpow_apply] using this
  simp_rw [hsup]
  rw [lintegral_iSup hFm hFmono]
  exact iSup_le hK

/-- If `∫ S^p ≤ B^p`, then `S < ∞` almost everywhere. -/
theorem ae_lt_top_of_lintegral_rpow_le {W : Type} [MeasurableSpace W] {Q : Measure W}
    {S : W → ℝ≥0∞} (hS : Measurable S) {p B : ℝ} (hp : 0 < p)
    (h : ∫⁻ ω, S ω ^ p ∂Q ≤ ENNReal.ofReal B ^ p) : ∀ᵐ ω ∂Q, S ω < ⊤ := by
  have hne : ∫⁻ ω, S ω ^ p ∂Q ≠ ⊤ :=
    (h.trans_lt (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top)).ne
  filter_upwards [ae_lt_top (hS.pow_const p) hne] with ω hω
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  rw [hc, ENNReal.top_rpow_of_pos hp] at hω
  exact lt_irrefl _ hω

/-- If `∫ S^p ≤ B^p`, then `‖S.toReal‖_p ≤ B`. -/
theorem eLpNorm_toReal_le_of_lintegral {W : Type} [MeasurableSpace W] {Q : Measure W}
    {S : W → ℝ≥0∞} (hS : Measurable S) {p B : ℝ} (hp : 0 < p)
    (h : ∫⁻ ω, S ω ^ p ∂Q ≤ ENNReal.ofReal B ^ p) :
    eLpNorm (fun ω => (S ω).toReal) (ENNReal.ofReal p) Q ≤ ENNReal.ofReal B := by
  have hpne : ENNReal.ofReal p ≠ 0 := by simpa using hp
  calc eLpNorm (fun ω => (S ω).toReal) (ENNReal.ofReal p) Q
      ≤ eLpNorm S (ENNReal.ofReal p) Q := by
        refine eLpNorm_mono_enorm hS.ennreal_toReal.aestronglyMeasurable fun ω => ?_
        rw [enorm_eq_self]
        by_cases hω : S ω = ⊤
        · rw [hω]
          exact le_top
        · rw [Real.enorm_toReal hω]
    _ = (∫⁻ ω, S ω ^ p ∂Q) ^ (1 / p) := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpne ENNReal.ofReal_ne_top
          hS.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
        simp only [enorm_eq_self]
    _ ≤ (ENNReal.ofReal B ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow h (by positivity)
    _ = ENNReal.ofReal B := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- **All ends**, through a dense sequence of ends. -/
theorem box_limit_main (hc : KernelLimit.partFunctions.Stmt)
    (hd : KernelLimit.partMoments.Stmt) (h : RefSeqLimit η v N P Z) {T α p CB : ℝ}
    (hT : 2 < T) (hα : 0 < α) (hp : 1 ≤ p) (hCB : 0 < CB) (hbox : BoxBound η T α p CB) :
    ∃ M : Ω → ℝ,
      (∀ᵐ ω ∂P, ∀ x y : Plane,
        |flowGain Z 1 0 T (flowRadius P Z 1 T • x) (flowRadius P Z 1 T • y) ω -
            flowFreeEnergy P Z 1 * T| ≤ M ω * (1 + ‖x‖ + ‖y‖) ^ α) ∧
      eLpNorm M (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (2 ^ α * CB * (flowSize P Z 1 T + 1) + 1) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (Plane × Plane)
  have hfm : ∀ n, Measurable (limitQuot P Z T α (u n)) := fun n =>
    measurable_limitQuot h.2.2.1 T α (u n)
  have hSdm : Measurable fun ω => ⨆ n, limitQuot P Z T α (u n) ω := Measurable.iSup hfm
  have hint := lintegral_iSup_rpow_le hfm hp0
    fun m => box_finite_limit hc hd h hT hα hp hCB hbox m fun i => u i
  refine ⟨fun ω => (⨆ n, limitQuot P Z T α (u n) ω).toReal, ?_,
    eLpNorm_toReal_le_of_lintegral hSdm hp0 hint⟩
  filter_upwards [ae_continuous_flowGain hc h.isRefLimitPoint (tripleOne T hT),
    ae_lt_top_of_lintegral_rpow_le hSdm hp0 hint] with ω hω hlt x y
  have hω' : Continuous fun z : Plane × Plane => flowGain Z 1 0 T z.1 z.2 ω := hω
  refine abs_le_of_limitQuot_le hlt.ne ?_
  rw [← Strong.iSup_eq_iSup_denseRange hu (continuous_limitQuot (P := P) hα hω')]
  exact le_iSup (fun z => limitQuot P Z T α z ω) (x, y)

end Main

/-- The constant of Corollary 7.3 of paper 2 (with `V = 1`), extended by `1` outside
`0 < α, 1 ≤ p`. -/
noncomputable def boxConst (η : Mollifier) (p α : ℝ) : ℝ :=
  if h : 0 < α ∧ 1 ≤ p then Classical.choose (Strong.BoxPlane.proof η 1 one_pos α p h.1 h.2) else 1

theorem boxConst_pos (η : Mollifier) (p α : ℝ) : 0 < boxConst η p α := by
  unfold boxConst
  split_ifs with h
  · exact (Classical.choose_spec (Strong.BoxPlane.proof η 1 one_pos α p h.1 h.2)).1
  · exact one_pos

theorem boxBound_boxConst (η : Mollifier) {T α p : ℝ} (hT : 2 ≤ T) (hα : 0 < α) (hp : 1 ≤ p) :
    BoxBound η T α p (boxConst η p α) := by
  intro Ω' _ P' _ ξ hξ v' hv' hv'1
  have hspec := (Classical.choose_spec (Strong.BoxPlane.proof η 1 one_pos α p hα hp)).2 Ω' P' ξ hξ
    v' hv' hv'1 T hT
  dsimp only at hspec
  have hb : boxConst η p α = Classical.choose (Strong.BoxPlane.proof η 1 one_pos α p hα hp) := by
    unfold boxConst
    exact dite_eq_left ⟨hα, hp⟩
  rw [hb]
  exact hspec

/-- **Proposition 2.4(vi)**, given Lemma 2.3(c), (d) and the bound `|γ_*| ≤ CN` of (ii). -/
public theorem transfer_box_of (hc : KernelLimit.partFunctions.Stmt)
    (hd : KernelLimit.partMoments.Stmt) (η : Mollifier) {CN : ℝ} (hCN : 0 ≤ CN)
    (hγ : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Flow Ω), IsRefLimitPoint η P Z → |flowFreeEnergy P Z 1| ≤ CN) :
    ∃ Cpα : ℝ → ℝ → ℝ, (∀ p α, 0 < Cpα p α) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : Flow Ω),
      IsRefLimitPoint η P Z → ∀ T α p : ℝ, 2 ≤ T → 0 < α → 1 ≤ p →
        ∃ M : Ω → ℝ,
          (∀ᵐ ω ∂P, ∀ x y : Plane,
            |flowGain Z 1 0 T (flowRadius P Z 1 T • x) (flowRadius P Z 1 T • y) ω -
                flowFreeEnergy P Z 1 * T| ≤ M ω * (1 + ‖x‖ + ‖y‖) ^ α) ∧
          eLpNorm M (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Cpα p α * flowSize P Z 1 T) := by
  refine ⟨fun p α => 2 ^ (α + 1) * boxConst η p α + 1 + 2 * CN, fun p α => ?_, ?_⟩
  · have := boxConst_pos η p α
    positivity
  intro Ω _ P _ Z hZ T α p hT hα hp
  beta_reduce
  have hCB := boxConst_pos η p α
  have hA1 := one_le_flowSize P Z 1 T
  have h2α : 0 < (2 : ℝ) ^ α := by positivity
  set A := flowSize P Z 1 T
  set CB := boxConst η p α
  rcases hT.eq_or_lt with hT2 | hT2
  · -- `T = 2`: the gain vanishes.
    subst hT2
    have hγ' := hγ Ω P Z hZ
    refine ⟨fun _ => 2 * CN, Eventually.of_forall fun ω x y => ?_, ?_⟩
    · show _ ≤ 2 * CN * _
      rw [flowGain_of_not_lt Z (show ¬ (0 : ℝ) + 2 * 1 < 2 by norm_num), zero_sub, abs_neg,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hw : 1 ≤ (1 + ‖x‖ + ‖y‖) ^ α :=
        Real.one_le_rpow (by linarith [norm_nonneg x, norm_nonneg y]) hα.le
      nlinarith
    · refine (eLpNorm_le_of_ae_bound aestronglyMeasurable_const
        (Eventually.of_forall fun _ => le_of_eq (Real.norm_eq_abs _))).trans ?_
      rw [measure_univ, ENNReal.one_rpow, one_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_of_nonneg (by positivity)]
      have : 0 ≤ 2 ^ (α + 1) * CB := by positivity
      nlinarith
  · obtain ⟨v, N, hseq⟩ := exists_refSeqLimit hZ
    obtain ⟨M, hM, hMp⟩ := box_limit_main hc hd hseq hT2 hα hp hCB
      (boxBound_boxConst η hT hα hp)
    refine ⟨M, hM, hMp.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have h2 : (2 : ℝ) ^ (α + 1) = 2 ^ α * 2 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    rw [h2]
    have : 2 ^ α * CB * (A + 1) ≤ 2 ^ α * CB * (2 * A) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith

end KPZ.SHF.Transfer
