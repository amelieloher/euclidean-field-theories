module

public import KPZ.Statements.SHF.StrongLimits
import KPZ.Proofs.SHF.StrongLimits.LocalUniform
import KPZ.Proofs.SHF.StrongLimits.LawTools
import KPZ.Proofs.SHF.KernelLimit.FunctionsSlice
import KPZ.Proofs.Strong.TorusPlaneGain
import KPZ.Proofs.Strong.TorusPlane
import KPZ.Proofs.Strong.Units
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Lemma 7.3(i) of the SHF paper: from the torus to the plane at a fixed strength

Source: `paper-shf/sections/07-polymer.tex:138` (statement) and `:143-144` (proof): "By the proof
of [ALstrong, Corollary 7.3] ... the kernel of the torus converges in `L¹` to that of the plane
for each pair of ends, and the limit is positive. So the logarithms converge in probability at
each point. For the torus and for the plane the function
`(x,y) ↦ log K¹_{Ts,Tt}(x,y) + (|x|²+|y|²)/2` is finite and convex, by (e.convex). Along a
subsequence the convergence holds almost surely at all rational points, and finite convex
functions that converge on a dense set converge uniformly on compact sets. So the convergence in
probability holds in `C(ℝ⁴)`, and the change of variables with the fixed numbers `𝔯_v(T)`,
`A_v(T)`, `γ(v)` preserves it."

Lean route.
* `heightLandscape`: the version of `mollifiedLandscape` built from the continuous two-ended
  height (`twoEndedHeight`, continuous at every sample point by `Foundations.TwoEndedConvex`); the
  two agree almost surely (`mollifiedLandscape_ae_eq`), and the version is measurable.
* The convergence in probability at each point is `Strong.torusPlaneGain` (the proof of
  Corollary 7.3 of paper 2). Convexity gives the local uniform convergence in probability
  (`tendsto_measure_sup_ge`, the quantitative form of Rockafellar's Theorem 10.8), and the
  subsequence argument is `tendstoInDistribution_of_badSets` (Borel–Cantelli and almost sure
  convergence). "In probability" in the statement is written as the convergence in law of the pair
  (torus, plane) to (plane, plane).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF.StrongLimitsProof

private theorem heatKernel_pos {t : ℝ} (ht : 0 < t) (x : Plane) : 0 < heatKernel t x :=
  mul_pos (inv_pos.2 (by positivity)) (Real.exp_pos _)

private theorem continuous_heatKernel (t : ℝ) : Continuous (heatKernel t) := by
  unfold heatKernel
  fun_prop

section Version

variable (η : Mollifier) (d v : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
  (ξ : NoiseSpace ⊤ → Ω → ℝ)

/-- The function `(x,y) ↦ (log p_{T(t-s)}(𝔯y - 𝔯x) + 𝔉_{Ts,Tt}(𝔯x, 𝔯y) - γ T (t-s))/A` of the
rescaled height of the noise `ζ`, with the numbers `A = A_v(T)`, `𝔯 = (T A)^{1/2}`, `γ` of the
plane noise `ξ`. -/
@[expose] public noncomputable def heightFun {l : ℝ≥0∞} (ζ : NoiseSpace l → Ω → ℝ) (T : ℝ)
    (st : OrderedTimes) (ω : Ω) (z : Plane × Plane) : ℝ :=
  (Real.log (heatKernel (T * (st.1.2 - st.1.1))
      (Real.sqrt (T * twoEndedGrowthSize η d v P ξ T) • z.2 -
        Real.sqrt (T * twoEndedGrowthSize η d v P ξ T) • z.1)) +
    twoEndedHeight η d v ζ (T * st.1.1) (T * st.1.2)
      (Real.sqrt (T * twoEndedGrowthSize η d v P ξ T) • z.1)
      (Real.sqrt (T * twoEndedGrowthSize η d v P ξ T) • z.2) ω -
    velocity η d v P ξ * T * (st.1.2 - st.1.1)) / twoEndedGrowthSize η d v P ξ T

/-- The version of `mollifiedLandscape` built from the continuous two-ended height. -/
@[expose] public noncomputable def heightLandscape {l : ℝ≥0∞} (ζ : NoiseSpace l → Ω → ℝ)
    (T : ℝ) (st : OrderedTimes) (ω : Ω) : KernelSlice :=
  open Classical in
  if 2 < T * (st.1.2 - st.1.1) then sliceOf (heightFun η d v P ξ ζ T st ω) else 0

variable {η d v P ξ} [IsProbabilityMeasure P]

private theorem times_le {T : ℝ} {st : OrderedTimes} (h : 2 < T * (st.1.2 - st.1.1)) :
    T * st.1.1 + 2 ≤ T * st.1.2 := by
  nlinarith

public theorem continuous_heightFun (hd : 0 < d) (hv : 0 ≤ v) {l : ℝ≥0∞}
    (hdl : ENNReal.ofReal d ≤ l) {ζ : NoiseSpace l → Ω → ℝ} (hζ : IsWhiteNoise l ζ P) {T : ℝ}
    {st : OrderedTimes} (h : 2 < T * (st.1.2 - st.1.1)) (ω : Ω) :
    Continuous (heightFun η d v P ξ ζ T st ω) := by
  have hc := (Foundations.twoEndedConvex η d v l hd hv hdl Ω P ζ hζ _ _ (times_le h)).2.2.2 ω
  have hpos : 0 < T * (st.1.2 - st.1.1) := by linarith
  unfold heightFun
  refine Continuous.div_const (Continuous.sub (Continuous.add ?_ ?_) continuous_const) _
  · refine Continuous.log ((continuous_heatKernel _).comp (by fun_prop)) fun z => ?_
    exact (heatKernel_pos hpos _).ne'
  · have hg : Continuous fun z : Plane × Plane =>
        (Real.sqrt (T * twoEndedGrowthSize η d v P ξ T) • z.1,
          Real.sqrt (T * twoEndedGrowthSize η d v P ξ T) • z.2) := by fun_prop
    have := hc.comp hg
    simp only [Function.comp_def] at this
    exact this

public theorem measurable_heightLandscape (hd : 0 < d) (hv : 0 ≤ v) {l : ℝ≥0∞}
    (hdl : ENNReal.ofReal d ≤ l) {ζ : NoiseSpace l → Ω → ℝ} (hζ : IsWhiteNoise l ζ P) (T : ℝ)
    (st : OrderedTimes) : Measurable (heightLandscape η d v P ξ ζ T st) := by
  by_cases h : 2 < T * (st.1.2 - st.1.1)
  · refine ContinuousMap.measurable_iff_eval.2 fun z => ?_
    have he : (fun ω => heightLandscape η d v P ξ ζ T st ω z) =
        fun ω => heightFun η d v P ξ ζ T st ω z := funext fun ω => by
      simp only [heightLandscape, ite_eq_left h]
      exact sliceOf_apply (continuous_heightFun hd hv hdl hζ h ω) z
    rw [he]
    have hm := (Foundations.twoEndedConvex η d v l hd hv hdl Ω P ζ hζ _ _ (times_le h)).2.1
      (Real.sqrt (T * twoEndedGrowthSize η d v P ξ T) • z.1)
      (Real.sqrt (T * twoEndedGrowthSize η d v P ξ T) • z.2)
    unfold heightFun
    exact ((hm.const_add _).sub_const _).div_const _
  · have he : heightLandscape η d v P ξ ζ T st = fun _ => 0 := funext fun ω => by
      simp only [heightLandscape, ite_eq_right h]
    rw [he]
    exact measurable_const

/-- The version agrees almost surely with `mollifiedLandscape`. -/
public theorem mollifiedLandscape_ae_eq (hd : 0 < d) (hv : 0 ≤ v) {l : ℝ≥0∞}
    (hdl : ENNReal.ofReal d ≤ l) {ζ : NoiseSpace l → Ω → ℝ} (hζ : IsWhiteNoise l ζ P) (T : ℝ)
    (st : OrderedTimes) :
    mollifiedLandscape η d v P ξ ζ T st =ᵐ[P] heightLandscape η d v P ξ ζ T st := by
  by_cases h : 2 < T * (st.1.2 - st.1.1)
  · have hpos : 0 < T * (st.1.2 - st.1.1) := by linarith
    filter_upwards [(Foundations.twoEndedConvex η d v l hd hv hdl Ω P ζ hζ _ _ (times_le h)).1]
      with ω hω
    simp only [mollifiedLandscape, heightLandscape, ite_eq_left h]
    congr 1
    funext z
    rw [hω, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      Real.log_mul (heatKernel_pos hpos _).ne' (Real.exp_pos _).ne', Real.log_exp]
    rfl
  · refine Filter.Eventually.of_forall fun ω => ?_
    simp only [mollifiedLandscape, heightLandscape, ite_eq_right h]

omit [IsProbabilityMeasure P] in
/-- Close heights give close versions (the size `A ≥ 1`). -/
public theorem abs_heightFun_sub_le {l l' : ℝ≥0∞} (ζ : NoiseSpace l → Ω → ℝ)
    (ζ' : NoiseSpace l' → Ω → ℝ) (T : ℝ) (st : OrderedTimes) (ω : Ω) (z : Plane × Plane) :
    |heightFun η d v P ξ ζ T st ω z - heightFun η d v P ξ ζ' T st ω z| ≤
      |twoEndedHeight η d v ζ (T * st.1.1) (T * st.1.2)
          (Real.sqrt (T * twoEndedGrowthSize η d v P ξ T) • z.1)
          (Real.sqrt (T * twoEndedGrowthSize η d v P ξ T) • z.2) ω -
        twoEndedHeight η d v ζ' (T * st.1.1) (T * st.1.2)
          (Real.sqrt (T * twoEndedGrowthSize η d v P ξ T) • z.1)
          (Real.sqrt (T * twoEndedGrowthSize η d v P ξ T) • z.2) ω| := by
  have hA : 1 ≤ twoEndedGrowthSize η d v P ξ T := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  unfold heightFun
  rw [← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < twoEndedGrowthSize η d v P ξ T)]
  refine (div_le_self (abs_nonneg _) hA).trans (le_of_eq ?_)
  congr 1
  ring

end Version

/-- **Lemma 7.3(i)** (`l.approx`, `paper-shf/sections/07-polymer.tex:138`). -/
public theorem twoApprox_partTorus : TwoApprox.partTorus.Stmt := by
  intro η v T hv hv1 hT Ω _ P _ ξ hξ L hL hL8 ξL hξL hcpl n st
  set d := refCutoff v with hd_def
  have hd : 0 < d := Strong.starCutoff_pos v
  have hd1 : d ≤ 1 := Strong.starCutoff_le_one hv
  have hL0 : ∀ j, 0 ≤ L j := fun j => by linarith [hL8 j]
  have hdl : ∀ j, ENNReal.ofReal d ≤ ENNReal.ofReal (L j) := fun j =>
    ENNReal.ofReal_le_ofReal (by linarith [hL8 j])
  have hξw : IsWhiteNoise ⊤ ξ P := hξ.toIsWhiteNoise
  set A := twoEndedGrowthSize η d v P ξ T
  set r := Real.sqrt (T * A)
  -- the heights at the times of the list
  let H : Fin n → ℕ → Plane × Plane → Ω → ℝ := fun i j w =>
    twoEndedHeight η d v (ξL j) (T * (st i).1.1) (T * (st i).1.2) w.1 w.2
  let H₀ : Fin n → Plane × Plane → Ω → ℝ := fun i w =>
    twoEndedHeight η d v ξ (T * (st i).1.1) (T * (st i).1.2) w.1 w.2
  let good : Fin n → Prop := fun i => 2 < T * ((st i).1.2 - (st i).1.1)
  -- the bad events
  let B : ℕ → ℕ → Set Ω := fun m j => ⋃ (i : Fin n) (_ : good i),
    {ω | ∃ w : Plane × Plane, ‖w‖ ≤ (m : ℝ) + 1 ∧ 1 / ((m : ℝ) + 1) ≤ |H i j w ω - H₀ i w ω|}
  have hpt : ∀ i, good i → ∀ w, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun j => P {ω | ε ≤ |H i j w ω - H₀ i w ω|}) atTop (𝓝 0) := by
    intro i hi w ε hε
    refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
    by_cases hδt : δ = ⊤
    · exact Filter.Eventually.of_forall fun _ => hδt ▸ le_top
    have hδr : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδt
    set ε₀ := min ε δ.toReal
    have hε₀ : 0 < ε₀ := lt_min hε hδr
    obtain ⟨L₀, hL₀⟩ := Strong.torusPlaneGain η d v hd hv.le _ _ (times_le hi) w.1 w.2 ε₀ hε₀
    filter_upwards [hL.eventually_ge_atTop L₀] with j hj
    have hc := hcpl j (T * (st i).1.1) (T * (st i).1.2) (by linarith [times_le hi]) _
      (Strong.isActiveSet_Icc (T * (st i).1.1 + 1) (T * (st i).1.2 - 1)) w.1 w.2
    rw [show L j / 4 = (ENNReal.ofReal (L j)).toReal / 4 by
      rw [ENNReal.toReal_ofReal (hL0 j)]] at hc
    have hb := hL₀ (ENNReal.ofReal (L j)) (ENNReal.ofReal_le_ofReal hj) ENNReal.ofReal_lt_top
      (hdl j) Ω P (ξL j) ξ (hξL j) hξ hc
    calc P {ω | ε ≤ |H i j w ω - H₀ i w ω|} ≤ P {ω | ε₀ ≤ |H i j w ω - H₀ i w ω|} :=
          measure_mono fun ω (hω : ε ≤ _) => (min_le_left ε _).trans hω
      _ ≤ ENNReal.ofReal ε₀ := hb
      _ ≤ ENNReal.ofReal δ.toReal := ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = δ := ENNReal.ofReal_toReal hδt
  have hsup : ∀ i, good i → ∀ (M : ℕ) (ε : ℝ), 0 < ε →
      Tendsto (fun j => P {ω | ∃ w : Plane × Plane, ‖w‖ ≤ (M : ℝ) + 1 ∧
        ε ≤ |H i j w ω - H₀ i w ω|}) atTop (𝓝 0) := by
    intro i hi M ε hε
    let q : Plane × Plane → ℝ := fun w =>
      Real.log (heatKernel (T * (st i).1.2 - T * (st i).1.1) (w.2 - w.1)) +
        (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) / 2
    refine tendsto_measure_sup_ge (q := q) (fun j ω => ?_) (fun ω => ?_) (fun w => ?_)
      (hpt i hi) M hε
    · refine ((Foundations.twoEndedConvex η d v _ hd hv.le (hdl j) Ω P (ξL j) (hξL j).toIsWhiteNoise
        _ _ (times_le hi)).2.2.1 ω).congr fun w _ => ?_
      simp only [H, q]
      ring
    · refine ((Foundations.twoEndedConvex η d v ⊤ hd hv.le le_top Ω P ξ hξw
        _ _ (times_le hi)).2.2.1 ω).congr fun w _ => ?_
      simp only [H₀, q]
      ring
    · exact (Foundations.twoEndedConvex η d v ⊤ hd hv.le le_top Ω P ξ hξw _ _ (times_le hi)).2.1
        w.1 w.2
  have hB : ∀ m, Tendsto (fun j => P (B m j)) atTop (𝓝 0) := by
    intro m
    have hle : ∀ j, P (B m j) ≤ ∑ i : Fin n,
        P {ω | good i ∧ ∃ w : Plane × Plane, ‖w‖ ≤ (m : ℝ) + 1 ∧ 1 / ((m : ℝ) + 1) ≤
          |H i j w ω - H₀ i w ω|} := by
      intro j
      refine (measure_mono ?_).trans (measure_iUnion_fintype_le _ _)
      intro ω hω
      obtain ⟨i, hi, hω⟩ := mem_iUnion₂.1 hω
      exact mem_iUnion.2 ⟨i, hi, hω⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hle
    rw [show (0 : ℝ≥0∞) = ∑ _i : Fin n, 0 by simp]
    refine tendsto_finsetSum _ fun i _ => ?_
    by_cases hi : good i
    · simp only [hi, true_and]
      exact hsup i hi m _ (by positivity)
    · simp only [hi, false_and, ofPred_false, measure_empty]
      exact tendsto_const_nhds
  -- the versions converge in law
  let X : ℕ → Ω → (Fin n → KernelSlice) × (Fin n → KernelSlice) := fun j ω =>
    ((fun i => heightLandscape η d v P ξ (ξL j) T (st i) ω),
      fun i => heightLandscape η d v P ξ ξ T (st i) ω)
  let Y : Ω → (Fin n → KernelSlice) × (Fin n → KernelSlice) := fun ω =>
    ((fun i => heightLandscape η d v P ξ ξ T (st i) ω),
      fun i => heightLandscape η d v P ξ ξ T (st i) ω)
  have hY1 : Measurable fun ω (i : Fin n) => heightLandscape η d v P ξ ξ T (st i) ω :=
    measurable_pi_iff.2 fun i =>
      measurable_heightLandscape (η := η) (P := P) (ξ := ξ) hd hv.le le_top hξw T (st i)
  have hmeasY : Measurable Y := hY1.prodMk hY1
  have hmeasX : ∀ j, Measurable (X j) := fun j =>
    (measurable_pi_iff.2 fun i => measurable_heightLandscape (η := η) (P := P) (ξ := ξ) hd hv.le
      (hdl j) (hξL j).toIsWhiteNoise T (st i) :
        Measurable fun ω (i : Fin n) => heightLandscape η d v P ξ (ξL j) T (st i) ω).prodMk hY1
  have key : TendstoInDistribution X atTop Y (fun _ => P) P := by
    refine tendstoInDistribution_of_badSets (fun j => (hmeasX j).aemeasurable)
      hmeasY.aemeasurable B hB fun ψ ω hω => ?_
    refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun i => ?_) tendsto_const_nhds
    by_cases hi : good i
    · have hi' : 2 < T * ((st i).1.2 - (st i).1.1) := hi
      rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
      intro K hK
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (max (r * R) (1 / ε))
      filter_upwards [hω, eventually_ge_atTop N] with m hm hmN z hz
      have hmN' : (N : ℝ) ≤ m := Nat.cast_le.2 hmN
      have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.1 (hR hz)
      have hw : ‖(r • z.1, r • z.2)‖ ≤ (m : ℝ) + 1 := by
        have : ‖(r • z.1, r • z.2)‖ = r * ‖z‖ := by
          rw [show (r • z.1, r • z.2) = r • z from rfl, norm_smul,
            Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        rw [this]
        have := mul_le_mul_of_nonneg_left hzR (Real.sqrt_nonneg (T * A))
        linarith [le_max_left (r * R) (1 / ε)]
      have hnot : ¬ (1 / ((m : ℝ) + 1) ≤ |H i (ψ m) (r • z.1, r • z.2) ω -
          H₀ i (r • z.1, r • z.2) ω|) := fun hle =>
        hm (mem_iUnion₂.2 ⟨i, hi, ⟨(r • z.1, r • z.2), hw, hle⟩⟩)
      have hsmall : 1 / ((m : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 := le_max_right (r * R) (1 / ε)
        have h2 : 1 / ε < (m : ℝ) + 1 := by linarith
        rwa [div_lt_iff₀ hε, mul_comm] at h2
      have hcont := continuous_heightFun (η := η) (P := P) (ξ := ξ) hd hv.le (hdl (ψ m))
        (hξL (ψ m)).toIsWhiteNoise hi ω
      have hcont₀ := continuous_heightFun (η := η) (P := P) (ξ := ξ) hd hv.le le_top hξw hi ω
      change dist (heightLandscape η d v P ξ ξ T (st i) ω z)
        (heightLandscape η d v P ξ (ξL (ψ m)) T (st i) ω z) < ε
      simp only [heightLandscape, ite_eq_left hi']
      rw [sliceOf_apply hcont₀, sliceOf_apply hcont, Real.dist_eq, abs_sub_comm]
      refine (abs_heightFun_sub_le _ _ T (st i) ω z).trans_lt ?_
      exact (not_le.1 hnot).trans hsmall
    · have hi' : ¬ 2 < T * ((st i).1.2 - (st i).1.1) := hi
      have he : ∀ (l : ℝ≥0∞) (ζ : NoiseSpace l → Ω → ℝ),
          heightLandscape η d v P ξ ζ T (st i) ω = 0 := fun l ζ => by
        simp only [heightLandscape, ite_eq_right hi']
      simp only [he]
      exact tendsto_const_nhds
  refine TendstoInDistribution.congr_ae key (fun j => ?_) ?_
  · have h1 := ae_all_iff.2 fun i => mollifiedLandscape_ae_eq (η := η) (P := P) (ξ := ξ) hd hv.le
      (hdl j) (hξL j).toIsWhiteNoise T (st i)
    have h2 := ae_all_iff.2 fun i => mollifiedLandscape_ae_eq (η := η) (P := P) (ξ := ξ) hd hv.le
      le_top hξw T (st i)
    filter_upwards [h1, h2] with ω hω1 hω2
    exact Prod.ext (funext fun i => (hω1 i).symm) (funext fun i => (hω2 i).symm)
  · have h2 := ae_all_iff.2 fun i => mollifiedLandscape_ae_eq (η := η) (P := P) (ξ := ξ) hd hv.le
      le_top hξw T (st i)
    filter_upwards [h2] with ω hω2
    exact Prod.ext (funext fun i => (hω2 i).symm) (funext fun i => (hω2 i).symm)

end KPZ.SHF.StrongLimitsProof

namespace KPZ.SHF

/-- **Lemma 7.3(i)** (`l.approx`, `paper-shf/sections/07-polymer.tex:138`): for a fixed
strength, the rescaled kernels of the coupled tori converge to those of the plane. -/
public theorem twoApprox_partTorus : TwoApprox.partTorus.Stmt :=
  StrongLimitsProof.twoApprox_partTorus

end KPZ.SHF
