module

public import SigmaModel.Statements.Bg.Process.Dyson
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Bounded perturbation of the free evolution

Proofs of `ProcessDyson` and `ProcessDysonDomination` for the generator in Paper 1,
L220–L226, using the Volterra argument.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal Topology Interval

namespace SigmaModel.Bg

noncomputable section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

local notation "Tests" => C(X, ℝ)
local notation "Evolution" => ℝ≥0 → Tests →L[ℝ] Tests

private theorem free_norm {P : Evolution} (hP : IsProcessFeller P) (t : ℝ≥0) (f : Tests) :
    ‖P t f‖ ≤ ‖f‖ := by
  simpa using (P t).le_of_opNorm_le (hP.contractive t) f

private theorem free_joint {P : Evolution} (hP : IsProcessFeller P) :
    Continuous (fun p : ℝ≥0 × Tests => P p.1 p.2) := by
  apply (continuous_prod_of_continuous_lipschitzWith
    (fun p : Tests × ℝ≥0 => P p.2 p.1) 1 hP.c0.continuous ?_).comp continuous_swap
  intro t
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simpa [dist_eq_norm, ← map_sub] using free_norm hP t (f - g)

private def integrand (P : Evolution) (W : Tests) (F : ℝ≥0 → Tests)
    (t : ℝ≥0) (s : ℝ) : Tests :=
  P ((t : ℝ) - s).toNNReal (W * F s.toNNReal)

private theorem integrand_continuous {P : Evolution} (hP : IsProcessFeller P) (W : Tests)
    {F : ℝ≥0 → Tests} (hF : Continuous F) :
    Continuous (Function.uncurry (integrand P W F)) := by
  have hc : Continuous (fun p : ℝ≥0 × ℝ =>
      (((p.1 : ℝ) - p.2).toNNReal, W * F p.2.toNNReal)) := by fun_prop
  exact (free_joint hP).comp hc

private theorem integrand_continuous_at_time {P : Evolution} (hP : IsProcessFeller P)
    (W : Tests) {F : ℝ≥0 → Tests} (hF : Continuous F) (t : ℝ≥0) :
    Continuous (integrand P W F t) :=
  (integrand_continuous hP W hF).comp (continuous_const.prodMk continuous_id)

private theorem term_continuous {P : Evolution} (hP : IsProcessFeller P) (W f : Tests)
    (j : ℕ) : Continuous (processDysonTerm P W f j) := by
  induction j with
  | zero => exact hP.c0.continuous f
  | succ j ih =>
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (integrand_continuous hP W ih) continuous_subtype_val

private def factorialWeight (w : ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  (w * s) ^ j / j.factorial

private theorem integral_factorialWeight (w a t : ℝ) (j : ℕ) :
    (∫ s in (0 : ℝ)..t, w * (a * factorialWeight w j s)) =
      a * factorialWeight w (j + 1) t := by
  simp only [factorialWeight, mul_pow]
  have expand (s : ℝ) : w * (a * (w ^ j * s ^ j / j.factorial)) =
      (w * a * w ^ j / j.factorial) * s ^ j := by ring
  simp_rw [expand]
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
    sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ, pow_succ]
  have hj : (j.factorial : ℝ) ≠ 0 := by positivity
  have hj' : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem factorialWeight_mono {w s t : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s)
    (hst : s ≤ t) (j : ℕ) : factorialWeight w j s ≤ factorialWeight w j t := by
  unfold factorialWeight
  gcongr

private theorem convolution_bound {P : Evolution} (hP : IsProcessFeller P) (W : Tests)
    {F : ℝ≥0 → Tests} {a : ℝ} (j : ℕ) (t : ℝ≥0)
    (hF : ∀ s : ℝ≥0, s ≤ t → ‖F s‖ ≤ a * factorialWeight ‖W‖ j s) :
    ‖∫ s in (0 : ℝ)..(t : ℝ), integrand P W F t s‖ ≤
      a * factorialWeight ‖W‖ (j + 1) t := by
  rw [← integral_factorialWeight]
  apply intervalIntegral.norm_integral_le_of_norm_le t.coe_nonneg
  · filter_upwards with s hs
    have hs0 := (le_of_lt hs.1 : 0 ≤ s)
    have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
    calc
      ‖integrand P W F t s‖ ≤ ‖W‖ * ‖F s.toNNReal‖ :=
        (free_norm hP _ _).trans (norm_mul_le _ _)
      _ ≤ ‖W‖ * (a * factorialWeight ‖W‖ j (s.toNNReal : ℝ≥0)) :=
        mul_le_mul_of_nonneg_left (hF _ hst) (norm_nonneg _)
      _ = _ := by rw [Real.coe_toNNReal _ hs0]
  · unfold factorialWeight
    exact (by fun_prop : Continuous (fun s : ℝ => ‖W‖ * (a * ((‖W‖ * s) ^ j /
      (j.factorial : ℝ))))).intervalIntegrable _ _

private theorem term_bound {P : Evolution} (hP : IsProcessFeller P) (W f : Tests)
    (j : ℕ) (t : ℝ≥0) :
    ‖processDysonTerm P W f j t‖ ≤ ‖f‖ * factorialWeight ‖W‖ j t := by
  induction j generalizing t with
  | zero =>
    simpa [processDysonTerm, factorialWeight] using free_norm hP t f
  | succ j ih =>
    exact convolution_bound hP W j t (fun s _ => ih s)

private theorem term_add {P : Evolution} (hP : IsProcessFeller P) (W f g : Tests)
    (j : ℕ) (t : ℝ≥0) :
    processDysonTerm P W (f + g) j t =
      processDysonTerm P W f j t + processDysonTerm P W g j t := by
  induction j generalizing t with
  | zero => exact map_add (P t) f g
  | succ j ih =>
    simp only [processDysonTerm, ih, mul_add, map_add]
    apply intervalIntegral.integral_add
    · exact (integrand_continuous_at_time hP W
        (term_continuous hP W f j) t).intervalIntegrable _ _
    · exact (integrand_continuous_at_time hP W
        (term_continuous hP W g j) t).intervalIntegrable _ _

private theorem term_smul {P : Evolution} (W f : Tests) (c : ℝ) (j : ℕ) (t : ℝ≥0) :
    processDysonTerm P W (c • f) j t = c • processDysonTerm P W f j t := by
  induction j generalizing t with
  | zero => exact map_smul (P t) c f
  | succ j ih =>
    simp only [processDysonTerm, ih, mul_smul_comm, map_smul, intervalIntegral.integral_smul]

private theorem weight_hasSum (w t : ℝ) :
    HasSum (fun j => factorialWeight w j t) (Real.exp (w * t)) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial (w * t)).hasSum

private theorem term_summable {P : Evolution} (hP : IsProcessFeller P) (W f : Tests)
    (t : ℝ≥0) : Summable (fun j => processDysonTerm P W f j t) :=
  ((weight_hasSum ‖W‖ t).summable.mul_left ‖f‖).of_norm_bounded
    (fun j => term_bound hP W f j t)

private def evolution {P : Evolution} (hP : IsProcessFeller P) (W : Tests) : Evolution :=
  fun t =>
    (show Tests →ₗ[ℝ] Tests from
      { toFun := fun f => ∑' j, processDysonTerm P W f j t
        map_add' := fun f g => by
          simp_rw [term_add hP W f g]
          exact (term_summable hP W f t).tsum_add (term_summable hP W g t)
        map_smul' := fun c f => by
          simp_rw [RingHom.id_apply, term_smul W f c]
          exact (term_summable hP W f t).tsum_const_smul c }).mkContinuous
      (Real.exp (‖W‖ * t)) fun f => by
      change ‖∑' j, processDysonTerm P W f j t‖ ≤ _
      rw [mul_comm]
      exact (term_summable hP W f t).hasSum.norm_le_of_bounded
        ((weight_hasSum ‖W‖ t).mul_left ‖f‖) (fun j => term_bound hP W f j t)

private theorem evolution_hasSum {P : Evolution} (hP : IsProcessFeller P) (W f : Tests)
    (t : ℝ≥0) : HasSum (fun j => processDysonTerm P W f j t) (evolution hP W t f) :=
  (term_summable hP W f t).hasSum

private theorem evolution_continuous {P : Evolution} (hP : IsProcessFeller P) (W f : Tests) :
    Continuous (fun t => evolution hP W t f) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  let T : ℝ≥0 := t + 1
  have hT : t < T := by simp [T]
  change ContinuousAt (fun s : ℝ≥0 => ∑' j, processDysonTerm P W f j s) t
  apply ContinuousOn.continuousAt _ (Iic_mem_nhds hT)
  refine continuousOn_tsum (fun j => (term_continuous hP W f j).continuousOn)
    ((weight_hasSum ‖W‖ T).summable.mul_left ‖f‖) (fun j s hs => ?_)
  exact (term_bound hP W f j s).trans
    (mul_le_mul_of_nonneg_left (factorialWeight_mono (norm_nonneg W) s.coe_nonneg hs j)
      (norm_nonneg f))

private theorem evolution_volterra {P : Evolution} (hP : IsProcessFeller P) (W f : Tests)
    (t : ℝ≥0) :
    evolution hP W t f = P t f +
      ∫ s in (0 : ℝ)..(t : ℝ), integrand P W (fun u => evolution hP W u f) t s := by
  let F (j : ℕ) := integrand P W (processDysonTerm P W f j) t
  have hF (j : ℕ) : Continuous (F j) :=
    integrand_continuous_at_time hP W (term_continuous hP W f j) t
  have hsum : Summable (fun j => ∫ s in Ioc (0 : ℝ) (t : ℝ), ‖F j s‖) := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg (fun _ => norm_nonneg _))
      (f := fun j => (‖W‖ * ‖f‖ * (t : ℝ)) * factorialWeight ‖W‖ j t)
      (fun j => ?_) ((weight_hasSum ‖W‖ t).summable.mul_left _)
    rw [← intervalIntegral.integral_of_le t.coe_nonneg]
    calc
      _ ≤ ∫ _ in (0 : ℝ)..(t : ℝ), ‖W‖ * (‖f‖ * factorialWeight ‖W‖ j t) := by
        apply intervalIntegral.integral_mono_on t.coe_nonneg
          ((hF j).norm.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        intro s hs
        have hs0 : 0 ≤ s := hs.1
        have hst : s ≤ (t : ℝ) := hs.2
        refine ((free_norm hP _ _).trans (norm_mul_le _ _)).trans ?_
        refine mul_le_mul_of_nonneg_left ((term_bound hP W f j _).trans ?_) (norm_nonneg _)
        rw [Real.coe_toNNReal _ hs0]
        exact mul_le_mul_of_nonneg_left (factorialWeight_mono (norm_nonneg W) hs0 hst j)
          (norm_nonneg f)
      _ = _ := by rw [intervalIntegral.integral_const]; simp only [sub_zero, smul_eq_mul]; ring
  have hkernel (s : ℝ) :
      (∑' j, F j s) = integrand P W (fun u => evolution hP W u f) t s := by
    let L := (P ((t : ℝ) - s).toNNReal).comp
      ((ContinuousLinearMap.mul ℝ Tests) W)
    exact ((evolution_hasSum hP W f s.toNNReal).map L L.continuous).tsum_eq
  change (∑' j, processDysonTerm P W f j t) = _
  rw [(term_summable hP W f t).tsum_eq_zero_add]
  congr 1
  change (∑' j, ∫ s in (0 : ℝ)..(t : ℝ), F j s) = _
  simp_rw [intervalIntegral.integral_of_le t.coe_nonneg]
  rw [integral_tsum_of_summable_integral_norm
    (fun j => ((hF j).intervalIntegrable (μ := volume) 0 (t : ℝ)).1) hsum]
  simp_rw [hkernel]

private theorem convolution_split {P : Evolution} (hP : IsProcessFeller P) (W : Tests)
    {F : ℝ≥0 → Tests} (hF : Continuous F) (t u : ℝ≥0) :
    (∫ s in (0 : ℝ)..((t + u : ℝ≥0) : ℝ), integrand P W F (t + u) s) =
      P t (∫ s in (0 : ℝ)..(u : ℝ), integrand P W F u s) +
        ∫ s in (0 : ℝ)..(t : ℝ), integrand P W (fun v => F (v + u)) t s := by
  have hc := integrand_continuous_at_time hP W hF (t + u)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (u : ℝ))
    (hc.intervalIntegrable (μ := volume) (u : ℝ) ((t + u : ℝ≥0) : ℝ))]
  congr 1
  · rw [← (P t).intervalIntegral_comp_comm
      ((integrand_continuous_at_time hP W hF u).intervalIntegrable (μ := volume) _ _)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le u.coe_nonneg]
    intro s hs
    have ht : ((↑(t + u) : ℝ) - s).toNNReal = t + ((u : ℝ) - s).toNNReal := by
      rw [NNReal.coe_add, add_sub_assoc, Real.toNNReal_add t.coe_nonneg (sub_nonneg.mpr hs.2)]
      simp
    simp only [integrand, ht, hP.c0.add]
    rfl
  · calc
      _ = ∫ s in (0 : ℝ)..(t : ℝ), integrand P W F (t + u) (s + u) := by
        symm
        rw [intervalIntegral.integral_comp_add_right]
        simp
      _ = _ := ?_
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le t.coe_nonneg]
    intro s hs
    have hu : (s + (u : ℝ)).toNNReal = s.toNNReal + u := by
      rw [Real.toNNReal_add hs.1 u.coe_nonneg, Real.toNNReal_coe]
    have ht : (↑(t + u) : ℝ) - (s + (u : ℝ)) = (t : ℝ) - s := by
      rw [NNReal.coe_add]
      ring
    simp only [integrand, ht, hu]

private theorem convolution_unique_zero {P : Evolution} (hP : IsProcessFeller P) (W : Tests)
    {F : ℝ≥0 → Tests} (hF : Continuous F)
    (h : ∀ t : ℝ≥0, F t = ∫ s in (0 : ℝ)..(t : ℝ), integrand P W F t s)
    (T : ℝ≥0) : F T = 0 := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hF.continuousOn
  have bound (j : ℕ) (t : ℝ≥0) (ht : t ≤ T) :
      ‖F t‖ ≤ C * factorialWeight ‖W‖ j t := by
    induction j generalizing t with
    | zero => simpa [factorialWeight] using hC t ⟨zero_le, ht⟩
    | succ j ih =>
      calc
        ‖F t‖ = ‖∫ s in (0 : ℝ)..(t : ℝ), integrand P W F t s‖ := congrArg norm (h t)
        _ ≤ _ := convolution_bound hP W j t (fun s hs => ih s (hs.trans ht))
  have hlim := ((weight_hasSum ‖W‖ T).summable.tendsto_atTop_zero).const_mul C
  have hzero : ‖F T‖ ≤ 0 := by
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using hlim)
      (fun j => bound j T le_rfl)
  exact norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _))

private theorem evolution_shift {P : Evolution} (hP : IsProcessFeller P) (W f : Tests)
    (t u : ℝ≥0) :
    evolution hP W (t + u) f = P t (evolution hP W u f) +
      ∫ s in (0 : ℝ)..(t : ℝ), integrand P W (fun v => evolution hP W (v + u) f) t s := by
  rw [evolution_volterra hP W f (t + u),
    convolution_split hP W (evolution_continuous hP W f), hP.c0.add]
  change P t (P u f) + (P t _ + _) = _
  rw [← add_assoc, ← map_add, ← evolution_volterra hP W f u]

private theorem evolution_add {P : Evolution} (hP : IsProcessFeller P) (W : Tests)
    (t u : ℝ≥0) : evolution hP W (t + u) = evolution hP W t * evolution hP W u := by
  ext f : 1
  change evolution hP W (t + u) f = evolution hP W t (evolution hP W u f)
  let F (v : ℝ≥0) := evolution hP W (v + u) f
  let G (v : ℝ≥0) := evolution hP W v (evolution hP W u f)
  have hF : Continuous F :=
    (evolution_continuous hP W f).comp (continuous_id.add continuous_const)
  have hG : Continuous G := evolution_continuous hP W _
  apply sub_eq_zero.mp
  apply convolution_unique_zero hP W (hF.sub hG) ?_ t
  intro v
  change F v - G v = _
  have hshift : F v = _ := evolution_shift hP W f v u
  have hvolterra : G v = _ := evolution_volterra hP W (evolution hP W u f) v
  rw [hshift, hvolterra, add_sub_add_left_eq_sub]
  rw [← intervalIntegral.integral_sub
    ((integrand_continuous_at_time hP W hF v).intervalIntegrable (μ := volume) _ _)
    ((integrand_continuous_at_time hP W hG v).intervalIntegrable (μ := volume) _ _)]
  simp only [integrand, Pi.sub_apply, mul_sub, map_sub]

private theorem evolution_zero {P : Evolution} (hP : IsProcessFeller P) (W : Tests) :
    evolution hP W 0 = 1 := by
  ext f : 1
  rw [evolution_volterra hP W f 0]
  simp [hP.c0.zero]

private theorem convolution_hasDerivAt_zero {K : ℝ → ℝ → Tests}
    (hK : Continuous (Function.uncurry K)) :
    HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, K t s) (K 0 0) 0 := by
  let A (t : ℝ) := ∫ r in (0 : ℝ)..1, K t (t * r)
  have hKr : Continuous (Function.uncurry (fun t r => K t (t * r))) :=
    hK.comp (by fun_prop : Continuous (fun p : ℝ × ℝ => (p.1, p.1 * p.2)))
  have hc : Continuous A :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hKr 0 1
  have hzero : A 0 = K 0 0 := by simp [A, intervalIntegral.integral_const]
  have hrescale (t : ℝ) : (∫ s in (0 : ℝ)..t, K t s) = t • A t := by
    simpa only [A, mul_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (K t) t).symm
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto A (𝓝[≠] (0 : ℝ)) (𝓝 (K 0 0)) := by
    rw [← hzero]
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  simp [slope_def_module, hrescale, smul_smul, ht']

private theorem evolution_generator {P : Evolution} (hP : IsProcessFeller P) (W f g : Tests)
    (hg : HasProcessGenerator P f g) :
    HasProcessGenerator (evolution hP W) f (g + W * f) := by
  let K (t s : ℝ) := integrand P W (fun v => evolution hP W v f) t.toNNReal s
  have hK : Continuous (Function.uncurry K) :=
    (integrand_continuous hP W (evolution_continuous hP W f)).comp
      ((continuous_real_toNNReal.comp continuous_fst).prodMk continuous_snd)
  have hzero : K 0 0 = W * f := by
    simp [K, integrand, evolution_zero hP W, hP.c0.zero]
  have hd := (convolution_hasDerivAt_zero hK).hasDerivWithinAt (s := Ici 0)
  rw [hzero] at hd
  refine (hg.add hd).congr (fun t ht => ?_) ?_
  · rw [evolution_volterra hP W f t.toNNReal, Real.coe_toNNReal _ ht]
    rfl
  · simpa using evolution_volterra hP W f 0

private theorem term_positive {P : Evolution} (hP : IsProcessFeller P) {W f : Tests}
    (hW : ∀ x, 0 ≤ W x) (hf : ∀ x, 0 ≤ f x) (j : ℕ) (t : ℝ≥0) (x : X) :
    0 ≤ processDysonTerm P W f j t x := by
  induction j generalizing t x with
  | zero => exact hP.positive t f hf x
  | succ j ih =>
    let F := integrand P W (processDysonTerm P W f j) t
    change 0 ≤ ContinuousMap.evalCLM ℝ x (∫ s in (0 : ℝ)..(t : ℝ), F s)
    rw [← (ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm
      ((integrand_continuous_at_time hP W (term_continuous hP W f j) t).intervalIntegrable
        (μ := volume) _ _)]
    exact intervalIntegral.integral_nonneg_of_forall t.coe_nonneg fun s =>
      hP.positive _ _ (fun y => mul_nonneg (hW y) (ih s.toNNReal y)) x

theorem ProcessDyson.proof : ProcessDyson.Stmt := by
  intro X _ _ P W hP
  refine ⟨?_, evolution hP W,
    ⟨evolution_zero hP W, evolution_add hP W, evolution_continuous hP W⟩,
    evolution_hasSum hP W, ?_, evolution_generator hP W⟩
  · intro f j
    exact ⟨term_continuous hP W f j, fun t => by
      simpa only [factorialWeight, mul_div_assoc] using term_bound hP W f j t⟩
  · intro hW t f hf x
    let ev := ContinuousMap.evalCLM ℝ (M := ℝ) x
    exact (evolution_hasSum hP W f t |>.map ev ev.continuous).nonneg
      (fun j => term_positive hP hW hf j t x)

private theorem free_abs_le {P : Evolution} (hP : IsProcessFeller P)
    (t : ℝ≥0) {f g : Tests} (h : ∀ x, |f x| ≤ g x) (x : X) :
    |P t f x| ≤ P t g x := by
  have hlo := hP.positive t (g + f)
    (fun y => by change 0 ≤ g y + f y; linarith [(abs_le.mp (h y)).1]) x
  have hhi := hP.positive t (g - f)
    (fun y => sub_nonneg.mpr (abs_le.mp (h y)).2) x
  rw [map_add] at hlo
  rw [map_sub] at hhi
  change 0 ≤ P t g x + P t f x at hlo
  change 0 ≤ P t g x - P t f x at hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem integrand_abs_bound {P : Evolution} (hP : IsProcessFeller P)
    (W f : Tests) {F : ℝ≥0 → Tests} (j : ℕ)
    (hF : ∀ v x, |F v x| ≤ factorialWeight ‖W‖ j v * P v f x)
    (t : ℝ≥0) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) (x : X) :
    |integrand P W F t s x| ≤ ‖W‖ * (P t f x * factorialWeight ‖W‖ j s) := by
  have hs0 : 0 ≤ s := hs.1
  have hst : s ≤ (t : ℝ) := hs.2
  have htime : ((t : ℝ) - s).toNNReal + s.toNNReal = t := by
    apply NNReal.eq
    rw [NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.mpr hst), Real.coe_toNNReal _ hs0]
    exact sub_add_cancel _ _
  let G : Tests := (‖W‖ * factorialWeight ‖W‖ j s) • P s.toNNReal f
  have hG (y : X) : |(W * F s.toNNReal) y| ≤ G y := by
    change |W y * F s.toNNReal y| ≤ (‖W‖ * factorialWeight ‖W‖ j s) * P s.toNNReal f y
    rw [abs_mul]
    calc
      _ ≤ ‖W‖ * (factorialWeight ‖W‖ j (s.toNNReal : ℝ≥0) * P s.toNNReal f y) :=
        mul_le_mul (by simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm W y)
          (hF _ y) (abs_nonneg _) (norm_nonneg _)
      _ = _ := by rw [Real.coe_toNNReal _ hs0]; ring
  refine (free_abs_le hP _ hG x).trans (le_of_eq ?_)
  change P ((t : ℝ) - s).toNNReal ((‖W‖ * factorialWeight ‖W‖ j s) • P s.toNNReal f) x = _
  rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
  have hcomp : P ((t : ℝ) - s).toNNReal (P s.toNNReal f) = P t f := by
    change (P ((t : ℝ) - s).toNNReal * P s.toNNReal) f = P t f
    rw [← hP.c0.add, htime]
  rw [hcomp]
  ring

private theorem term_domination {P : Evolution} (hP : IsProcessFeller P) (W : Tests)
    {f : Tests} (hf : ∀ x, 0 ≤ f x) (j : ℕ) (t : ℝ≥0) (x : X) :
    |processDysonTerm P W f j t x| ≤ factorialWeight ‖W‖ j t * P t f x := by
  induction j generalizing t x with
  | zero => simp [processDysonTerm, factorialWeight, abs_of_nonneg (hP.positive t f hf x)]
  | succ j ih =>
    let F := integrand P W (processDysonTerm P W f j) t
    change |ContinuousMap.evalCLM ℝ x (∫ s in (0 : ℝ)..(t : ℝ), F s)| ≤ _
    rw [← (ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm
      ((integrand_continuous_at_time hP W (term_continuous hP W f j) t).intervalIntegrable
        (μ := volume) _ _)]
    rw [mul_comm, ← integral_factorialWeight]
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le t.coe_nonneg
    · filter_upwards with s hs
      rw [Real.norm_eq_abs]
      exact integrand_abs_bound hP W f j ih t s ⟨hs.1.le, hs.2⟩ x
    · unfold factorialWeight
      exact (by fun_prop : Continuous (fun s : ℝ => ‖W‖ * (P t f x * ((‖W‖ * s) ^ j /
        (j.factorial : ℝ))))).intervalIntegrable _ _

theorem ProcessDysonDomination.proof : ProcessDysonDomination.Stmt := by
  intro X _ _ P Q W hP hsum f hf t x
  let ev := ContinuousMap.evalCLM ℝ (M := ℝ) x
  exact hasSum_le
    (fun j => (le_abs_self _).trans (term_domination hP W hf j t x))
    ((hsum f t).map ev ev.continuous) ((weight_hasSum ‖W‖ t).mul_right (P t f x))

end

end SigmaModel.Bg
