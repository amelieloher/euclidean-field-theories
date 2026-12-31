module

public import Phi44Eps.Proofs.Foundations.TwoSided.Flow
public import Phi44Eps.Proofs.Foundations.TwoSided.Noise
import Phi44Eps.Proofs.Foundations.TwoSided.Contraction
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The solution on the whole time axis, for one path of the noise

Paper `paper/phi44eps.tex`, line 8398. `traj S u z n t` is the solution which starts at the time `-n` from `u`, with the noise `bm z`. If the numbers `e^{-cn} ‖traj (n+1) (-n) - u‖` are summable, then the solutions converge at every
time (`tendsto_limit`). Since the flow is continuous in the initial value, the limit satisfies `limit (s + r) = S r (limit s) (after s z)` (`limit_add`), so it is continuous and solves the equation on every interval
(`limit_solution`). The limit at `t ≤ s` is a measurable function of `u` and the increments of the noise before `s` (`limit_eq_past`).
-/

open MeasureTheory Set Filter
open scoped NNReal Matrix Topology

namespace Phi44Eps.Proofs.TwoSided

open Reversible Reversible.Wiener

variable {X : Type} [Fintype X]

/-- The solution which starts at the time `-n` from `u`. -/
@[expose] public noncomputable def traj (S : ℝ≥0 → (X → ℝ) → WienerPath X → X → ℝ) (u : X → ℝ) (z : WienerPath (X ⊕ X)) (n : ℕ) (t : ℝ) : X → ℝ := S (t + n).toNNReal u (after (-n) z)

/-- The limit of the solutions which start at the times `-n`. -/
@[expose] public noncomputable def limit (S : ℝ≥0 → (X → ℝ) → WienerPath X → X → ℝ) (u : X → ℝ) (z : WienerPath (X ⊕ X)) (t : ℝ) : X → ℝ := limUnder atTop fun n => traj S u z n t

/-- The noise from the time `s - r` to the time `s`, from the increments before `s`. -/
private noncomputable def rev (r : ℝ≥0) (H : WienerPath X) : WienerPath X := ⟨fun t => H (r - t) - H r, by fun_prop⟩

private theorem measurable_rev (r : ℝ≥0) : Measurable (rev r : WienerPath X → WienerPath X) :=
  ContinuousMap.measurable_iff_eval.2 fun t => ((continuous_eval_const (r - t)).sub (continuous_eval_const r)).measurable

/-- The value at the time `t ≤ s` as a function of the initial field and the noise before `s`. -/
public noncomputable def past (S : ℝ≥0 → (X → ℝ) → WienerPath X → X → ℝ) (s t : ℝ) (u : X → ℝ) (H : WienerPath X) : X → ℝ :=
  limUnder atTop fun n : ℕ => S (t + n).toNNReal u (rev (s + n).toNNReal H)

variable [DecidableEq X] {B : Matrix X X ℝ} {U : (X → ℝ) → ℝ} {S : ℝ≥0 → (X → ℝ) → WienerPath X → X → ℝ} {c : ℝ}

public theorem measurable_traj (h : IsStableFlow B U S c) (n : ℕ) (t : ℝ) : Measurable fun p : (X → ℝ) × WienerPath (X ⊕ X) => traj S p.1 p.2 n t :=
  (h.measurable _).comp (measurable_fst.prodMk ((measurable_after _).comp measurable_snd))

public theorem measurable_limit (h : IsStableFlow B U S c) (t : ℝ) : Measurable fun p : (X → ℝ) × WienerPath (X ⊕ X) => limit S p.1 p.2 t :=
  (StronglyMeasurable.limUnder fun n => (measurable_traj h n t).stronglyMeasurable).measurable

public theorem measurable_past (h : IsStableFlow B U S c) (s t : ℝ) : Measurable fun p : (X → ℝ) × WienerPath X => past S s t p.1 p.2 :=
  (StronglyMeasurable.limUnder fun n : ℕ => ((h.measurable (t + n).toNNReal).comp (measurable_fst.prodMk ((measurable_rev (s + n).toNNReal).comp measurable_snd))).stronglyMeasurable).measurable

/-- The limit at the time `t ≤ s` depends only on `u` and the noise before `s`. -/
public theorem limit_eq_past (h : IsStableFlow B U S c) {s t : ℝ} (hts : t ≤ s) (u : X → ℝ) (z : WienerPath (X ⊕ X)) : limit S u z t = past S s t u (before s z) := by
  unfold limit past limUnder
  congr 1
  refine Filter.map_congr ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (-t)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : -t ≤ n := hN.trans (Nat.cast_le.2 hn)
  refine h.congr_noise (fun τ hτ x => ?_) u
  have h0 : 0 ≤ t + n := by linarith only [hn']
  have h1 : (τ : ℝ) ≤ t + n := (NNReal.coe_le_coe.2 hτ).trans_eq (Real.coe_toNNReal _ h0)
  have h2 : ((s + n).toNNReal : ℝ) = s + n := Real.coe_toNNReal _ (by linarith only [h0, hts])
  have h3 : τ ≤ (s + n).toNNReal := by
    rw [← NNReal.coe_le_coe, h2]
    linarith only [h1, hts]
  have e1 : s - ((s + n).toNNReal - τ : ℝ≥0) = -n + τ := by
    rw [NNReal.coe_sub h3, h2]
    ring
  have e2 : s - (s + n).toNNReal = -n := by
    rw [h2]
    ring
  have hr (τ : ℝ≥0) : rev (s + n).toNNReal (before s z) τ x = before s z ((s + n).toNNReal - τ) x - before s z (s + n).toNNReal x := rfl
  rw [hr, hr, after_apply, after_apply, before_apply, before_apply, before_apply, e1, e2, tsub_zero, e2, NNReal.coe_zero, add_zero]
  ring

public theorem traj_add (h : IsStableFlow B U S c) (hU : ContDiff ℝ 2 U) (u : X → ℝ) (z : WienerPath (X ⊕ X)) {n : ℕ} {s : ℝ} (hs : -n ≤ s) (r : ℝ≥0) :
    traj S u z n (s + r) = S r (traj S u z n s) (after s z) := by
  have h0 : 0 ≤ s + n := by linarith only [hs]
  have e : (s + r + n).toNNReal = (s + n).toNNReal + r := by
    rw [add_right_comm, Real.toNNReal_add h0 r.coe_nonneg, Real.toNNReal_coe]
  rw [traj, e]
  refine h.restart (continuous_drift B hU) _ r (fun t x => ?_) u
  have e1 : -(n : ℝ) + ((s + n).toNNReal + t : ℝ≥0) = s + t := by
    rw [NNReal.coe_add, Real.coe_toNNReal _ h0]
    ring
  have e2 : -(n : ℝ) + (s + n).toNNReal = s := by
    rw [Real.coe_toNNReal _ h0]
    ring
  rw [after_apply, after_apply, after_apply, after_apply, e1, e2, NNReal.coe_zero, add_zero]
  ring

private theorem norm_traj_succ_sub (h : IsStableFlow B U S c) (hU : ContDiff ℝ 2 U) (u : X → ℝ) (z : WienerPath (X ⊕ X)) {n : ℕ} {t : ℝ} (ht : -n ≤ t) :
    ‖traj S u z (n + 1) t - traj S u z n t‖ ≤ Real.exp (-c * t) * (Real.exp (-c * n) * ‖traj S u z (n + 1) (-n) - u‖) := by
  have h0 : 0 ≤ t + n := by linarith only [ht]
  have e : t = -n + ((t + n).toNNReal : ℝ) := by
    rw [Real.coe_toNNReal _ h0]
    ring
  have h1 := traj_add h hU u z (n := n + 1) (s := -n) (by push_cast; linarith only) (t + n).toNNReal
  rw [← e] at h1
  rw [h1]
  refine (h.norm_sub_le (fun _ _ _ => rfl) _ _).trans_eq ?_
  rw [Real.coe_toNNReal _ h0, mul_add, Real.exp_add, mul_assoc]

/-- The condition on the path under which the solutions converge. -/
@[expose] public def IsGood (S : ℝ≥0 → (X → ℝ) → WienerPath X → X → ℝ) (c : ℝ) (u : X → ℝ) (z : WienerPath (X ⊕ X)) : Prop :=
  Summable fun n : ℕ => Real.exp (-c * n) * ‖traj S u z (n + 1) (-n) - u‖

public theorem tendsto_limit (h : IsStableFlow B U S c) (hU : ContDiff ℝ 2 U) {u : X → ℝ} {z : WienerPath (X ⊕ X)} (hz : IsGood S c u z) (t : ℝ) :
    Tendsto (fun n => traj S u z n t) atTop (𝓝 (limit S u z t)) := by
  have h1 : Summable fun n => dist (traj S u z n t) (traj S u z (n + 1) t) := by
    refine Summable.of_norm_bounded_eventually_nat (hz.mul_left (Real.exp (-c * t))) ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (-t)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.norm_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
    exact norm_traj_succ_sub h hU u z (by linarith only [hN.trans (Nat.cast_le.2 hn)])
  exact (cauchySeq_of_summable_dist h1).tendsto_limUnder

/-- The limit after `s` is the solution from its value at `s`. -/
public theorem limit_add (h : IsStableFlow B U S c) (hU : ContDiff ℝ 2 U) {u : X → ℝ} {z : WienerPath (X ⊕ X)} (hz : IsGood S c u z) (s : ℝ) (r : ℝ≥0) :
    limit S u z (s + r) = S r (limit S u z s) (after s z) := by
  have h1 := ((h.continuous_initial r (after s z)).tendsto _).comp (tendsto_limit h hU hz s)
  refine tendsto_nhds_unique (tendsto_limit h hU hz (s + r)) (h1.congr' ?_)
  obtain ⟨N, hN⟩ := exists_nat_ge (-s)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (traj_add h hU u z (by linarith only [hN.trans (Nat.cast_le.2 hn)]) r).symm

public theorem continuous_limit (h : IsStableFlow B U S c) (hU : ContDiff ℝ 2 U) {u : X → ℝ} {z : WienerPath (X ⊕ X)} (hz : IsGood S c u z) : Continuous fun t => limit S u z t := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have h1 : Continuous fun a : ℝ => S (a - (t - 1)).toNNReal (limit S u z (t - 1)) (after (t - 1) z) :=
    (h.solution _ _).continuous.comp (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))
  refine h1.continuousAt.congr ?_
  filter_upwards [Ioi_mem_nhds (sub_one_lt t)] with a ha
  rw [← limit_add h hU hz, Real.coe_toNNReal _ (sub_pos.2 ha).le, add_sub_cancel]

/-- The limit solves the equation on every interval. -/
public theorem limit_solution (h : IsStableFlow B U S c) (hU : ContDiff ℝ 2 U) {u : X → ℝ} {z : WienerPath (X ⊕ X)} (hz : IsGood S c u z) {s t : ℝ} (hst : s ≤ t) (x : X) :
    limit S u z t x = limit S u z s x + (∫ a in s..t, diffusionDrift B U (limit S u z a) x) + √2 * (Bᵀ *ᵥ fun y => bm z t y - bm z s y) x := by
  have hr : ((t - s).toNNReal : ℝ) = t - s := Real.coe_toNNReal _ (sub_nonneg.2 hst)
  have h1 := (h.solution (limit S u z s) (after s z)).integral_eq (t - s).toNNReal x
  simp only [h.start, ← limit_add h hU hz] at h1
  rw [hr, add_sub_cancel] at h1
  have h2 : ∫ a in (0 : ℝ)..(t - s), diffusionDrift B U (limit S u z (s + a.toNNReal)) x = ∫ a in s..t, diffusionDrift B U (limit S u z a) x := by
    have h5 := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := t - s) (fun a : ℝ => diffusionDrift B U (limit S u z a) x) s
    rw [add_zero, add_sub_cancel] at h5
    rw [← h5]
    refine intervalIntegral.integral_congr fun a ha => ?_
    rw [uIcc_of_le (sub_nonneg.2 hst)] at ha
    rw [Real.coe_toNNReal _ ha.1]
  have h3 : (√2 • (Bᵀ *ᵥ fun y => after s z (t - s).toNNReal y)) x - (√2 • (Bᵀ *ᵥ fun y => after s z 0 y)) x = √2 * (Bᵀ *ᵥ fun y => bm z t y - bm z s y) x := by
    have e : (fun y => after s z 0 y) = 0 := by
      funext y
      rw [after_apply, NNReal.coe_zero, add_zero, sub_self]
      rfl
    rw [e, Matrix.mulVec_zero, smul_zero, Pi.zero_apply, sub_zero]
    simp only [Pi.smul_apply, smul_eq_mul, after_apply, hr, add_sub_cancel]
  rw [h1, h2, h3]

end Phi44Eps.Proofs.TwoSided
