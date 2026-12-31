module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# One rate for all late blocks (paper `paper/phi44eps.tex`, lines 7846–7852)

`exists_rate`: let `S` be a pointwise limit of functions `F` on `(0,∞)` that increase from `0` to `1`, with `0 ≤ ω F'(ω) ≤ ¼`, and such that `1/16 ≤ F(ω) ≤ 1/8` only for `ω` in a fixed compact interval.
Then `S(ω) = 3/32` for some `ω > 0`.
-/

public section

open Filter Topology

namespace Phi44Eps.Proofs.CriticalGrowth

/-- The properties of the static correlation that the proof uses (e.exist.slope, lines 7588–7590), and the interval of line 7846. -/
structure IsRateFunction (a b : ℝ) (F : ℝ → ℝ) : Prop where
  differentiableAt : ∀ ω, 0 < ω → DifferentiableAt ℝ F ω
  slope_nonneg : ∀ ω, 0 < ω → 0 ≤ ω * deriv F ω
  slope_le : ∀ ω, 0 < ω → ω * deriv F ω ≤ 1 / 4
  tendsto_zero : Tendsto F (𝓝[>] 0) (𝓝 0)
  tendsto_one : Tendsto F atTop (𝓝 1)
  mem : ∀ ω, 0 < ω → F ω ∈ Set.Icc (1 / 16 : ℝ) (1 / 8) → a ≤ ω ∧ ω ≤ b

variable {a b : ℝ} {F : ℝ → ℝ}

private theorem IsRateFunction.continuousOn (h : IsRateFunction a b F) : ContinuousOn F (Set.Ioi 0) :=
  fun ω hω => (h.differentiableAt ω hω).continuousAt.continuousWithinAt

/-- Below the interval the function is at most `1/16`. -/
private theorem IsRateFunction.le_left (h : IsRateFunction a b F) {x : ℝ} (hx : 0 < x) (hxa : x < a) : F x ≤ 1 / 16 := by
  by_contra! hlt
  obtain ⟨y, h1, h2, h3⟩ := ((h.tendsto_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num))).and (Ioo_mem_nhdsGT hx)).exists
  obtain ⟨z, hz, hFz⟩ := intermediate_value_Icc h3.le (h.continuousOn.mono fun t ht => h2.trans_le ht.1) ⟨h1.le, hlt.le⟩
  linarith [(h.mem z (h2.trans_le hz.1) (by rw [hFz]; norm_num)).1, hz.2]

/-- Above the interval the function is at least `1/8`. -/
private theorem IsRateFunction.le_right (h : IsRateFunction a b F) {x : ℝ} (hx : 0 < x) (hbx : b < x) : 1 / 8 ≤ F x := by
  by_contra! hlt
  obtain ⟨y, h1, h2⟩ := ((h.tendsto_one.eventually (lt_mem_nhds (show (1 / 8 : ℝ) < 1 by norm_num))).and (eventually_ge_atTop x)).exists
  obtain ⟨z, hz, hFz⟩ := intermediate_value_Icc h2 (h.continuousOn.mono fun t ht => hx.trans_le ht.1) ⟨hlt.le, h1.le⟩
  linarith [(h.mem z (hx.trans_le hz.1) (by rw [hFz]; norm_num)).2, hz.1]

/-- The function is Lipschitz in `log ω`. -/
private theorem IsRateFunction.lipschitz (h : IsRateFunction a b F) (s t : ℝ) : |F (Real.exp s) - F (Real.exp t)| ≤ 1 / 4 * |s - t| := by
  have hd (u : ℝ) : HasDerivAt (fun u => F (Real.exp u)) (deriv F (Real.exp u) * Real.exp u) u :=
    (h.differentiableAt _ (Real.exp_pos u)).hasDerivAt.comp u (Real.hasDerivAt_exp u)
  refine convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (fun u _ => (hd u).hasDerivWithinAt) (fun u _ => ?_) (Set.mem_univ t) (Set.mem_univ s)
  rw [Real.norm_eq_abs, mul_comm, abs_of_nonneg (h.slope_nonneg _ (Real.exp_pos u))]
  exact h.slope_le _ (Real.exp_pos u)

/-- **The rate `ω_K`** (line 7852): the limit of the static correlation takes the value `3/32`. -/
theorem exists_rate {S : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hS : ∀ x y, 0 < x → 0 < y → ∀ η > 0, ∃ F, IsRateFunction a b F ∧ |F x - S x| ≤ η ∧ |F y - S y| ≤ η) : ∃ ω, 0 < ω ∧ S ω = 3 / 32 := by
  have hb : 0 < b := ha.trans_le hab
  have h1 : S (a / 2) ≤ 1 / 16 := le_of_forall_pos_le_add fun η hη => by
    obtain ⟨F, hF, h1, -⟩ := hS (a / 2) (a / 2) (by positivity) (by positivity) η hη
    linarith [hF.le_left (x := a / 2) (by positivity) (by linarith), (abs_le.1 h1).1]
  have h2 : 1 / 8 ≤ S (2 * b) := le_of_forall_pos_le_add fun η hη => by
    obtain ⟨F, hF, h1, -⟩ := hS (2 * b) (2 * b) (by positivity) (by positivity) η hη
    linarith [hF.le_right (x := 2 * b) (by positivity) (by linarith), (abs_le.1 h1).2]
  have hlip (s t : ℝ) : |S (Real.exp s) - S (Real.exp t)| ≤ 1 / 4 * |s - t| := le_of_forall_pos_le_add fun η hη => by
    obtain ⟨F, hF, h1, h2⟩ := hS _ _ (Real.exp_pos s) (Real.exp_pos t) (η / 2) (by positivity)
    have h3 := hF.lipschitz s t
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hcont : Continuous fun t => S (Real.exp t) := by
    refine (LipschitzWith.of_dist_le_mul (K := 1 / 4) fun s t => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq]
    simpa using hlip s t
  have hle : Real.log (a / 2) ≤ Real.log (2 * b) := Real.log_le_log (by positivity) (by linarith)
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc hle hcont.continuousOn (show (3 / 32 : ℝ) ∈ _ by
    rw [Real.exp_log (by positivity), Real.exp_log (by positivity)]
    constructor <;> linarith)
  exact ⟨_, Real.exp_pos t, ht⟩

end Phi44Eps.Proofs.CriticalGrowth
