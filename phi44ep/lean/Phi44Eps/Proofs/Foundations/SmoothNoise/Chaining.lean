module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Phi44Eps.Proofs.Foundations.SmoothNoise.Grid
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Moments of the maximum of a random field on the unit cube

A field on the cube `[0,1]^k` with `E|X_s - X_t|^{4l} ≤ M|s-t|^{2l}`, `l > k`, and `E|X_0|^{4l} ≤ M` has a
maximum with a moment of the order `4l` which is at most a constant, depending on `k` and `l` only, times `M`.
The proof is chaining along the dyadic grids: the increment at the scale `2⁻ⁿ` is compared with `2^{-n/4}`.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Phi44Eps.Proofs.SmoothNoise

/-- The ratio `2^{-1/4}` of the thresholds at two successive scales. -/
private noncomputable def ratio : ℝ≥0 := NNReal.sqrt (NNReal.sqrt 2⁻¹)

private theorem ratio_pow_four : ratio ^ 4 = 2⁻¹ := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, ratio, NNReal.sq_sqrt, NNReal.sq_sqrt]

private theorem ratio_lt_one : ratio < 1 := by
  by_contra h
  have h1 : (1 : ℝ≥0) ≤ ratio ^ 4 := one_le_pow₀ (not_lt.1 h)
  rw [ratio_pow_four] at h1
  exact absurd h1 (not_le.2 (inv_lt_one_of_one_lt₀ (by norm_num)))

private theorem ratio_pow (n l : ℕ) : ((ratio : ℝ≥0∞) ^ n) ^ (4 * l) = (2⁻¹ : ℝ≥0∞) ^ (n * l) := by
  rw [← pow_mul, show n * (4 * l) = 4 * (n * l) by ring, pow_mul, ← ENNReal.coe_pow, ratio_pow_four]
  simp

private theorem two_pow_mul_inv (n : ℕ) : (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ n = 1 := by
  rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

private theorem ofReal_mesh (n : ℕ) : ENNReal.ofReal (mesh n) = 2⁻¹ ^ n := by
  rw [mesh, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

variable {k l : ℕ} {Ω : Type*}

/-- The sum of the powers of the increments at the scale `2⁻ⁿ`. -/
private noncomputable def level (l : ℕ) (X : (Fin k → ℝ) → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ a : Nearby k n, ‖X (gridPoint a.val.1) ω - X (gridPoint a.val.2) ω‖ₑ ^ (4 * l)

private noncomputable def total (l : ℕ) (X : (Fin k → ℝ) → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∑' n, 2 ^ (n * l) * level l X n ω

private theorem measurable_level [MeasurableSpace Ω] {X : (Fin k → ℝ) → Ω → ℝ} (hX : ∀ t, Measurable (X t)) (n : ℕ) :
    Measurable (level l X n) :=
  Finset.measurable_fun_sum _ fun _ _ => ((hX _).sub (hX _)).enorm.pow_const _

private theorem increment_le (hl : l ≠ 0) (X : (Fin k → ℝ) → Ω → ℝ) (ω : Ω) (n : ℕ) (a : Nearby k n) :
    ‖X (gridPoint a.val.1) ω - X (gridPoint a.val.2) ω‖ₑ ≤
      (ratio : ℝ≥0∞) ^ n * total l X ω ^ ((4 * l : ℕ) : ℝ)⁻¹ := by
  have h4 : 4 * l ≠ 0 := by omega
  rw [← ENNReal.pow_le_pow_left_iff h4, mul_pow, ratio_pow, ENNReal.rpow_inv_natCast_pow h4]
  calc
    _ ≤ level l X n ω :=
      Finset.single_le_sum (f := fun a : Nearby k n =>
        ‖X (gridPoint a.val.1) ω - X (gridPoint a.val.2) ω‖ₑ ^ (4 * l)) (fun _ _ => zero_le) (Finset.mem_univ a)
    _ = 2⁻¹ ^ (n * l) * (2 ^ (n * l) * level l X n ω) := by
      rw [← mul_assoc, mul_comm (2⁻¹ ^ _), two_pow_mul_inv, one_mul]
    _ ≤ _ := by
      gcongr
      exact ENNReal.le_tsum (f := fun n => 2 ^ (n * l) * level l X n ω) n

private theorem nearby_round (n : ℕ) (t : Fin k → ℝ) (ht : t ∈ Cube k) :
    dist (gridPoint (roundGrid (n + 1) t ht)) (gridPoint (refineGrid (roundGrid n t ht))) ≤ 3 * mesh (n + 1) := by
  rw [gridPoint_refineGrid]
  have h₁ := dist_roundGrid_le n t ht
  have h₂ := dist_roundGrid_le (n + 1) t ht
  have h₃ := dist_triangle (gridPoint (roundGrid (n + 1) t ht)) t (gridPoint (roundGrid n t ht))
  rw [dist_comm t] at h₃
  rw [mesh_succ] at h₂ ⊢
  linarith only [h₁, h₂, h₃]

private theorem enorm_grid_le (hl : l ≠ 0) (X : (Fin k → ℝ) → Ω → ℝ) (ω : Ω) (t : Fin k → ℝ) (ht : t ∈ Cube k)
    (n : ℕ) : ‖X (gridPoint (roundGrid n t ht)) ω‖ₑ ≤
      ‖X 0 ω‖ₑ + ∑ m ∈ Finset.range (n + 1), (ratio : ℝ≥0∞) ^ m * total l X ω ^ ((4 * l : ℕ) : ℝ)⁻¹ := by
  have key (x y : ℝ) : ‖x‖ₑ ≤ ‖y‖ₑ + ‖x - y‖ₑ := by
    simpa using enorm_add_le y (x - y)
  induction n with
  | zero =>
    have h := increment_le hl X ω 0 ⟨(roundGrid 0 t ht, fun _ => 0), fun i => by
      have := (roundGrid 0 t ht i).isLt
      simp only [pow_zero] at this
      refine ⟨by omega, by simp⟩⟩
    rw [gridPoint_const_zero] at h
    simp only [zero_add, Finset.sum_range_one]
    exact (key _ (X 0 ω)).trans (by gcongr)
  | succ n ih =>
    have h := increment_le hl X ω (n + 1) ⟨(roundGrid (n + 1) t ht, refineGrid (roundGrid n t ht)),
      nearby_of_dist (nearby_round n t ht)⟩
    dsimp only at h
    rw [gridPoint_refineGrid] at h
    rw [Finset.sum_range_succ, ← add_assoc]
    exact (key _ _).trans (add_le_add ih h)

private theorem enorm_le_of_continuousOn (hl : l ≠ 0) (X : (Fin k → ℝ) → Ω → ℝ) (ω : Ω)
    (hc : ContinuousOn (fun t => X t ω) (Cube k)) (t : Fin k → ℝ) (ht : t ∈ Cube k) :
    ‖X t ω‖ₑ ≤ ‖X 0 ω‖ₑ + (∑' m, (ratio : ℝ≥0∞) ^ m) * total l X ω ^ ((4 * l : ℕ) : ℝ)⁻¹ := by
  have hg : Tendsto (fun n => gridPoint (roundGrid n t ht)) atTop (𝓝[Cube k] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun _ => gridPoint_mem _⟩
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => dist_roundGrid_le n t ht) ?_)
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim := (continuous_enorm.tendsto _).comp ((hc t ht).tendsto.comp hg)
  refine le_of_tendsto hlim (Eventually.of_forall fun n => (enorm_grid_le hl X ω t ht n).trans ?_)
  rw [← Finset.sum_mul]
  gcongr
  exact ENNReal.sum_le_tsum _

private theorem card_mul_le (n : ℕ) : (Fintype.card (Nearby k n) : ℝ≥0∞) ≤ 14 ^ k * (2 ^ n) ^ k := by
  have h : Fintype.card (Nearby k n) ≤ (14 * 2 ^ n) ^ k := by
    refine (card_nearby_le k n).trans (Nat.pow_le_pow_left ?_ k)
    have := Nat.one_le_two_pow (n := n)
    omega
  rw [← mul_pow]
  exact_mod_cast h

private theorem lintegral_total_le [MeasurableSpace Ω] {P : Measure Ω} (hl : k < l) {X : (Fin k → ℝ) → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) {M : ℝ≥0∞}
    (h : ∀ s ∈ Cube k, ∀ t ∈ Cube k,
      ∫⁻ ω, ‖X s ω - X t ω‖ₑ ^ (4 * l) ∂P ≤ M * ENNReal.ofReal (dist s t) ^ (2 * l)) :
    ∫⁻ ω, total l X ω ∂P ≤ 14 ^ k * 3 ^ (2 * l) * 2 * M := by
  have hlevel (n : ℕ) : ∫⁻ ω, level l X n ω ∂P ≤ 14 ^ k * (2 ^ n) ^ k * (M * (3 * 2⁻¹ ^ n) ^ (2 * l)) := by
    unfold level
    rw [lintegral_finsetSum (f := fun (a : Nearby k n) ω =>
      ‖X (gridPoint a.val.1) ω - X (gridPoint a.val.2) ω‖ₑ ^ (4 * l)) _
      fun _ _ => ((hX _).sub (hX _)).enorm.pow_const _]
    refine (Finset.sum_le_card_nsmul _ _ (M * (3 * 2⁻¹ ^ n) ^ (2 * l)) fun a _ => ?_).trans ?_
    · refine (h _ (gridPoint_mem _) _ (gridPoint_mem _)).trans ?_
      gcongr
      refine (ENNReal.ofReal_le_ofReal (nearby_dist a)).trans_eq ?_
      rw [ENNReal.ofReal_mul (by norm_num), ofReal_mesh]
      norm_num
    · rw [nsmul_eq_mul, Finset.card_univ]
      gcongr
      exact card_mul_le n
  have hscale (n : ℕ) : (2 : ℝ≥0∞) ^ (n * l) * ((2 ^ n) ^ k * (2⁻¹ ^ n) ^ (2 * l)) ≤ 2⁻¹ ^ n := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hl
    have e : (2 : ℝ≥0∞) ^ (n * (k + j + 1)) * ((2 ^ n) ^ k * (2⁻¹ ^ n) ^ (2 * (k + j + 1))) =
        (2 ^ n * 2⁻¹ ^ n) ^ (2 * k + j + 1) * (2⁻¹ ^ n) ^ (j + 1) := by
      rw [pow_mul, mul_pow]
      ring
    rw [e, two_pow_mul_inv, one_pow, one_mul]
    exact pow_le_of_le_one zero_le (pow_le_one₀ zero_le (by simp)) (by omega)
  unfold total
  rw [lintegral_tsum fun n => ((measurable_level hX n).const_mul _).aemeasurable]
  calc
    _ ≤ ∑' n : ℕ, 14 ^ k * 3 ^ (2 * l) * M * 2⁻¹ ^ n := by
      refine ENNReal.tsum_le_tsum fun n => ?_
      rw [lintegral_const_mul _ (measurable_level hX n)]
      calc
        _ ≤ 2 ^ (n * l) * (14 ^ k * (2 ^ n) ^ k * (M * (3 * 2⁻¹ ^ n) ^ (2 * l))) := by
          gcongr
          exact hlevel n
        _ = 14 ^ k * 3 ^ (2 * l) * M * (2 ^ (n * l) * ((2 ^ n) ^ k * (2⁻¹ ^ n) ^ (2 * l))) := by
          rw [mul_pow 3]
          ring
        _ ≤ _ := by
          gcongr
          exact hscale n
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      ring

/-- **Moments of the maximum.** The bound `B` is measurable; no measurability of the maximum is needed. -/
public theorem exists_sup_moment (k l : ℕ) (hl : k < l) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (X : (Fin k → ℝ) → Ω → ℝ) (M : ℝ≥0∞),
      (∀ t, Measurable (X t)) →
      (∀ s ∈ Icc (0 : Fin k → ℝ) 1, ∀ t ∈ Icc (0 : Fin k → ℝ) 1,
        ∫⁻ ω, ‖X s ω - X t ω‖ₑ ^ (4 * l) ∂P ≤ M * ENNReal.ofReal (dist s t) ^ (2 * l)) →
      ∫⁻ ω, ‖X 0 ω‖ₑ ^ (4 * l) ∂P ≤ M →
      ∃ B : Ω → ℝ≥0∞, Measurable B ∧ ∫⁻ ω, B ω ∂P ≤ C * M ∧
        ∀ ω, ContinuousOn (fun t => X t ω) (Icc 0 1) → ∀ t ∈ Icc (0 : Fin k → ℝ) 1, ‖X t ω‖ₑ ^ (4 * l) ≤ B ω := by
  let S : ℝ≥0∞ := ∑' m, (ratio : ℝ≥0∞) ^ m
  have hS : S ≠ ⊤ := by
    simp only [S, ENNReal.tsum_geometric]
    refine ENNReal.inv_ne_top.2 (tsub_pos_of_lt ?_).ne'
    exact_mod_cast ratio_lt_one
  have h0 : l ≠ 0 := by omega
  have h4 : 4 * l ≠ 0 := by omega
  refine ⟨2 ^ (4 * l) * (1 + S ^ (4 * l) * (14 ^ k * 3 ^ (2 * l) * 2)), ?_, ?_⟩
  · have := ENNReal.pow_ne_top hS (n := 4 * l)
    finiteness
  intro Ω _ P X M hX hinc hzero
  have hm : Measurable (total l X) := Measurable.tsum fun n => (measurable_level hX n).const_mul _
  have hm0 : Measurable fun ω => ‖X 0 ω‖ₑ ^ (4 * l) := (hX 0).enorm.pow_const _
  have hm1 : Measurable fun ω => ‖X 0 ω‖ₑ ^ (4 * l) + S ^ (4 * l) * total l X ω := hm0.add (hm.const_mul _)
  refine ⟨fun ω => 2 ^ (4 * l) * (‖X 0 ω‖ₑ ^ (4 * l) + S ^ (4 * l) * total l X ω), hm1.const_mul _, ?_, ?_⟩
  · rw [lintegral_const_mul _ hm1, lintegral_add_left hm0, lintegral_const_mul _ hm,
      mul_assoc, add_mul, one_mul, mul_assoc (S ^ _)]
    gcongr
    exact lintegral_total_le hl hX hinc
  · intro ω hc t ht
    refine (pow_le_pow_left₀ zero_le (enorm_le_of_continuousOn h0 X ω hc t ht) _).trans ?_
    set x := ‖X 0 ω‖ₑ
    set y := S * total l X ω ^ ((4 * l : ℕ) : ℝ)⁻¹ with hy
    have e : S ^ (4 * l) * total l X ω = y ^ (4 * l) := by
      rw [hy, mul_pow, ENNReal.rpow_inv_natCast_pow h4]
    change _ ≤ 2 ^ (4 * l) * (x ^ (4 * l) + S ^ (4 * l) * total l X ω)
    rw [e]
    calc
      (x + y) ^ (4 * l) ≤ (2 * max x y) ^ (4 * l) := by
        gcongr
        rw [two_mul]
        exact add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 ^ (4 * l) * max x y ^ (4 * l) := mul_pow _ _ _
      _ ≤ _ := by
        gcongr
        rcases le_total x y with h | h
        · rw [max_eq_right h]; exact le_add_self
        · rw [max_eq_left h]; exact le_self_add

end Phi44Eps.Proofs.SmoothNoise
