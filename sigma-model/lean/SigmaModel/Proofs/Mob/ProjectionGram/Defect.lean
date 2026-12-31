module

public import SigmaModel.Proofs.Mob.ProjectionGram.LocalStep
public import SigmaModel.Proofs.Mob.ProjectionGram.Product
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! The measurable, configuration-dependent supremum of L5321 and L5324. -/

public section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace SigmaModel.MobProjectionGramAux

noncomputable section

variable {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The signed difference of averaged powers at one projected incoming vector. -/
@[expose] def powerDifference (r : ℕ) (v : ι → Amb n) (s : ℝ) (w : Amb n) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i,
    (s * ‖toEuclideanLin (mobProjection (v i)) w‖) ^ (2 * r) - ‖w‖ ^ (2 * r)

/-- Supremum in L5321, expressed using the projected closed unit ball. -/
@[expose] def powerDefect (r : ℕ) (e : Amb n) (v : ι → Amb n) (s : ℝ) : ℝ :=
  (⨆ w : Metric.closedBall (0 : Amb n) 1,
    ENNReal.ofReal |powerDifference r v s (toEuclideanLin (mobProjection e) w)|).toReal

omit [Nonempty ι] in
theorem powerDifference_homogeneous (r : ℕ) (v : ι → Amb n) (s a : ℝ) (w : Amb n) :
    powerDifference r v s (a • w) = |a| ^ (2 * r) * powerDifference r v s w := by
  unfold powerDifference
  simp only [map_smul, norm_smul, Real.norm_eq_abs, mul_left_comm s, mul_pow,
    ← Finset.mul_sum, mul_left_comm (Fintype.card ι : ℝ)⁻¹, mul_sub]

theorem powerDifference_le {r : ℕ} (v : ι → Amb n) (s : ℝ)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 2)
    (w : Amb n) (hw : ‖w‖ ≤ 1) :
    |powerDifference r v s w| ≤ (2 : ℝ) ^ (2 * r) + 1 := by
  have hb (i : ι) : (s * ‖toEuclideanLin (mobProjection (v i)) w‖) ^ (2 * r) ≤
      (2 : ℝ) ^ (2 * r) := by
    apply pow_le_pow_left₀ (by positivity) _
    exact (mul_le_mul hs' ((projection_vector_norm _ _ (hv i)).trans hw)
      (norm_nonneg _) (by norm_num)).trans_eq (mul_one _)
  have h : (Fintype.card ι : ℝ)⁻¹ * ∑ i,
      (s * ‖toEuclideanLin (mobProjection (v i)) w‖) ^ (2 * r) ≤ (2 : ℝ) ^ (2 * r) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hb i)
      (by positivity)).trans_eq ?_
    simp [Fintype.card_ne_zero, nsmul_eq_mul]
  unfold powerDifference
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact add_le_add h (pow_le_one₀ (norm_nonneg _) hw)

theorem defect_bounded {r : ℕ} {e : Amb n} {v : ι → Amb n} {s : ℝ}
    (he : ‖e‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 2) :
    (⨆ w : Metric.closedBall (0 : Amb n) 1,
      ENNReal.ofReal |powerDifference r v s (toEuclideanLin (mobProjection e) w)|) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * r) + 1) := by
  refine iSup_le fun w => ENNReal.ofReal_le_ofReal (powerDifference_le v s hv hs hs' _ ?_)
  exact (projection_vector_norm _ _ he).trans
    (by simpa only [dist_zero_right] using Metric.mem_closedBall.mp w.2)

omit [Nonempty ι] in
theorem defect_nonneg (r : ℕ) (e : Amb n) (v : ι → Amb n) (s : ℝ) :
    0 ≤ powerDefect r e v s := ENNReal.toReal_nonneg

omit [Nonempty ι] in
theorem defect_le_of_unit {r : ℕ} (hr : 0 < r) {e : Amb n} {v : ι → Amb n} {s K : ℝ}
    (he : e = 0 ∨ ‖e‖ = 1) (hK : 0 ≤ K)
    (h : ∀ w : Amb n, ‖w‖ = 1 → inner ℝ e w = 0 → |powerDifference r v s w| ≤ K) :
    powerDefect r e v s ≤ K := by
  have he' : ‖e‖ ≤ 1 := by rcases he with h | h <;> simp [h]
  unfold powerDefect
  apply (ENNReal.toReal_le_of_le_ofReal hK)
  refine iSup_le fun x => ENNReal.ofReal_le_ofReal ?_
  let w := toEuclideanLin (mobProjection e) (x : Amb n)
  have hw : ‖w‖ ≤ 1 :=
    (projection_vector_norm _ _ he').trans
      (by simpa only [dist_zero_right] using Metric.mem_closedBall.mp x.2)
  have ht : inner ℝ e w = 0 := projection_tangent _ _ he
  by_cases hz : w = 0
  · simpa [w, hz, powerDifference, show 2 * r ≠ 0 by omega] using hK
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr hz
  let u := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  have hut : inner ℝ e u = 0 := by rw [real_inner_smul_right, ht, mul_zero]
  have hwu : w = ‖w‖ • u := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  change |powerDifference r v s w| ≤ K
  rw [hwu, powerDifference_homogeneous, abs_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (norm_nonneg w)]
  exact (mul_le_mul_of_nonneg_left (h u hu hut) (by positivity)).trans
    (mul_le_of_le_one_left hK (pow_le_one₀ (norm_nonneg _) hw))

theorem powerDifference_bound {r : ℕ} (hr : 0 < r) {e : Amb n} {v : ι → Amb n} {s : ℝ}
    (he : ‖e‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 2)
    (w : Amb n) (hw : toEuclideanLin (mobProjection e) w = w) :
    |powerDifference r v s w| ≤ powerDefect r e v s * ‖w‖ ^ (2 * r) := by
  by_cases hz : w = 0
  · simp [hz, powerDifference, show 2 * r ≠ 0 by omega]
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr hz
  let u := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  have hm : u ∈ Metric.closedBall (0 : Amb n) 1 := by simp [Metric.mem_closedBall, hu]
  have hu' : toEuclideanLin (mobProjection e) u = u := by simp [u, hw]
  have hwu : w = ‖w‖ • u := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  have hfin : (⨆ x : Metric.closedBall (0 : Amb n) 1,
      ENNReal.ofReal |powerDifference r v s (toEuclideanLin (mobProjection e) x)|) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (defect_bounded he hv hs hs')
  have hle := le_iSup (fun x : Metric.closedBall (0 : Amb n) 1 =>
    ENNReal.ofReal |powerDifference r v s (toEuclideanLin (mobProjection e) x)|) ⟨u, hm⟩
  have hh := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hh
  change |powerDifference r v s (toEuclideanLin (mobProjection e) u)| ≤ powerDefect r e v s at hh
  rw [hu'] at hh
  conv_lhs => rw [hwu, powerDifference_homogeneous]
  rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg w), mul_comm]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

private theorem measurable_matrix_action {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} {w : Ω → Amb n}
    (hA : Measurable A) (hw : Measurable w) :
    Measurable (fun q => toEuclideanLin (A q) (w q)) := by
  have h : Measurable ((fun z : Matrix (Fin n) (Fin n) ℝ × Amb n =>
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) z.1 z.2) ∘ fun q => (A q, w q)) :=
    (Matrix.continuous_uncurry_toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).measurable.comp
      (hA.prodMk hw)
  convert h using 1
  funext q
  exact (congrArg (fun f : Amb n →ₗ[ℝ] Amb n => f (w q))
    (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (A q))).symm

omit [Nonempty ι] in
private theorem measurable_powerDifference {Ω : Type*} [MeasurableSpace Ω]
    {v : ι → Ω → Amb n} {s : Ω → ℝ} {w : Ω → Amb n}
    (hv : ∀ i, Measurable (v i)) (hs : Measurable s) (hw : Measurable w) (r : ℕ) :
    Measurable (fun q => powerDifference r (fun i => v i q) (s q) (w q)) := by
  unfold powerDifference
  have h (i : ι) : Measurable (fun q => toEuclideanLin (mobProjection (v i q)) (w q)) :=
    measurable_matrix_action (measurable_projection.comp (hv i)) hw
  have hsum : Measurable (fun q => ∑ i,
      (s q * ‖toEuclideanLin (mobProjection (v i q)) (w q)‖) ^ (2 * r)) :=
    Finset.measurable_sum _ fun i _ => (hs.mul (h i).norm).pow_const _
  exact ((measurable_const (a := (Fintype.card ι : ℝ)⁻¹)).mul hsum).sub
    (hw.norm.pow_const _)

omit [Nonempty ι] in
theorem measurable_powerDefect {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    {e : Ω → Amb n} {v : ι → Ω → Amb n} {s : Ω → ℝ}
    (he : Measurable e) (hv : ∀ i, Measurable (v i)) (hs : Measurable s) :
    Measurable (fun q => powerDefect r (e q) (fun i => v i q) (s q)) := by
  unfold powerDefect
  apply Measurable.ennreal_toReal
  let F (w : Metric.closedBall (0 : Amb n) 1) (q : Ω) :=
    ENNReal.ofReal |powerDifference r (fun i => v i q) (s q)
      (toEuclideanLin (mobProjection (e q)) w)|
  have hF : (fun q => ⨆ w, F w q) = ⨆ w, F w := by ext q; rw [iSup_apply]
  change Measurable (fun q => ⨆ w, F w q)
  rw [hF]
  apply measurable_iSup_of_lowerSemicontinuous
  · intro x
    unfold F
    have hp : Measurable (fun q => toEuclideanLin (mobProjection (e q)) (x : Amb n)) :=
      measurable_matrix_action (measurable_projection.comp he) measurable_const
    apply Measurable.ennreal_ofReal
    simp only [← Real.norm_eq_abs]
    exact (measurable_powerDifference hv hs hp r).norm
  · intro q
    unfold F
    apply Continuous.lowerSemicontinuous
    apply ENNReal.continuous_ofReal.comp
    unfold powerDifference
    fun_prop

end

end SigmaModel.MobProjectionGramAux
