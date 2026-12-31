module

public import Phi44.Defs.S7.Reference
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Phi44.Proofs.Foundations.Fnd.Riemann
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Grid limits for the reference Fourier sums

A continuous cutoff is handled by Riemann sums. A family of such
cutoffs with vanishing errors gives a limit of the original sequence
by the Cauchy criterion (paper line 2934).
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs

private abbrev cube (a : ℝ) : Set (Fin 4 → ℝ) := Icc 0 (fun _ => a)

private theorem grid_corners_limit {a : ℝ} (ha : 0 < a) {F : (Fin 4 → ℝ) → ℝ}
    (hF : ContinuousOn F (cube a)) :
    Tendsto (fun n : ℕ => (a / n) ^ 4 *
      ∑ j : Fin 4 → Fin n, F (fun k => a / n * ((j k : ℕ) : ℝ))) atTop
      (𝓝 (∫ u in cube a, F u)) := by
  have hc : IsCompact (cube a) := isCompact_Icc
  have hint : IntegrableOn F (cube a) := hF.integrableOn_compact hc
  have huc := Metric.uniformContinuousOn_iff.mp (hc.uniformContinuousOn_of_continuous hF)
  have hmesh : Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul a
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := ε / (2 * a ^ 4)
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨δ, hδ, hclose⟩ := huc η hη
  filter_upwards [hmesh.eventually (gt_mem_nhds hδ), eventually_ge_atTop (1 : ℕ)] with n hn hn'
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let t := a / (n : ℝ)
  have ht : 0 < t := div_pos ha hn0
  have htn : t * n = a := div_mul_cancel₀ _ hn0.ne'
  have hosc (j : Fin 4 → Fin n) (u : Fin 4 → ℝ)
      (hu : ∀ k, t * ((j k : ℕ) : ℝ) ≤ u k ∧ u k ≤ t * (((j k : ℕ) : ℝ) + 1)) :
      ‖F (fun k => t * ((j k : ℕ) : ℝ)) - F u‖ ≤ η := by
    let x (k : Fin 4) := t * ((j k : ℕ) : ℝ)
    have hxlo (k : Fin 4) : 0 ≤ x k := mul_nonneg ht.le (Nat.cast_nonneg _)
    have hxhi (k : Fin 4) : t * (((j k : ℕ) : ℝ) + 1) ≤ a := by
      rw [← htn]
      have hj : (((j k : ℕ) : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (j k).isLt
      exact mul_le_mul_of_nonneg_left hj ht.le
    have hx : x ∈ cube a := ⟨hxlo, fun k => (hu k).1.trans ((hu k).2.trans (hxhi k))⟩
    have huS : u ∈ cube a := ⟨fun k => (hxlo k).trans (hu k).1, fun k => (hu k).2.trans (hxhi k)⟩
    have hdist : dist x u ≤ t := by
      rw [dist_pi_le_iff ht.le]
      intro k
      rw [Real.dist_eq, abs_le]
      have h := hu k
      dsimp only [x]
      constructor <;> linarith only [h.1, h.2, ht]
    simpa only [dist_eq_norm, x] using (hclose x hx u huS (hdist.trans_lt hn)).le
  have hsum := riemannSumOfCellOscillation ℝ 0 a n F (fun _ => η) ha (by omega)
    (by simpa only [Pi.zero_apply, zero_add] using hint)
    (by simpa only [Pi.zero_apply, zero_add] using hosc)
  simp only [Pi.zero_apply, zero_add, smul_eq_mul] at hsum
  rw [dist_eq_norm]
  refine hsum.trans_lt ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  change t ^ 4 * (n ^ (4 : ℕ) * η) < ε
  rw [← mul_assoc, ← mul_pow, htn]
  have hval : a ^ 4 * η = ε / 2 := by dsimp only [η]; field_simp [ha.ne']
  linarith only [hval, hε]

public theorem criticalFlow_momentum_mem_cube {N : ℕ} [NeZero N] (j : TorusSite N) :
    torusMomentum j ∈ Icc 0 (fun _ => 2 * Real.pi) := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  constructor
  · intro k
    exact div_nonneg (by positivity) hN.le
  · intro k
    change 2 * Real.pi * (j k).val / N ≤ 2 * Real.pi
    exact (div_le_iff₀ hN).2 (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (ZMod.val_lt (j k)).le) (by positivity))

/-- The normalized grid averages of a fixed continuous momentum test converge. -/
public theorem criticalFlow_grid_limit {N : ℕ → ℕ} [∀ n, NeZero (N n)]
    (hN : Tendsto N atTop atTop) {F : (Fin 4 → ℝ) → ℝ}
    (hF : ContinuousOn F (Icc 0 (fun _ => 2 * Real.pi))) :
    Tendsto (fun n => (∑ j : TorusSite (N n), F (torusMomentum j)) / (N n : ℝ) ^ 4) atTop
      (𝓝 ((∫ q in Icc 0 (fun _ => 2 * Real.pi), F q) / (2 * Real.pi) ^ 4)) := by
  let a := 2 * Real.pi
  have ha : 0 < a := by dsimp only [a]; positivity
  have hh := ((grid_corners_limit ha hF).comp hN).div_const (a ^ 4)
  refine hh.congr fun n => ?_
  let e : (Fin 4 → Fin (N n)) ≃ TorusSite (N n) :=
    Equiv.piCongrRight fun _ => (ZMod.finEquiv (N n)).toEquiv
  have hv (l : ℕ) [NeZero l] (i : Fin l) : (ZMod.finEquiv l i).val = i.val := by
    cases l with
    | zero => exact Fin.elim0 i
    | succ l => rfl
  have he (j : Fin 4 → Fin (N n)) (k : Fin 4) : (e j k).val = (j k).val :=
    hv (N n) (j k)
  change ((a / (N n : ℝ)) ^ 4 * ∑ j : Fin 4 → Fin (N n),
    F (fun k => a / (N n : ℝ) * ((j k : ℕ) : ℝ))) / a ^ 4 = _
  rw [← e.sum_comp (fun j => F (torusMomentum j))]
  have harg (j : Fin 4 → Fin (N n)) :
      (fun k => a / (N n : ℝ) * ((j k : ℕ) : ℝ)) = torusMomentum (e j) := by
    funext k
    rw [torusMomentum, he, div_mul_eq_mul_div]
  simp_rw [harg]
  rw [div_pow]
  field_simp [ha.ne', Nat.cast_ne_zero.mpr (NeZero.ne (N n))]

/-- Uniformly convergent grid tests may vary with the depth. -/
public theorem criticalFlow_varying_grid_limit {N : ℕ → ℕ} [∀ n, NeZero (N n)]
    (hN : Tendsto N atTop atTop) {F : ℕ → (Fin 4 → ℝ) → ℝ} {f : (Fin 4 → ℝ) → ℝ}
    (hf : ContinuousOn f (Icc 0 (fun _ => 2 * Real.pi)))
    (hF : TendstoUniformlyOn F f atTop (Icc 0 (fun _ => 2 * Real.pi))) :
    Tendsto (fun n => (∑ j : TorusSite (N n), F n (torusMomentum j)) / (N n : ℝ) ^ 4) atTop
      (𝓝 ((∫ q in Icc 0 (fun _ => 2 * Real.pi), f q) / (2 * Real.pi) ^ 4)) := by
  let S (n : ℕ) (g : (Fin 4 → ℝ) → ℝ) :=
    (∑ j : TorusSite (N n), g (torusMomentum j)) / (N n : ℝ) ^ 4
  have hzero : Tendsto (fun n => S n (F n) - S n f) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hF (ε / 2) (by positivity)] with n hn
    dsimp only [S]
    rw [dist_zero_right, ← sub_div, ← Finset.sum_sub_distrib,
      Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ (N n : ℝ) ^ 4)]
    have hk : 0 < (N n : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr (NeZero.pos _)) _
    apply (div_lt_iff₀ hk).2
    calc
      _ ≤ ∑ j : TorusSite (N n), |F n (torusMomentum j) - f (torusMomentum j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : TorusSite (N n), ε / 2 := Finset.sum_le_sum fun j _ => by
        simpa only [Real.dist_eq, abs_sub_comm] using (hn _ (criticalFlow_momentum_mem_cube j)).le
      _ < ε * (N n : ℝ) ^ 4 := by
        have hcard : Fintype.card (TorusSite (N n)) = (N n) ^ 4 := by
          simp [TorusSite, ZMod.card]
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow, mul_comm]
        exact mul_lt_mul_of_pos_right (half_lt_self hε) hk
  have h := hzero.add (criticalFlow_grid_limit hN hf)
  simpa only [S, sub_add_cancel, zero_add] using h

/-- Approximating a sequence by convergent sequences with arbitrarily
small eventual errors gives convergence. For the singular covariance
sum the approximation error is the near-zero contribution. -/
public theorem criticalFlow_limit_of_cutoffs {E : Type*} [MetricSpace E] [CompleteSpace E]
    (x : ℕ → E)
    (h : ∀ ε > (0 : ℝ), ∃ (y : ℕ → E) (l : E),
      Tendsto y atTop (𝓝 l) ∧ ∀ᶠ n in atTop, dist (x n) (y n) < ε) :
    ∃ l : E, Tendsto x atTop (𝓝 l) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨y, l, hy, hx⟩ := h (ε / 4) (by positivity)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hx.and (Metric.tendsto_nhds.mp hy (ε / 4) (by positivity)))
  refine ⟨n₀, fun m hm n hn => ?_⟩
  have h₁ := hn₀ m hm
  have h₂ := hn₀ n hn
  calc
    _ ≤ dist (x m) (y m) + dist (y m) l + dist l (y n) + dist (y n) (x n) :=
      by linarith only [dist_triangle4 (x m) (y m) l (x n), dist_triangle l (y n) (x n)]
    _ < ε := by
      rw [dist_comm l (y n), dist_comm (y n) (x n)]
      linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

end Phi44.Proofs
