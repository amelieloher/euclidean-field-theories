module

public import Phi44.Proofs.P1.OU.BackwardHeatVariance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth pieces of the backward heat profile

On the interval ending at the next observation time, keep its term in
the left-hand piece. The jump and the terminal zero implement the
telescoping in paper lines 4989–4995. Each piece extends smoothly to all
times so the finite-torus Itô formula applies on the closed interval.
-/

open Filter Topology

namespace Phi44.Proofs

/-- The extension of the backward heat coefficient on interval k, with
observations indexed by their right endpoints. -/
@[expose] public noncomputable def ouHeatPiece (t : ℕ → ℝ) (K : ℕ) (a : ℝ) (c : ℕ → ℂ)
    (k : ℕ) (u : ℝ) : ℂ :=
  ∑ j ∈ (Finset.range K).filter (fun j => k ≤ j), Real.exp (-a * (t (j + 1) - u)) • c j

/-- Each piece has the required smooth extension. -/
public theorem ou_heat_piece_smooth (t : ℕ → ℝ) (K : ℕ) (a : ℝ) (c : ℕ → ℂ) (k : ℕ) :
    ContDiff ℝ ⊤ (ouHeatPiece t K a c k) := by
  unfold ouHeatPiece
  refine ContDiff.sum fun j _ => ?_
  have h : ContDiff ℝ ⊤ (fun u : ℝ => t (j + 1) - u) := contDiff_const.sub contDiff_id
  exact (((contDiff_const (c := -a)).mul h).exp).smul contDiff_const

/-- The temporal derivative of a piece has the opposite sign to the
generator on its Fourier mode. -/
public theorem ou_heat_piece_deriv (t : ℕ → ℝ) (K : ℕ) (a : ℝ) (c : ℕ → ℂ) (k : ℕ) (u : ℝ) :
    HasDerivAt (ouHeatPiece t K a c k) (a • ouHeatPiece t K a c k u) u := by
  simp only [ouHeatPiece, Finset.smul_sum]
  have h (j : ℕ) (_ : j ∈ (Finset.range K).filter (fun j => k ≤ j)) :
      HasDerivAt (fun v => Real.exp (-a * (t (j + 1) - v)) • c j)
        (a • (Real.exp (-a * (t (j + 1) - u)) • c j)) u := by
    have hh : HasDerivAt (fun v => -a * (t (j + 1) - v)) a u := by
      convert (((hasDerivAt_const u (t (j + 1))).sub (hasDerivAt_id u)).const_mul (-a)) using 1
      · funext v
        rfl
      · ring
    simpa only [smul_smul, mul_comm (Real.exp _)] using hh.exp.smul_const (c j)
  exact (HasDerivAt.sum (u := (Finset.range K).filter (fun j => k ≤ j)) h).congr_of_eventuallyEq
    (Eventually.of_forall fun v => (Finset.sum_apply v
      ((Finset.range K).filter (fun j => k ≤ j))
      (fun j u => Real.exp (-a * (t (j + 1) - u)) • c j)).symm)

/-- The jump at the right endpoint adds the observation at that time. -/
public theorem ou_heat_piece_jump (t : ℕ → ℝ) {k K : ℕ} (hk : k < K) (a : ℝ) (c : ℕ → ℂ) :
    ouHeatPiece t K a c k (t (k + 1)) - ouHeatPiece t K a c (k + 1) (t (k + 1)) = c k := by
  classical
  have he : (Finset.range K).filter (fun j => k ≤ j) =
      insert k ((Finset.range K).filter fun j => k + 1 ≤ j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    omega
  unfold ouHeatPiece
  rw [he, Finset.sum_insert (by simp)]
  simp

/-- The piece after the last observation is the zero function. -/
public theorem ou_heat_piece_terminal (t : ℕ → ℝ) (K : ℕ) (a : ℝ) (c : ℕ → ℂ) (u : ℝ) :
    ouHeatPiece t K a c K u = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  exact False.elim (Nat.not_lt_of_ge (Finset.mem_filter.mp hj).2
    (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))

/-- Between observations every active mode factor has modulus at most
one, uniformly in the piece and in time. -/
public theorem ou_heat_piece_norm_le (t : ℕ → ℝ) (ht : Monotone t) (K : ℕ)
    {a : ℝ} (ha : 0 ≤ a) (c : ℕ → ℂ) (k : ℕ) {u : ℝ} (hu : u ≤ t (k + 1)) :
    ‖ouHeatPiece t K a c k u‖ ≤ ∑ j ∈ Finset.range K, ‖c j‖ := by
  unfold ouHeatPiece
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _)))
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
    (sub_nonneg.mpr (hu.trans (ht (Nat.succ_le_succ (Finset.mem_filter.mp hj).2))))

end Phi44.Proofs
