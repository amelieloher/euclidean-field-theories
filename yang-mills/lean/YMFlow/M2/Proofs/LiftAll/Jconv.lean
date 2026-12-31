module

public import YMFlow.M1.Defs.GaussStep
public import YMFlow.Paper.Defs.S6
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import YMFlow.Lib.Critical.Critical11

/-!
# LiftAll: `J_{m,j} → J_∞^j` entrywise

From `J_n → J_∞` entrywise with the uniform decay `|J_n(g,f)| ≤ C' e^{-c'|g - bf|}` and a uniform bound
of `J_{m,j}`, the sums `J_{m,j+1}(e,f) = Σ_g J_{m,j}(e,g) J_{m+j}(g,f)` converge by dominated convergence
(Mathlib `tendsto_tsum_of_dominated_convergence`). The summability of `e ↦ exp(-a|e - y|)` is copied
from M1 `Proofs/Lift/Lat.lean` (not imported).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.LiftAll

open YMFlow Filter Topology

/-- **`J_{m,j} → J_∞^j`** entrywise as `m → ∞`. -/
theorem jmulti_tendsto (p : BlockParams) (Kinf : Kern) {c' C' : ℝ} (hc' : 0 < c')
    (hJ : ∀ e f, Tendsto (fun n => Jseq p n e f) atTop (𝓝 (Jinf p Kinf e f)))
    (hJb : ∀ n (g f : Link ℤ), |Jseq p n g f| ≤
      C' * Real.exp (-(c' * (pdist g.1 (coarseZ p.b f.1) : ℝ))))
    (hM : ∀ j, ∃ D, 0 ≤ D ∧ ∀ m e g, |Jmulti p m j e g| ≤ D) :
    ∀ j e f, Tendsto (fun m => Jmulti p m j e f) atTop (𝓝 (Jinfj p Kinf j e f)) := by
  intro j
  induction j with
  | zero => intro e f; exact tendsto_const_nhds
  | succ j ih =>
    intro e f
    obtain ⟨D, hD0, hD⟩ := hM j
    change Tendsto (fun m => ∑' g, Jmulti p m j e g * Jseq p (m + j) g f) atTop
      (𝓝 (∑' g, Jinfj p Kinf j e g * Jinf p Kinf g f))
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun g => D * (C' * Real.exp (-(c' * (pdist g.1 (coarseZ p.b f.1) : ℝ)))))
      (((Lib.Critical.summable_exp_link hc' _).mul_left C').mul_left D) (fun g => ?_) ?_
    · exact (ih e g).mul ((hJ g f).comp (tendsto_add_atTop_nat j))
    · refine Eventually.of_forall fun m g => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hD m e g) (hJb _ g f) (abs_nonneg _) hD0

/-- Convergence from a rate. -/
theorem tendsto_of_rate {u : ℕ → ℝ} {v a : ℝ} {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ n, |u n - v| ≤ a * r n) : Tendsto u atTop (𝓝 v) := by
  have h0 : Tendsto (fun n => a * r n) atTop (𝓝 0) := by simpa using hr.const_mul a
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact h n) h0

end YMFlow.M2.Proofs.LiftAll
