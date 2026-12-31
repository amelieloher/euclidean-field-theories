module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import SigmaModel.Proofs.Loc.ActionDerivative.Jets
public import SigmaModel.Proofs.Obs.Jets.JetCalculus
public import SigmaModel.Statements.Lift.GaussianBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
These conversions relate the pointwise, factorially weighted, geometric and
domain-wise jet bounds and their changes under scalar rescaling (L1074–L1079, L3958–L3979).
Use `ObsJets.norm_iterated_le_jet` for an individual derivative of a factorial jet;
the reverse domain conversion requires smoothness at the ambient evaluation point.
-/

public section

namespace SigmaModel.Tools

open Set Filter LiftFlatScore LocDerivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise jets on a set give the corresponding domain-wise bound. -/
theorem jetAt_to_liftJetLe {r : ℕ} {S : Set E} {A : ℝ} {f : E → F}
    (h : ∀ x ∈ S, JetAt r f x A) : LiftJetLe r S A f :=
  ⟨fun x hx => (h x hx).smooth.contDiffWithinAt, fun j hj x hx => (h x hx).norm_le j hj⟩

/-- Recover a pointwise jet at any point where ambient smoothness is known. -/
theorem jetAt_of_liftJetLe_at {r : ℕ} {S : Set E} {A : ℝ} {f : E → F} {x : E}
    (h : LiftJetLe r S A f) (hx : x ∈ S) (hf : ContDiffAt ℝ r f x) :
    JetAt r f x A :=
  ⟨hf, fun j hj => h.2 j hj x hx⟩

/-- A domain-wise jet gives an ambient jet at any interior point. -/
theorem jetAt_of_liftJetLe {r : ℕ} {S : Set E} {A : ℝ} {f : E → F} {x : E}
    (h : LiftJetLe r S A f) (hx : S ∈ nhds x) :
    JetAt r f x A :=
  jetAt_of_liftJetLe_at h (mem_of_mem_nhds hx) (h.1.contDiffAt hx)

/-- The factorially weighted norm costs at most e times the common pointwise bound. -/
theorem jetAt_jetNorm_le {r : ℕ} {f : E → F} {x : E} {A : ℝ} (h : JetAt r f x A) :
    Bg.jetNorm r f x ≤ Real.exp 1 * A := by
  change ∑ j ∈ Finset.range (r + 1), (j.factorial : ℝ)⁻¹ *
    ‖iteratedFDeriv ℝ j f x‖ ≤ _
  calc
    _ ≤ ∑ j ∈ Finset.range (r + 1), (j.factorial : ℝ)⁻¹ * A :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
        (h.norm_le j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (by positivity)
    _ = (∑ j ∈ Finset.range (r + 1), (j.factorial : ℝ)⁻¹) * A := by
      rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by simpa only [one_pow, one_div] using Real.sum_le_exp_of_nonneg zero_le_one (r + 1))
      h.nonneg

/-- A factorially weighted norm controls every derivative by r factorial times that norm. -/
theorem jetAt_of_jetNorm {r : ℕ} {f : E → F} {x : E} (hf : ContDiffAt ℝ r f x) :
    JetAt r f x (r.factorial * Bg.jetNorm r f x) := by
  refine ⟨hf, fun j hj => (ObsJets.norm_iterated_le_jet hj f x).trans ?_⟩
  have hn : 0 ≤ Bg.jetNorm r f x := by
    unfold Bg.jetNorm Bg.jetNormOver
    positivity
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hn

end SigmaModel.Tools
