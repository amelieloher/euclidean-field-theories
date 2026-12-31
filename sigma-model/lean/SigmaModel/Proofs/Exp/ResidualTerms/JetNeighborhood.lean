module

public import SigmaModel.Proofs.Exp.ResidualTerms.JetMatrix

/-!
# Local stability of the finite jet budget (L1608–L1625)

A strictly enlarged bound on the finitely many matrix rows holds on a neighbourhood
of the expansion point. This supplies the local uniformity for the smooth series.
-/

public section

namespace SigmaModel.ResidualWalks

open Filter
open scoped Topology

variable {I J E : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem continuousAt_sum {K : Type*} (S : Finset K) (f : K → E → ℝ) (z : E)
    (hf : ∀ k ∈ S, ContinuousAt (f k) z) : ContinuousAt (fun v => ∑ k ∈ S, f k v) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : E => (0 : ℝ)) z)
  | insert k S hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private theorem jetNorm_continuousAt (r : ℕ) (f : E → ℝ) (z : E)
    (hf : ContDiffAt ℝ r f z) : ContinuousAt (fun v => Bg.jetNorm r f v) z := by
  unfold Bg.jetNorm Bg.jetNormOver
  apply continuousAt_sum
  intro k hk
  have hk' : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  exact continuousAt_const.mul ((hf.continuousAt_iteratedFDeriv (by exact_mod_cast hk')).norm)

private theorem jetMass_continuousAt (q : ℝ) (r : ℕ) (f : E → Finset I → ℝ) (z : E)
    (hf : ∀ R, ContDiffAt ℝ r (fun v => f v R) z) :
    ContinuousAt (fun v => jetMass q r v f) z := by
  unfold jetMass
  exact continuousAt_sum _ _ _ fun P _ =>
    continuousAt_const.mul (jetNorm_continuousAt r _ z (coeff_smooth r z f hf P))

theorem JetRowBound.eventually_lt_bound {q a b : ℝ} {r : ℕ} {z : E}
    {F : E → Finset I → Matrix J J ℝ} (hf : JetRowBound q r z F a)
    (hab : a < b) : ∀ᶠ v in 𝓝 z, JetRowBound q r v F b := by
  have hSmooth : ∀ᶠ v in 𝓝 z, SmoothMatrix r v F := by
    simpa only [SmoothMatrix, Filter.eventually_all] using
      (show ∀ R i j, ∀ᶠ v in 𝓝 z, ContDiffAt ℝ r (fun v => F v R i j) v from
        fun R i j => (hf.1 R i j).eventually (by simp))
  have hrow (i : J) : ContinuousAt (fun v =>
      ∑ j, jetMass q r v (fun v R => F v R i j)) z :=
    continuousAt_sum _ _ _ fun j _ => jetMass_continuousAt q r _ z (fun R => hf.1 R i j)
  have hrows : ∀ᶠ v in 𝓝 z, ∀ i, ∑ j, jetMass q r v (fun v R => F v R i j) ≤ b := by
    rw [Filter.eventually_all]
    intro i
    exact ((hrow i).eventually_lt (g := fun _ => b) continuousAt_const
      ((hf.2 i).trans_lt hab)).mono fun _ hv => hv.le
  exact hSmooth.and hrows

end SigmaModel.ResidualWalks
