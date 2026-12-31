module

public import SigmaModel.Proofs.Step.LowExpansion.JointTaylor
import all SigmaModel.Proofs.Step.LowExpansion.JointTaylor
import Mathlib.Analysis.Calculus.Taylor

/-!
# A Taylor expansion along a moving parameter, L2234–L2236

Joint smoothness gives a uniform time Taylor remainder in a
neighbourhood of the origin, including along the diagonal.
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical Filter Asymptotics Set LowExpansionAux LiftFlatScore
open scoped Topology

private theorem time_partial_continuous {H : ℝ → ℝ → ℝ} {r : ℕ}
    (h : ContDiffAt ℝ r (Function.uncurry H) (0,0)) :
    ContinuousAt (timeDerivative r (Function.uncurry H)) (0,0) := by
  let B := ∑ k ∈ Finset.range (r+1), ‖iteratedFDeriv ℝ k (Function.uncurry H) (0,0)‖
  have hJ : LiftFlatScore.JetAt (r+0) (Function.uncurry H) (0,0) B := by
    refine ⟨by simpa using h,?_⟩
    intro k hk
    exact Finset.single_le_sum
      (f := fun k => ‖iteratedFDeriv ℝ k (Function.uncurry H) (0,0)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
  exact (timeDerivative_jet (p := r) (r := 0) hJ).smooth.continuousAt

private theorem rectangle_point {δ g t : ℝ} (hg : |g| < δ) (ht : t ∈ uIcc 0 g) :
    (t,g) ∈ Metric.ball ((0,0) : ℝ × ℝ) δ := by
  have htg : |t| ≤ |g| := by
    rcases le_total 0 g with h | h
    · rw [uIcc_of_le h] at ht
      rw [abs_of_nonneg ht.1, abs_of_nonneg h]
      exact ht.2
    · rw [uIcc_of_ge h] at ht
      rw [abs_of_nonpos ht.2, abs_of_nonpos h]
      linarith [ht.1]
  change dist (t,g) (0 : ℝ × ℝ) < δ
  rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff]
  exact ⟨htg.trans_lt hg,hg⟩

/-- The time Taylor polynomial, with its coefficients evaluated at the
moving second parameter, agrees with the diagonal to one higher order. -/
theorem diagonal_taylor_remainder {H : ℝ → ℝ → ℝ} {r : ℕ}
    (h : ContDiffAt ℝ (r+1) (Function.uncurry H) (0,0)) :
    (fun g => H g g - ∑ k ∈ Finset.range (r+1),
      (g^k/(k.factorial : ℝ))*iteratedDeriv k (fun t => H t g) 0) =O[𝓝 0]
      (fun g : ℝ => g^(r+1)) := by
  let F := timeDerivative (r+1) (Function.uncurry H)
  let C := ‖F (0,0)‖+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hnear := h.eventually (by exact_mod_cast ENat.natCast_ne_top (r+1))
  have hcont : ContinuousAt F (0,0) := time_partial_continuous (by exact_mod_cast h)
  have hb : ∀ᶠ z in 𝓝 (0,0), ‖F z‖ ≤ C :=
    (hcont.norm.eventually_lt_const (by dsimp [C]; linarith)).mono fun _ hz => hz.le
  have hU : {z : ℝ × ℝ | ContDiffAt ℝ (r+1) (Function.uncurry H) z ∧ ‖F z‖ ≤ C} ∈
      𝓝 (0,0) := hnear.and hb
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hU
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with g hg
  have hg' : |g| < δ := by simpa [Real.dist_eq] using hg
  by_cases hzero : g = 0
  · subst g
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k hk hne
      simp [zero_pow hne]
    · simp
  · let f : ℝ → ℝ := fun t => H t g
    have hf (t : ℝ) (ht : t ∈ uIcc 0 g) : ContDiffAt ℝ (r+1) f t :=
      ((hball (rectangle_point hg' ht)).1).comp t (contDiffAt_id.prodMk contDiffAt_const)
    have hfOn : ContDiffOn ℝ (r+1) f (uIcc 0 g) := fun t ht => (hf t ht).contDiffWithinAt
    obtain ⟨t,ht,hr⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (n := r) (f := f) (Ne.symm hzero) hfOn
    have h' : t ∈ uIcc 0 g := uIoo_subset_uIcc_self ht
    have htF : iteratedDeriv (r+1) f t = F (t,g) :=
      (timeDerivative_eq (F := H) (p := r+1) ((hball (rectangle_point hg' h')).1)).symm
    have hcoeff (k : ℕ) (hk : k ≤ r) :
        iteratedDerivWithin k f (uIcc 0 g) 0 = iteratedDeriv k f 0 :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (Ne.symm hzero))
        ((hf 0 left_mem_uIcc).of_le (by exact_mod_cast hk.trans (Nat.le_succ r))) left_mem_uIcc
    have hpoly : taylorWithinEval f r (uIcc 0 g) 0 g =
        ∑ k ∈ Finset.range (r+1), (g^k/(k.factorial : ℝ))*iteratedDeriv k f 0 := by
      rw [taylor_within_apply]
      simp only [sub_zero,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro k hk
      rw [hcoeff k (by have := Finset.mem_range.mp hk; omega)]
      ring
    rw [hpoly,htF,sub_zero] at hr
    change ‖f g - ∑ k ∈ Finset.range (r+1), (g^k/(k.factorial : ℝ))*iteratedDeriv k f 0‖ ≤
      C*‖g^(r+1)‖
    simp only [hr,norm_div,norm_mul,norm_pow,Real.norm_eq_abs,Nat.abs_cast]
    exact (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos (r+1))).trans
      (mul_le_mul_of_nonneg_right ((hball (rectangle_point hg' h')).2) (by positivity))

end SigmaModel.DriftTorusMatch
