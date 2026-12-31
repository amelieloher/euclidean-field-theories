module

public import YMFlow.M1.Proofs.Covariance.Cauchy
public import YMFlow.M1.Proofs.Covariance.LpLim
public import YMFlow.M1.Proofs.Covariance.Combo
public import YMFlow.Lib.Misc.Misc10

/-!
# Covariance: linearity of the approximants and `L²` norms
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open MeasureTheory ProbabilityTheory YMFlow Filter
open scoped Topology ENNReal

variable {N : ℕ} {Ω : Type}

theorem gcomb_eq (Y : Ω → Field ℤ (Lie N)) (f : Link ℤ →₀ ℝ) (a : LieIdx N) (ω : Ω)
    {s : Finset (Link ℤ)} (hs : f.support ⊆ s) :
    gcomb Y f a ω = ∑ e ∈ s, f e * Lib.Misc.yc Y e a ω := by
  unfold gcomb
  refine Finset.sum_subset hs fun e _ he => ?_
  rw [Finsupp.notMem_support_iff.1 he, zero_mul]

theorem gcomb_add (Y : Ω → Field ℤ (Lie N)) (f f' : Link ℤ →₀ ℝ) (a : LieIdx N) (ω : Ω) :
    gcomb Y (f + f') a ω = gcomb Y f a ω + gcomb Y f' a ω := by
  have h1 : (f + f').support ⊆ f.support ∪ f'.support := Finsupp.support_add
  rw [gcomb_eq Y _ a ω h1, gcomb_eq Y f a ω Finset.subset_union_left,
    gcomb_eq Y f' a ω Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by rw [Finsupp.add_apply, add_mul]

theorem gcomb_smul (Y : Ω → Field ℤ (Lie N)) (c : ℝ) (f : Link ℤ →₀ ℝ) (a : LieIdx N) (ω : Ω) :
    gcomb Y (c • f) a ω = c * gcomb Y f a ω := by
  have h1 : (c • f).support ⊆ f.support := Finsupp.support_smul
  rw [gcomb_eq Y _ a ω h1]
  unfold gcomb
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by rw [Finsupp.smul_apply, smul_eq_mul, mul_assoc]

theorem gcomb_zero (Y : Ω → Field ℤ (Lie N)) (a : LieIdx N) (ω : Ω) : gcomb Y 0 a ω = 0 := by
  simp [gcomb]

theorem gcomb_sub (Y : Ω → Field ℤ (Lie N)) (f f' : Link ℤ →₀ ℝ) (a : LieIdx N) (ω : Ω) :
    gcomb Y (f - f') a ω = gcomb Y f a ω - gcomb Y f' a ω := by
  have h := gcomb_add Y f ((-1 : ℝ) • f') a ω
  have h2 := gcomb_smul Y (-1 : ℝ) f' a ω
  rw [neg_one_smul] at h h2
  rw [sub_eq_add_neg, h, h2]
  ring

theorem gcomb_single (Y : Ω → Field ℤ (Lie N)) (e : Link ℤ) (c : ℝ) (a : LieIdx N) (ω : Ω) :
    gcomb Y (Finsupp.single e c) a ω = c * Lib.Misc.yc Y e a ω := by
  classical
  rw [gcomb_eq Y _ a ω (s := {e}) (Finsupp.support_single_subset)]
  simp

theorem iter_add (g g' : Link ℤ →₀ ℝ) (n : ℕ) :
    (actF tc)^[n] (g + g') = (actF tc)^[n] g + (actF tc)^[n] g' := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, actF_add]

theorem iter_smul (c : ℝ) (g : Link ℤ →₀ ℝ) (n : ℕ) :
    (actF tc)^[n] (c • g) = c • (actF tc)^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, actF_smul]

theorem iter_zero (n : ℕ) : (actF tc)^[n] (0 : Link ℤ →₀ ℝ) = 0 := by
  have := iter_smul 0 (0 : Link ℤ →₀ ℝ) n
  simpa using this

theorem Sn_zero (n : ℕ) : Sn (0 : Link ℤ →₀ ℝ) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Sn, ih, iter_zero, smul_zero, add_zero]

theorem Sn_add (g g' : Link ℤ →₀ ℝ) (n : ℕ) : Sn (g + g') n = Sn g n + Sn g' n := by
  induction n with
  | zero => simp [Sn]
  | succ n ih =>
    simp only [Sn, ih, iter_add, smul_add]
    abel

theorem Sn_smul (c : ℝ) (g : Link ℤ →₀ ℝ) (n : ℕ) : Sn (c • g) n = c • Sn g n := by
  induction n with
  | zero => simp [Sn]
  | succ n ih =>
    simp only [Sn, ih, iter_smul, smul_add]
    rw [smul_comm c]

variable [MeasurableSpace Ω] {P : Measure Ω} in
theorem eLpNorm_toReal_sq {h : Ω → ℝ} (hh : MemLp h 2 P) :
    (eLpNorm h 2 P).toReal ^ 2 = ∫ ω, h ω ^ 2 ∂P := by
  rw [hh.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  have h0 : 0 ≤ ∫ ω, ‖h ω‖ ^ (2 : ℝ≥0∞).toReal ∂P :=
    integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _)]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp only [h2]
  have : (∫ ω, ‖h ω‖ ^ (2 : ℝ) ∂P) = ∫ ω, h ω ^ 2 ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by rw [← this]; exact h0)]
  norm_num

end YMFlow.M1.Covariance
