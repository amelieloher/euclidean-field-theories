module

public import SigmaModel.Statements.Obs.Trace
public import SigmaModel.Proofs.Obs.TorusStep.Distance
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Tail estimates for mass-restored rows
L3491–L3495. Restoring the discarded mass at the centre leaves an error
that is a sum of discarded coefficients times differences from the centre.
-/

public section

namespace SigmaModel.SpinSource

/-- The error in discarding a finite row tail and restoring its mass at one point. -/
theorem mass_restored_tail {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : I → ℝ) (hp : Summable fun i => |p i|)
    (S : Finset I) (o : I) (f : I → E) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ i, ‖f i‖ ≤ M) :
    ‖(∑' i, p i • f i) -
      ((∑ i ∈ S, p i • f i) + ((∑' i, p i) - ∑ i ∈ S, p i) • f o)‖ ≤
      2 * M * ∑' i : {i // i ∉ S}, |p i| := by
  classical
  let q := fun i : I => p i • f i
  have hq : Summable (fun i => ‖q i‖) :=
    (hp.mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _) fun i => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)
  have hpp : Summable p := (show Summable (fun i => ‖p i‖) from by
    simpa only [Real.norm_eq_abs] using hp).of_norm
  have htail : (∑' i, p i) - ∑ i ∈ S, p i = ∑' i : {i // i ∉ S}, p i := by
    rw [← hpp.sum_add_tsum_subtype_compl S]
    ring
  have hqt : (∑' i, q i) = (∑ i ∈ S, q i) + ∑' i : {i // i ∉ S}, q i :=
    (hq.of_norm.sum_add_tsum_subtype_compl S).symm
  change ‖(∑' i, q i) - ((∑ i ∈ S, q i) +
    ((∑' i, p i) - ∑ i ∈ S, p i) • f o)‖ ≤ _
  rw [hqt, htail, add_sub_add_left_eq_sub]
  have hsub := hp.subtype (fun i => i ∉ S)
  have hnorm : ‖∑' i : {i // i ∉ S}, q i‖ ≤ M * ∑' i : {i // i ∉ S}, |p i| := by
    refine (norm_tsum_le_tsum_norm (hq.subtype _)).trans ?_
    rw [← tsum_mul_left]
    exact (hq.subtype _).tsum_le_tsum (fun i => by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hf i) (abs_nonneg _)) (hsub.mul_left M)
  have hmass : ‖(∑' i : {i // i ∉ S}, p i) • f o‖ ≤
      M * ∑' i : {i // i ∉ S}, |p i| := by
    rw [norm_smul, mul_comm]
    exact mul_le_mul (hf o) (norm_tsum_le_tsum_norm (by
      simpa only [Real.norm_eq_abs, Function.comp_def] using hsub)) (norm_nonneg _) hM
  exact (norm_sub_le _ _).trans (by linarith only [hnorm, hmass])

/-- Exponential tails of a row with an absolutely summable weighted mass bound. -/
theorem star_tail {c C R : ℝ} (hc : 0 < c) (o : Lattice) (p : Lattice → ℝ)
    (hp : StarLe c o p C) (S : Finset Lattice)
    (hS : ∀ x ∉ S, R ≤ euclNorm (x - o)) :
    Summable (fun x => |p x|) ∧
      (∑' x : {x // x ∉ S}, |p x|) ≤ C * Real.exp (-c * R) := by
  let w := fun x : Lattice =>
    (1 + euclNorm (x - o)) ^ 3 * Real.exp (c * euclNorm (x - o)) * |p x|
  have hw : ∀ x, 0 ≤ w x := fun x => by
    have hd := ObsTorus.euclNorm_nonneg (x - o)
    dsimp [w]
    positivity
  have hsum : Summable w := summable_of_sum_le hw hp
  have htotal : (∑' x, w x) ≤ C := Real.tsum_le_of_sum_le hw hp
  have hle : ∀ x, |p x| ≤ w x := by
    intro x
    have hd := ObsTorus.euclNorm_nonneg (x - o)
    have h₁ : 1 ≤ (1 + euclNorm (x - o)) ^ 3 := one_le_pow₀ (by linarith)
    have h₂ := Real.one_le_exp (mul_nonneg hc.le hd)
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_mul_of_one_le_of_one_le h₁ h₂)
  have hs := hsum.of_nonneg_of_le (fun x => abs_nonneg (p x)) hle
  refine ⟨hs, ?_⟩
  have htail (x : {x // x ∉ S}) : |p x| ≤ Real.exp (-c * R) * w x := by
    have hd := ObsTorus.euclNorm_nonneg (x.1 - o)
    have h₁ : 1 ≤ (1 + euclNorm (x.1 - o)) ^ 3 := one_le_pow₀ (by linarith)
    have h₂ : Real.exp (c * R) ≤ Real.exp (c * euclNorm (x.1 - o)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hS x x.property) hc.le)
    rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
    calc
      _ ≤ |p x| * Real.exp (c * euclNorm (x.1 - o)) :=
        mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)
      _ ≤ w x := by
        unfold w
        rw [mul_comm |p x|, mul_assoc]
        exact le_mul_of_one_le_left (by positivity) h₁
  calc
    _ ≤ ∑' x : {x // x ∉ S}, Real.exp (-c * R) * w x :=
      (hs.subtype _).tsum_le_tsum htail ((hsum.subtype _).mul_left _)
    _ = Real.exp (-c * R) * ∑' x : {x // x ∉ S}, w x := tsum_mul_left
    _ ≤ _ := by
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left ((hsum.tsum_subtype_le _ _ hw).trans htotal)
        (Real.exp_nonneg _)

end SigmaModel.SpinSource
