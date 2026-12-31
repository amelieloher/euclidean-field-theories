module

public import Phi44.Statements.S7.GaussianReference
public import Phi44.Defs.S7.ReferenceLaw
public import Phi44.Proofs.S7.RefZ4Limit.Geometry
import all Phi44.Proofs.S7.RefZ4Limit.Geometry
import Phi44.Proofs.S7.Ref.TorusDistance
import Phi44.Proofs.S7.RefZ4Limit.Kernels
import Phi44.Proofs.S9.Flow.ProfileLimit
import Phi44.Proofs.S9.Flow.LiftedSums

/-!
# Entrywise limit of the mass derivative of the precision

The exact derivative formula in Proposition 7.1 is a contraction of
two conditional-mean kernels. Uniform exponential decay justifies
passing to the limit in the contraction (paper lines 2934 and 2952).
-/

open Filter Set
open scoped Matrix Topology

namespace Phi44.Proofs

private theorem reduce_sub (N : ℕ) (x y : Site) :
    refZ4Reduce N (x - y) = refZ4Reduce N x - refZ4Reduce N y :=
  by
    funext i
    simp only [refZ4Reduce, Pi.sub_apply, Int.cast_sub (x i) (y i)]

private theorem reduce_add (N : ℕ) (x y : Site) :
    refZ4Reduce N (x + y) = refZ4Reduce N x + refZ4Reduce N y :=
  by
    funext i
    simp only [refZ4Reduce, Pi.add_apply, Int.cast_add (x i) (y i)]

private theorem reduce_lift {N : ℕ} [NeZero N] (x : TorusSite N) :
    refZ4Reduce N (torusLift x) = x :=
  by
    funext i
    rw [refZ4Reduce, torusLift, ZMod.coe_valMinAbs]

private theorem dist_lift {N : ℕ} [NeZero N] (x y : TorusSite N) :
    torusDist x y = siteNorm (torusLift (x - y)) := by
  unfold torusDist siteNorm
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [cdist_eq_valMinAbs]
  change ((x i - y i).valMinAbs.natAbs : ℝ) ^ 2 = ((x i - y i).valMinAbs : ℝ) ^ 2
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- At fixed level the mass derivative of the precision converges
entrywise along the varying reference parameters. -/
public theorem criticalFlow_massDerivativeEntries_limit {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b)
    (hRef : GaussianReference.Stmt) (m : ℕ)
    {N : ℕ → ℕ} [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop) (hEven : ∀ n, Even (N n))
    {ν t : ℕ → ℝ} {ν₀ : ℝ} (hν : ∀ n, ν n ∈ Icc (1 / 2 : ℝ) 2)
    (hνlim : Tendsto ν atTop (𝓝 ν₀)) (ht : ∀ n, t n ∈ Ioc (0 : ℝ) 1)
    (htlim : Tendsto t atTop (𝓝 0)) (x y : Site) :
    ∃ l : ℝ, Tendsto (fun n => refInvDerivT b m (N n) (ν n) (t n)
      (refZ4Reduce _ x) (refZ4Reduce _ y)) atTop (𝓝 l) := by
  let S := b ^ (m - 0)
  let P (n : ℕ) := S * N n
  let : ∀ n, NeZero (P n) := fun _ => ⟨Nat.mul_ne_zero (pow_ne_zero _ (NeZero.ne b)) (NeZero.ne _)⟩
  have hP : Tendsto P atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) hN
    change N n ≤ S * N n
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (pow_ne_zero _ (NeZero.ne b)))
  let J (n : ℕ) := condMean b 0 m (N n) (ν n) (t n)
  let u := (S : ℤ) • x
  let L (n : ℕ) (a : TorusSite (P n)) := torusLift (a - refZ4Reduce _ u) + u
  let R (n : ℕ) := refZ4Reduce (P n)
  have hl (n : ℕ) : Function.LeftInverse (R n) (L n) := by
    intro a
    change refZ4Reduce _ (torusLift (a - refZ4Reduce _ u) + u) = a
    rw [reduce_add, reduce_lift, sub_add_cancel]
  have hr (z : Site) : ∀ᶠ n in atTop, L n (R n z) = z := by
    filter_upwards [refZ4_eventually_coord (z - u) hP] with n hn
    change torusLift (refZ4Reduce _ z - refZ4Reduce _ u) + u = z
    rw [← reduce_sub, refZ4_torusLift_reduce _ hn, sub_add_cancel]
  let F (n : ℕ) (a : TorusSite (P n)) :=
    J n a (refZ4Reduce _ x) * J n a (refZ4Reduce _ y)
  let f (z : Site) := condMeanZ4 b 0 m ν₀ 0 z x * condMeanZ4 b 0 m ν₀ 0 z y
  have hF (z : Site) : Tendsto (fun n => F n (R n z)) atTop (𝓝 (f z)) :=
    (criticalFlow_condMean_limit hb ho hRef m hN hEven hν hνlim ht htlim z x).mul
      (criticalFlow_condMean_limit hb ho hRef m hN hEven hν hνlim ht htlim z y)
  obtain ⟨c, hc, C, hC, hRef⟩ := hRef
  let a := c / (S : ℝ)
  let M := C * (S : ℝ)⁻¹
  have ha : 0 < a := div_pos hc (by positivity)
  have hM : 0 ≤ M := by positivity
  let B (z : Site) := M ^ 2 * Real.exp (-a * siteNorm (z - u))
  have hB : Summable B := (refZ4_exp_summable ha u).mul_left _
  have hB0 (z : Site) : 0 ≤ B z := by unfold B; positivity
  have hBounds (n : ℕ) (z : TorusSite (P n)) (w : Site) :
      |J n z (refZ4Reduce _ w)| ≤ M * Real.exp (-a * torusDist z (refZ4Reduce _ ((S : ℤ) • w))) := by
    have hh := ((hRef b hb ho).1 (N n) (hEven n) m (ν n) (hν n) (t n) (ht n)).2.2.2.2.2.2.1
      0 (Nat.zero_le m) z (refZ4Reduce (N n) w)
    have hsum : |J n z (refZ4Reduce (N n) w)| ≤
        |J n z (refZ4Reduce (N n) w)| +
        |deriv (fun v => condMean b 0 m (N n) v (t n) z (refZ4Reduce (N n) w)) (ν n)| +
        (b : ℝ) ^ (m - 0) * ∑ k, |J n (z + unitSite k) (refZ4Reduce (N n) w) -
          J n z (refZ4Reduce (N n) w)| :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
    rw [refZ4_scaleSite_reduce] at hh
    have hExp : -a * torusDist z (refZ4Reduce _ ((S : ℤ) • w)) =
        -c * torusDist z (refZ4Reduce (P n) ((S : ℤ) • w)) / (b : ℝ) ^ (m - 0) := by
      dsimp only [a, S]
      rw [Nat.cast_pow]
      ring
    rw [hExp]
    simpa only [M, J, S, Nat.cast_pow] using hsum.trans hh
  have hFM (n : ℕ) (z : TorusSite (P n)) : ‖F n z‖ ≤ B (L n z) := by
    have hL : L n z - u = torusLift (z - refZ4Reduce _ u) := add_sub_cancel_right _ _
    have hx := hBounds n z x
    have hy := hBounds n z y
    have hy₀ : |J n z (refZ4Reduce _ y)| ≤ M :=
      hy.trans (mul_le_of_le_one_right hM
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
          (Real.sqrt_nonneg _))))
    rw [Real.norm_eq_abs]
    change |J n z (refZ4Reduce _ x) * J n z (refZ4Reduce _ y)| ≤ _
    rw [abs_mul]
    refine (mul_le_mul hx hy₀ (abs_nonneg _) (by positivity)).trans_eq ?_
    change M * Real.exp (-a * torusDist z (refZ4Reduce _ u)) * M = _
    dsimp only [B]
    rw [hL, dist_lift]
    ring
  have hs := (criticalFlow_sum_over_lifts L R hl hr hF hB hB0 (.of_forall hFM)).2
  refine ⟨_, (hs.const_mul (((b : ℝ) ^ m) ^ 2)⁻¹).congr fun n => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hD, _⟩ :=
    (hRef b hb ho).1 (N n) (hEven n) m (ν n) (hν n) (t n) (ht n)
  rw [refInvDerivT, Matrix.of_apply, (hD _ _).deriv, Matrix.mul_apply]
  rfl

end Phi44.Proofs
