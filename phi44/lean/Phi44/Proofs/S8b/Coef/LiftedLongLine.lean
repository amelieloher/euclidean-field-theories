module

public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Proofs.S8b.Coef.ShortestLift
import Phi44.Proofs.S8b.Coef.MassComparison
import Phi44.Proofs.S7.RefZ4Limit.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Long covariance lines at arbitrary lattice lifts

The scheduled comparison `e.longline` applies to the shortest
representative. For any other representative, the distance is at least half
the torus side, so its linear distance allowance absorbs the bounded lattice
covariances (paper lines 2164–2166).
-/

open Filter

namespace Phi44.Proofs

private theorem coef_lift_small (N : ℕ) [NeZero N] (x : Site) (hx : ∀ i, 2 * |x i| < N) :
    torusLift (coef_reduce N x) = x := by
  funext i
  exact (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, by
    have h := hx i
    have hh := abs_le.mp (le_of_lt (show |x i| < (N : ℤ) - |x i| by omega))
    have h₁ := neg_abs_le (x i)
    have h₂ := le_abs_self (x i)
    constructor <;> omega⟩

private theorem coef_cdist_zero (N : ℕ) [NeZero N] (x : ZMod N) :
    cdist 0 x = x.valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cdist, sub_zero, zero_sub, min_comm, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · rfl

private theorem coef_torusDist_lift (N : ℕ) [NeZero N] (x : TorusSite N) :
    torusDist 0 x = siteNorm (torusLift x) := by
  unfold torusDist siteNorm
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.zero_apply, coef_cdist_zero, torusLift, Nat.cast_natAbs, Int.cast_abs, sq_abs]

private theorem coef_torusLift_le_norm (N : ℕ) [NeZero N] (x : Site) :
    siteNorm (torusLift (coef_reduce N x)) ≤ siteNorm x := by
  unfold siteNorm
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  let a := coef_reduce N x i
  have hn : a.valMinAbs.natAbs ≤ (x i).natAbs :=
    ZMod.natAbs_min_of_le_div_two N _ _ (by rw [ZMod.coe_valMinAbs]; rfl) (ZMod.natAbs_valMinAbs_le _)
  have he : |(a.valMinAbs : ℝ)| ≤ |(x i : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast hn
  change ((a.valMinAbs : ℝ)) ^ 2 ≤ _
  rw [← sq_abs (a.valMinAbs : ℝ), ← sq_abs (x i : ℝ)]
  exact pow_le_pow_left₀ (abs_nonneg _) he _

/-- At positive mass the torus reference covariance depends only on the
difference of its sites. This follows directly by reindexing the
periodization of the reference convolution. -/
public theorem coef_refCov_difference (hv : ReferenceZ4.limit.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b) (ho : Odd b) (hN : Even N)
    (m : ℕ) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (x y : TorusSite N) :
    refCov b m N ν t x y = refCov b m N ν t 0 (y - x) := by
  have hs := ((hv b hb ho m ν hν).2.1 N hN t ht).1
  have h (i : Fin 4) : (N : ℤ) ∣ torusLift x i - torusLift y i + torusLift (y - x) i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_sub]
    simp only [torusLift, ZMod.coe_valMinAbs, Pi.sub_apply, sub_add_sub_cancel, sub_self]
  choose v hv using h
  have he : torusLift x - torusLift y = -torusLift (y - x) + (N : ℤ) • v := by
    funext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [hv i]
  have hz : torusLift (0 : TorusSite N) = 0 := by funext i; simp [torusLift]
  have hh := hs x y
  rw [he] at hh
  have h0 := hs 0 (y - x)
  rw [hz, zero_sub] at h0
  refine hh.unique ?_
  refine ((Equiv.addLeft v).hasSum_iff.mpr h0).congr_fun fun w => ?_
  simp only [Equiv.coe_addLeft, Function.comp_apply, smul_add, add_assoc]

/-- At the scheduled mass, comparison to the massless long line is valid
at arbitrary pairs of lattice sites with a linear separation allowance. -/
public theorem coef_scheduled_longline_lifted (h : ReferenceSymbols.Stmt)
    (hv : ReferenceZ4.limit.Stmt) (hg : GaussianReference.onZ4.Stmt)
    (b : ℕ) [NeZero b] :
    ∃ C > (0 : ℝ), ∀ (Q M : ℕ) [NeZero Q] {θ : ℝ}, IsDepthRatio b θ Q → θ ≤ 1 →
      ∀ (s : Stop b θ M) (m : ℕ), m ≤ s.n → ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
      let N := levelSide Q b M m
      ∀ x y : Site,
        |refCov b m N ν (s.sched m) (coef_reduce N x) (coef_reduce N y) -
          refCovKernelZ4 b m ν 0 (y - x)| ≤ C * (1 + siteNorm (y - x)) *
            ((b : ℝ) ^ m / (b : ℝ) ^ s.n) := by
  obtain ⟨A, hA, hline⟩ := coef_scheduled_longline h b
  obtain ⟨_, _, B, hB, hG⟩ := hg
  refine ⟨A + 4 * B, by positivity, ?_⟩
  intro Q M _ θ hQ hθ s m hm ν hν N x y
  let z := y - x
  let r := (b : ℝ) ^ m / (b : ℝ) ^ s.n
  have hN : Even N := hQ.2.2.1.mul_right _
  have hb₀ : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  have hr : 0 < r := by dsimp [r]; positivity
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos b)
  have ht : s.sched m ∈ Set.Ioc (0 : ℝ) 1 := ⟨s.sched_pos m, (mul_le_of_le_one_right s.θ'_pos.le
    (zpow_le_one_of_nonpos₀ hb₁ (by omega))).trans (s.upper.trans hθ)⟩
  have hNexp : 1 ≤ (N : ℝ) * r := by
    have hsplit : M - m = (M - s.n) + (s.n - m) := by have := s.n_le; omega
    have hsplit' : s.n = (s.n - m) + m := by omega
    have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ.2.1
    change 1 ≤ (↑(levelSide Q b M m) : ℝ) * ((b : ℝ) ^ m / (b : ℝ) ^ s.n)
    simp only [levelSide, Nat.cast_mul, Nat.cast_pow]
    rw [hsplit, pow_add]
    conv_rhs => rw [hsplit', pow_add]
    calc
      1 ≤ (Q : ℝ) * (b : ℝ) ^ (M - s.n) := one_le_mul_of_one_le_of_one_le hQ1 (one_le_pow₀ hb₁)
      _ = _ := by field_simp; simp only [hsplit'.symm]
  have hred : coef_reduce N y - coef_reduce N x = coef_reduce N z := by
    funext i
    simp [coef_reduce, z]
  rw [coef_refCov_difference hv s.three_le_b s.odd_b hN m hν ht, hred]
  have hinteg := (hG b s.three_le_b s.odd_b m ν hν 0 ⟨le_rfl, zero_le_one⟩).1.1
  have hh := hline Q M hQ hθ s m hm ν hν (coef_reduce N z)
  rw [coef_torusDist_lift, refCovZ4_eq b m ν _ s.three_le_b s.odd_b hν hinteg] at hh
  have hnorm := coef_torusLift_le_norm N z
  have hcore : |refCov b m N ν (s.sched m) 0 (coef_reduce N z) -
      refCovKernelZ4 b m ν 0 (torusLift (coef_reduce N z))| ≤ A * (1 + siteNorm z) * r := by
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right hnorm _) hA.le) hr.le)
  have htail : |refCovKernelZ4 b m ν 0 (torusLift (coef_reduce N z)) - refCovKernelZ4 b m ν 0 z| ≤
      4 * B * (1 + siteNorm z) * r := by
    by_cases hz : ∀ i, 2 * |z i| < N
    · rw [coef_lift_small N z hz, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (add_nonneg zero_le_one (Real.sqrt_nonneg _))) hr.le
    · obtain ⟨i, hi⟩ := not_forall.mp hz
      have hh : (N : ℝ) ≤ 2 * |(z i : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast (le_of_not_gt hi)
      have hr₂ : 1 ≤ 2 * siteNorm z * r := hNexp.trans (mul_le_mul_of_nonneg_right
        (hh.trans (mul_le_mul_of_nonneg_left (refZ4_abs_le_siteNorm z i) (by norm_num))) hr.le)
      have hbnd u : |refCovKernelZ4 b m ν 0 u| ≤ B :=
        ((hG b s.three_le_b s.odd_b m ν hν 0 ⟨le_rfl, zero_le_one⟩).2.2.2.2.2.2.2.1 u).trans
          (div_le_self hB.le (one_le_pow₀ (le_add_of_nonneg_right (Real.sqrt_nonneg _))))
      refine (abs_sub _ _).trans ((add_le_add (hbnd _) (hbnd _)).trans ?_)
      nlinarith only [mul_le_mul_of_nonneg_left hr₂ (show 0 ≤ 2 * B by positivity), mul_nonneg hB.le hr.le]
  exact ((abs_sub_le _ _ _).trans (add_le_add hcore htail)).trans_eq (by ring)

end Phi44.Proofs
