module

public import Phi44Eps.Proofs.S10.Calculus.Tests
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-!
# Dilated test functions (paper, proof of Lemma 10.6 (iii), lines 3626–3645)

For a unit test `q` at `a` and `0 < u ≤ 1`, bounds near a point `b` for the derivatives of `q(u ·)`, of `q(u ·) - q(u c)` and of the difference of `q(u ·)` and its Taylor polynomial of order one at `c`.
-/

noncomputable section

open scoped Topology ContDiff

namespace Phi44Eps.Proofs.KernelEvolution

open KernelNorm

/-- The number `1` if `p` holds, and `0` otherwise. -/
public def flag (p : Prop) : ℝ := open Classical in if p then 1 else 0

public theorem flag_pos {p : Prop} (h : p) : flag p = 1 := by unfold flag; exact ite_eq_left h

public theorem flag_neg {p : Prop} (h : ¬p) : flag p = 0 := by unfold flag; exact ite_eq_right h

public theorem flag_nonneg (p : Prop) : 0 ≤ flag p := by
  by_cases h : p
  · rw [flag_pos h]; exact zero_le_one
  · rw [flag_neg h]

public theorem flag_le_one (p : Prop) : flag p ≤ 1 := by
  by_cases h : p
  · rw [flag_pos h]
  · rw [flag_neg h]; exact zero_le_one

/-- The Taylor polynomial of order one of `q(u ·)` at `c`. -/
@[expose] public def taylorOne (u : ℝ) (c : Space) (q : Space → ℝ) (y : Space) : ℝ := q (u • c) + fderiv ℝ q (u • c) (u • (y - c))

public theorem contDiff_taylorOne (u : ℝ) (c : Space) (q : Space → ℝ) : ContDiff ℝ 2 (taylorOne u c q) := by
  unfold taylorOne
  fun_prop

public theorem contDiff_scaled {q : Space → ℝ} (hq : ContDiff ℝ 2 q) (u : ℝ) : ContDiff ℝ 2 fun y => q (u • y) := hq.comp (contDiff_const_smul u)

section

variable {a : Space} {q : Space → ℝ} {u : ℝ}

private theorem scaled_deriv (hq : IsUnitTest a q) (hu : 0 ≤ u) {k : ℕ} (hk : k ≤ 2) (z : Space) : ‖iteratedFDeriv ℝ k (fun y => q (u • y)) z‖ ≤ 9 * u ^ k := by
  rw [iteratedFDeriv_comp_const_smul u (hq.contDiff.of_le (by exact_mod_cast hk))]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hu k), mul_comm]
  exact mul_le_mul_of_nonneg_right (hasJet_unitTest hq (u • z) k hk) (pow_nonneg hu k)

private theorem scaled_zero (hq : IsUnitTest a q) {z : Space} (hz : 1 < ‖u • z - a‖) : (fun y => q (u • y)) =ᶠ[𝓝 z] fun _ => 0 := by
  have : ∀ᶠ y in 𝓝 z, 1 < ‖u • y - a‖ :=
    (show Continuous fun y : Space => ‖u • y - a‖ by fun_prop).continuousAt.eventually (eventually_gt_nhds hz)
  filter_upwards [this] with y hy using hq.eq_zero _ hy

private theorem far {b z : Space} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hz : ‖z - b‖ ≤ 1) (h : ¬‖u • b - a‖ ≤ 2) : 1 < ‖u • z - a‖ := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub (u • b) (u • z) a
  have h2 : ‖u • b - u • z‖ ≤ 1 := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu, norm_sub_rev]
    exact (mul_le_mul hu1 hz (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  linarith only [h1, h2, lt_of_not_ge h]

private theorem lipschitz (hq : IsUnitTest a q) (x y : Space) : |q x - q y| ≤ 9 * ‖x - y‖ := by
  have h := (convex_univ (𝕜 := ℝ) (E := Space)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := q) (C := 9)
    (fun z _ => (hq.contDiff.differentiable (by norm_num)).differentiableAt) (fun z _ => by
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
      exact hasJet_unitTest hq z 1 (by norm_num)) (Set.mem_univ y) (Set.mem_univ x)
  exact h

private theorem lipschitz_deriv (hq : IsUnitTest a q) (x y : Space) : ‖fderiv ℝ q x - fderiv ℝ q y‖ ≤ 9 * ‖x - y‖ := by
  refine (convex_univ (𝕜 := ℝ) (E := Space)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ q) (C := 9)
    (fun z _ => ((hq.contDiff.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).differentiableAt) (fun z _ => ?_) (Set.mem_univ y) (Set.mem_univ x)
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
  exact hasJet_unitTest hq z 2 le_rfl

private theorem norm_deriv_le (hq : IsUnitTest a q) (x : Space) : ‖fderiv ℝ q x‖ ≤ 9 := by
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
  exact hasJet_unitTest hq x 1 (by norm_num)

private theorem deriv_zero (hq : IsUnitTest a q) {x : Space} (h : ¬‖x - a‖ ≤ 1) : fderiv ℝ q x = 0 := by
  have h1 := scaled_zero (u := 1) hq (z := x) (by simpa using lt_of_not_ge h)
  simp only [one_smul] at h1
  rw [h1.fderiv_eq]
  simp

private theorem hasFDerivAt_taylorOne (c y : Space) : HasFDerivAt (taylorOne u c q) (u • fderiv ℝ q (u • c)) y := by
  have h1 : HasFDerivAt (fun y : Space => u • (y - c)) (u • ContinuousLinearMap.id ℝ Space) y := ((hasFDerivAt_id y).sub_const c).const_smul u
  have h2 := ((fderiv ℝ q (u • c)).hasFDerivAt.comp y h1).const_add (q (u • c))
  convert! h2 using 1
  ext v
  simp

private theorem hasFDerivAt_scaled (hq : IsUnitTest a q) (y : Space) : HasFDerivAt (fun y => q (u • y)) (u • fderiv ℝ q (u • y)) y := by
  have h1 : HasFDerivAt (fun y : Space => u • y) (u • ContinuousLinearMap.id ℝ Space) y := (hasFDerivAt_id y).const_smul u
  have h2 := ((hq.contDiff.differentiable (by norm_num)).differentiableAt (x := u • y)).hasFDerivAt.comp y h1
  convert! h2 using 1
  ext v
  simp

private theorem norm_scaled_sub (hu : 0 ≤ u) {b c z : Space} (hz : ‖z - b‖ ≤ 1) : ‖u • z - u • c‖ ≤ u * (1 + ‖b - c‖) := by
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu]
  refine mul_le_mul_of_nonneg_left ?_ hu
  linarith only [norm_sub_le_norm_sub_add_norm_sub z b c, hz]

public theorem hasJet_const (x : ℝ) (z : Space) : HasJet |x| (fun _ => x) z := by
  intro k _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [iteratedFDeriv_const_of_ne hk.ne']
    simp

/-- The function `q(u ·)` near `b`. -/
public theorem hasJet_scaled (hq : IsUnitTest a q) (hu : 0 ≤ u) (hu1 : u ≤ 1) {b z : Space} (hz : ‖z - b‖ ≤ 1) :
    HasJet (9 * flag (‖u • b - a‖ ≤ 2)) (fun y => q (u • y)) z := by
  by_cases h : ‖u • b - a‖ ≤ 2
  · rw [flag_pos h, mul_one]
    intro k hk
    exact (scaled_deriv hq hu hk z).trans (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ hu hu1))
  · rw [flag_neg h, mul_zero]
    exact HasJet.of_eventually_zero (scaled_zero hq (far hu hu1 hz h))

public theorem hasJet_value (hq : IsUnitTest a q) (c z : Space) : HasJet (flag (‖u • c - a‖ ≤ 1)) (fun _ => q (u • c)) z := by
  by_cases h : ‖u • c - a‖ ≤ 1
  · rw [flag_pos h]
    exact (hasJet_const _ z).mono (unitTest_abs_le hq _)
  · rw [flag_neg h]
    refine (hasJet_const _ z).mono ?_
    rw [hq.eq_zero _ (lt_of_not_ge h), abs_zero]

/-- The function `q(u ·) - q(u c)` near `b` (line 3632). -/
public theorem hasJet_scaled_sub (hq : IsUnitTest a q) (hu : 0 ≤ u) (hu1 : u ≤ 1) {b z : Space} (c : Space) (hz : ‖z - b‖ ≤ 1) :
    HasJet (9 * min 1 (u * (1 + ‖b - c‖)) * flag (‖u • b - a‖ ≤ 2 ∨ ‖u • c - a‖ ≤ 1)) (fun y => q (u • y) - q (u • c)) z := by
  by_cases h : ‖u • b - a‖ ≤ 2 ∨ ‖u • c - a‖ ≤ 1
  · rw [flag_pos h, mul_one]
    have hut : u ≤ min 1 (u * (1 + ‖b - c‖)) := le_min hu1 (le_mul_of_one_le_right hu (le_add_of_nonneg_right (norm_nonneg _)))
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, mul_min_of_nonneg _ _ (by norm_num)]
      refine le_min ?_ ?_
      · have h1 := abs_sub (q (u • z)) (q (u • c))
        linarith only [h1, unitTest_abs_le hq (u • z), unitTest_abs_le hq (u • c)]
      · exact (lipschitz hq _ _).trans (mul_le_mul_of_nonneg_left (norm_scaled_sub hu hz) (by norm_num))
    · have h1 : iteratedFDeriv ℝ k (fun y => q (u • y) - q (u • c)) z = iteratedFDeriv ℝ k (fun y => q (u • y)) z := by
        rw [fun_iteratedFDeriv_sub_apply ((contDiff_scaled hq.contDiff u).of_le (by exact_mod_cast hk)).contDiffAt contDiffAt_const, iteratedFDeriv_const_of_ne hk0.ne']
        simp
      rw [h1]
      refine (scaled_deriv hq hu hk z).trans (mul_le_mul_of_nonneg_left (le_trans ?_ hut) (by norm_num))
      exact pow_le_of_le_one hu hu1 hk0.ne'
  · rw [flag_neg h, mul_zero]
    push Not at h
    refine HasJet.of_eventually_zero ?_
    filter_upwards [scaled_zero hq (far hu hu1 hz (not_le.2 h.1))] with y hy
    rw [hy, hq.eq_zero _ h.2, sub_zero]

private theorem hasJet_taylorOne (hq : IsUnitTest a q) (hu : 0 ≤ u) {b z : Space} (c : Space) (hz : ‖z - b‖ ≤ 1) (ht : 1 < u * (1 + ‖b - c‖)) :
    HasJet (10 * (u * (1 + ‖b - c‖)) * flag (‖u • c - a‖ ≤ 1)) (taylorOne u c q) z := by
  by_cases h : ‖u • c - a‖ ≤ 1
  · rw [flag_pos h, mul_one]
    have hut : u ≤ u * (1 + ‖b - c‖) := le_mul_of_one_le_right hu (le_add_of_nonneg_right (norm_nonneg _))
    intro k hk
    interval_cases k
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, taylorOne, smul_sub]
      have h1 := abs_add_le (q (u • c)) (fderiv ℝ q (u • c) (u • z - u • c))
      have h2 : |fderiv ℝ q (u • c) (u • z - u • c)| ≤ 9 * (u * (1 + ‖b - c‖)) :=
        ((fderiv ℝ q (u • c)).le_opNorm _).trans (mul_le_mul (norm_deriv_le hq _) (norm_scaled_sub hu hz) (norm_nonneg _) (by norm_num))
      linarith only [h1, h2, unitTest_abs_le hq (u • c), ht]
    · rw [norm_iteratedFDeriv_one, (hasFDerivAt_taylorOne c z).fderiv, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu]
      have h1 := mul_le_mul hut (norm_deriv_le hq (u • c)) (norm_nonneg _) (hu.trans hut)
      linarith only [h1, ht]
    · have h1 : fderiv ℝ (taylorOne u c q) = fun _ => u • fderiv ℝ q (u • c) := funext fun y => (hasFDerivAt_taylorOne c y).fderiv
      rw [← norm_iteratedFDeriv_fderiv, h1, iteratedFDeriv_const_of_ne one_ne_zero, Pi.zero_apply, norm_zero]
      linarith only [ht]
  · rw [flag_neg h, mul_zero]
    refine HasJet.of_eventually_zero (Filter.Eventually.of_forall fun y => ?_)
    rw [taylorOne, hq.eq_zero _ (lt_of_not_ge h), deriv_zero hq h]
    simp

/-- The bound for the difference of `q(u ·)` and its Taylor polynomial at `c`, near `b`; here `t = u (1 + |b - c|)`. -/
public def taylorBound (u : ℝ) (a b c : Space) : ℝ := open Classical in
  if u * (1 + ‖b - c‖) ≤ 1 then 9 * (u * (1 + ‖b - c‖)) ^ 2 * flag (‖u • b - a‖ ≤ 2 ∨ ‖u • c - a‖ ≤ 1)
  else 9 * flag (‖u • b - a‖ ≤ 2) + 10 * (u * (1 + ‖b - c‖)) * flag (‖u • c - a‖ ≤ 1)

public theorem taylorBound_of_le {b c : Space} (h : u * (1 + ‖b - c‖) ≤ 1) :
    taylorBound u a b c = 9 * (u * (1 + ‖b - c‖)) ^ 2 * flag (‖u • b - a‖ ≤ 2 ∨ ‖u • c - a‖ ≤ 1) := by unfold taylorBound; exact ite_eq_left h

public theorem taylorBound_of_lt {b c : Space} (h : 1 < u * (1 + ‖b - c‖)) :
    taylorBound u a b c = 9 * flag (‖u • b - a‖ ≤ 2) + 10 * (u * (1 + ‖b - c‖)) * flag (‖u • c - a‖ ≤ 1) := by unfold taylorBound; exact ite_eq_right h.not_ge

/-- The difference of `q(u ·)` and its Taylor polynomial of order one at `c`, near `b` (lines 3640–3645). -/
public theorem hasJet_taylor (hq : IsUnitTest a q) (hu : 0 ≤ u) (hu1 : u ≤ 1) {b z : Space} (c : Space) (hz : ‖z - b‖ ≤ 1) :
    HasJet (taylorBound u a b c) (fun y => q (u • y) - taylorOne u c q y) z := by
  have hs := contDiff_scaled hq.contDiff u
  have hT := contDiff_taylorOne u c q
  rcases le_or_gt (u * (1 + ‖b - c‖)) 1 with ht | ht
  · rw [taylorBound_of_le ht]
    by_cases h : ‖u • b - a‖ ≤ 2 ∨ ‖u • c - a‖ ≤ 1
    · rw [flag_pos h, mul_one]
      have hut : u ≤ u * (1 + ‖b - c‖) := le_mul_of_one_le_right hu (le_add_of_nonneg_right (norm_nonneg _))
      have hd (y : Space) : HasFDerivAt (fun y => q (u • y) - taylorOne u c q y) (u • fderiv ℝ q (u • y) - u • fderiv ℝ q (u • c)) y :=
        (hasFDerivAt_scaled hq y).fun_sub (hasFDerivAt_taylorOne c y)
      have hd1 (y : Space) (r : ℝ) (hy : ‖u • y - u • c‖ ≤ r) : ‖u • fderiv ℝ q (u • y) - u • fderiv ℝ q (u • c)‖ ≤ u * (9 * r) := by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu]
        exact mul_le_mul_of_nonneg_left ((lipschitz_deriv hq _ _).trans (mul_le_mul_of_nonneg_left hy (by norm_num))) hu
      intro k hk
      interval_cases k
      · rw [norm_iteratedFDeriv_zero]
        have h1 := (convex_closedBall c ‖z - c‖).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (C := u * (9 * (u * (1 + ‖b - c‖))))
          (fun y _ => (hd y).hasFDerivWithinAt) (fun y hy => hd1 y _ (by
            rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu]
            refine mul_le_mul_of_nonneg_left ?_ hu
            rw [mem_closedBall_iff_norm] at hy
            linarith only [hy, norm_sub_le_norm_sub_add_norm_sub z b c, hz])) (Metric.mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.2 le_rfl : z ∈ _)
        have h0 : q (u • c) - taylorOne u c q c = 0 := by simp [taylorOne]
        rw [h0, sub_zero] at h1
        refine h1.trans ?_
        have h2 : u * ‖z - c‖ ≤ u * (1 + ‖b - c‖) := mul_le_mul_of_nonneg_left (by linarith only [norm_sub_le_norm_sub_add_norm_sub z b c, hz]) hu
        calc u * (9 * (u * (1 + ‖b - c‖))) * ‖z - c‖ = 9 * (u * (1 + ‖b - c‖)) * (u * ‖z - c‖) := by ring
          _ ≤ 9 * (u * (1 + ‖b - c‖)) * (u * (1 + ‖b - c‖)) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := by ring
      · rw [norm_iteratedFDeriv_one, (hd z).fderiv]
        refine (hd1 z _ (norm_scaled_sub hu hz)).trans ?_
        calc u * (9 * (u * (1 + ‖b - c‖))) ≤ (u * (1 + ‖b - c‖)) * (9 * (u * (1 + ‖b - c‖))) := mul_le_mul_of_nonneg_right hut (by positivity)
          _ = _ := by ring
      · have h1 : iteratedFDeriv ℝ 2 (taylorOne u c q) z = 0 := by
          have h1 : fderiv ℝ (taylorOne u c q) = fun _ => u • fderiv ℝ q (u • c) := funext fun y => (hasFDerivAt_taylorOne c y).fderiv
          rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv, h1, iteratedFDeriv_const_of_ne one_ne_zero, Pi.zero_apply, norm_zero]
        rw [fun_iteratedFDeriv_sub_apply hs.contDiffAt hT.contDiffAt, h1, sub_zero]
        exact (scaled_deriv hq hu le_rfl z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hut 2) (by norm_num))
    · rw [flag_neg h, mul_zero]
      push Not at h
      refine HasJet.of_eventually_zero ?_
      filter_upwards [scaled_zero hq (far hu hu1 hz (not_le.2 h.1))] with y hy
      rw [hy, taylorOne, hq.eq_zero _ h.2, deriv_zero hq (not_le.2 h.2)]
      simp
  · rw [taylorBound_of_lt ht]
    intro k hk
    rw [fun_iteratedFDeriv_sub_apply (hs.of_le (by exact_mod_cast hk)).contDiffAt (hT.of_le (by exact_mod_cast hk)).contDiffAt]
    exact (norm_sub_le _ _).trans (add_le_add (hasJet_scaled hq hu hu1 hz k hk) (hasJet_taylorOne hq hu c hz ht k hk))

end

end Phi44Eps.Proofs.KernelEvolution
