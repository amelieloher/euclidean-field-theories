module

public import Phi44Eps.Statements.S20.DerivativeStatements
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Difference quotients

Three facts about real functions: a bound for the steps of a function gives a bound for its derivative in a direction (`lineDeriv_le_of_step`), the same for the second derivative (`lineDeriv_two_le_of_step`), and the bounds for the first and
the second difference of a cube (`cube_step_one`, `cube_step_two`). They replace the derivatives under the mean over the paths in the proof of e.lower.dpsibar (`paper/phi44eps.tex`, line 9268).
-/

public section

open Filter Set
open scoped Topology

namespace Phi44Eps.Proofs.CoarseDeriv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem lineDeriv_le_of_step {G : V → ℝ} {k e : V} (hG : DifferentiableAt ℝ G k) {M Q : ℝ} (h : ∀ s ∈ Ioc (0 : ℝ) 1, |G (k + s • e) - G k| ≤ s * M + s ^ 2 * Q) : |lineDeriv ℝ G k e| ≤ M := by
  have h1 : HasLineDerivAt ℝ G (lineDeriv ℝ G k e) k e := (hG.lineDifferentiableAt).hasLineDerivAt
  have h2 : Tendsto (fun s : ℝ => |s⁻¹ • (G (k + s • e) - G k)|) (𝓝[>] 0) (𝓝 |lineDeriv ℝ G k e|) :=
    (continuous_abs.tendsto _).comp h1.tendsto_slope_zero_right
  have h3 : Tendsto (fun s : ℝ => M + s * Q) (𝓝[>] 0) (𝓝 M) := by
    have h4 : Continuous fun s : ℝ => M + s * Q := by fun_prop
    have h5 := (h4.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [zero_mul, add_zero] at h5
  refine le_of_tendsto_of_tendsto h2 h3 ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with s hs
  rw [smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hs.1), inv_mul_le_iff₀ hs.1]
  exact (h s hs).trans_eq (by ring)

theorem lineDeriv_two_le_of_step {G : V → ℝ} (hG : ContDiff ℝ 2 G) {k e e' : V} {M Q : ℝ}
    (h : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ s' ∈ Ioc (0 : ℝ) 1, |(G (k + s • e + s' • e') - G (k + s • e)) - (G (k + s' • e') - G k)| ≤ s * s' * M + s * s' * (s + s') * Q) :
    |lineDeriv ℝ (fun k' => lineDeriv ℝ G k' e') k e| ≤ M := by
  have hd : Differentiable ℝ G := hG.differentiable two_ne_zero
  have h1 : (fun k' => lineDeriv ℝ G k' e') = fun k' => fderiv ℝ G k' e' := funext fun k' => (hd k').lineDeriv_eq_fderiv
  have h2 : ContDiff ℝ 1 fun k' => fderiv ℝ G k' e' := (hG.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have h3 : DifferentiableAt ℝ (fun k' => lineDeriv ℝ G k' e') k := h1 ▸ h2.differentiable one_ne_zero k
  refine lineDeriv_le_of_step (Q := Q) h3 fun s hs => ?_
  have h4 : DifferentiableAt ℝ (fun k' => G (k' + s • e) - G k') k := ((hd _).comp k (differentiableAt_id.add_const _)).sub (hd k)
  have h5 : lineDeriv ℝ (fun k' => G (k' + s • e) - G k') k e' = lineDeriv ℝ G (k + s • e) e' - lineDeriv ℝ G k e' := by
    have h6 : HasLineDerivAt ℝ (fun k' => G (k' + s • e)) (lineDeriv ℝ G (k + s • e) e') k e' := by
      have h7 : HasLineDerivAt ℝ G (lineDeriv ℝ G (k + s • e) e') (k + s • e) e' := (hd _).lineDifferentiableAt.hasLineDerivAt
      unfold HasLineDerivAt at h7 ⊢
      simpa only [add_right_comm k] using h7
    have h7 : HasLineDerivAt ℝ G (lineDeriv ℝ G k e') k e' := (hd _).lineDifferentiableAt.hasLineDerivAt
    exact HasLineDerivAt.lineDeriv (HasDerivAt.sub h6 h7)
  rw [← h5]
  refine lineDeriv_le_of_step (Q := s * Q) h4 fun s' hs' => ?_
  rw [add_right_comm k, sub_sub_sub_comm]
  refine (h s hs s' hs').trans_eq ?_
  ring

theorem cube_step_one {w A s L : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (hL : 0 ≤ L) (hA : |A| ≤ s * L) : |(w + A) ^ 3 - w ^ 3| ≤ s * (3 * L * w ^ 2) + s ^ 2 * ((3 * L ^ 2 + L ^ 3) * (1 + w ^ 2)) := by
  obtain ⟨h0, h1⟩ := hs
  have hsL : 0 ≤ s * L := mul_nonneg h0.le hL
  have e : (w + A) ^ 3 - w ^ 3 = 3 * w ^ 2 * A + 3 * w * A ^ 2 + A ^ 3 := by ring
  have hw : |w| ≤ 1 + w ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg w, sq_nonneg (|w| - 1)]
  have a2 : A ^ 2 ≤ s ^ 2 * L ^ 2 := by rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hA 2
  have a3 : |A ^ 3| ≤ s ^ 2 * L ^ 3 := by
    rw [abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) hA 3).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0.le h1 (by norm_num)) (by positivity)
  have b1 : |3 * w ^ 2 * A| ≤ 3 * w ^ 2 * (s * L) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * w ^ 2)]
    exact mul_le_mul_of_nonneg_left hA (by positivity)
  have b2 : |3 * w * A ^ 2| ≤ 3 * (1 + w ^ 2) * (s ^ 2 * L ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg A), abs_of_pos (three_pos : (0 : ℝ) < 3)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) a2 (sq_nonneg _) (by positivity)
  have b3 : s ^ 2 * L ^ 3 ≤ s ^ 2 * L ^ 3 * (1 + w ^ 2) := le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg w])
  rw [e]
  calc _ ≤ |3 * w ^ 2 * A| + |3 * w * A ^ 2| + |A ^ 3| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 3 * w ^ 2 * (s * L) + 3 * (1 + w ^ 2) * (s ^ 2 * L ^ 2) + s ^ 2 * L ^ 3 * (1 + w ^ 2) := add_le_add (add_le_add b1 b2) (a3.trans b3)
    _ = _ := by ring

theorem cube_step_two {w a b d s s' L L' M : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (hs' : s' ∈ Ioc (0 : ℝ) 1) (hL : 0 ≤ L) (hL' : 0 ≤ L') (hM : 0 ≤ M) (ha : |a| ≤ s * L) (hb : |b| ≤ s' * L')
    (hd : |d| ≤ s * (s' * M)) : |((w + a + b + d) ^ 3 - (w + a) ^ 3) - ((w + b) ^ 3 - w ^ 3)| ≤ s * s' * (6 * (L * L') * |w| + 3 * M * w ^ 2) +
      s * s' * (s + s') * ((3 * (L * L') * (L + L') + 3 * M * (2 * (L + L') + 2 * (L + L') ^ 2) + 3 * M ^ 2 * (1 + 2 * (L + L')) + M ^ 3) * (1 + w ^ 2)) := by
  obtain ⟨h0, h1⟩ := hs
  obtain ⟨h0', h1'⟩ := hs'
  set N := L + L' with hN
  have hN0 : 0 ≤ N := add_nonneg hL hL'
  have hw : |w| ≤ 1 + w ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg w, sq_nonneg (|w| - 1)]
  have hw1 : 1 ≤ 1 + w ^ 2 := by nlinarith [sq_nonneg w]
  have hs0 : 0 < s * s' := mul_pos h0 h0'
  have hss : s * s' ≤ s + s' := by nlinarith
  have hss1 : s * s' ≤ 1 := by nlinarith
  have hab : |a + b| ≤ (s + s') * N := by
    refine (abs_add_le _ _).trans ((add_le_add ha hb).trans ?_)
    rw [hN]
    nlinarith [mul_nonneg h0.le hL', mul_nonneg h0'.le hL]
  have hab' : |a + b| ≤ 2 * N := hab.trans (mul_le_mul_of_nonneg_right (by linarith) hN0)
  have hd' : |d| ≤ s * s' * M := hd.trans_eq (by ring)
  have e : ((w + a + b + d) ^ 3 - (w + a) ^ 3) - ((w + b) ^ 3 - w ^ 3) = 6 * w * (a * b) + 3 * (a * b) * (a + b) + 3 * (w + (a + b)) ^ 2 * d + 3 * (w + (a + b)) * d ^ 2 + d ^ 3 := by ring
  have hab2 : |a * b| ≤ s * s' * (L * L') := by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) (mul_nonneg h0.le hL)).trans_eq (by ring)
  have b1 : |6 * w * (a * b)| ≤ s * s' * (6 * (L * L') * |w|) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    exact (mul_le_mul_of_nonneg_left hab2 (by positivity)).trans_eq (by ring)
  have b2 : |3 * (a * b) * (a + b)| ≤ s * s' * (s + s') * (3 * (L * L') * N * (1 + w ^ 2)) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc _ ≤ 3 * (s * s' * (L * L')) * ((s + s') * N) := mul_le_mul (mul_le_mul_of_nonneg_left hab2 (by norm_num)) hab (abs_nonneg _) (by positivity)
      _ = s * s' * (s + s') * (3 * (L * L') * N * 1) := by ring
      _ ≤ _ := by gcongr
  have hq : (w + (a + b)) ^ 2 ≤ w ^ 2 + (s + s') * ((2 * N + 2 * N ^ 2) * (1 + w ^ 2)) := by
    have c1 : (a + b) ^ 2 ≤ (s + s') * N * (2 * N) := by rw [← sq_abs, sq]; exact mul_le_mul hab hab' (abs_nonneg _) (by positivity)
    have c2 : 2 * w * (a + b) ≤ 2 * (1 + w ^ 2) * ((s + s') * N) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hw two_pos.le) hab (abs_nonneg _) (by positivity)
    have c3 : (s + s') * N * (2 * N) ≤ (s + s') * N * (2 * N) * (1 + w ^ 2) := le_mul_of_one_le_right (by positivity) hw1
    calc _ = w ^ 2 + 2 * w * (a + b) + (a + b) ^ 2 := by ring
      _ ≤ w ^ 2 + 2 * (1 + w ^ 2) * ((s + s') * N) + (s + s') * N * (2 * N) * (1 + w ^ 2) := add_le_add (add_le_add le_rfl c2) (c1.trans c3)
      _ = _ := by ring
  have b3 : |3 * (w + (a + b)) ^ 2 * d| ≤ s * s' * (3 * M * w ^ 2) + s * s' * (s + s') * (3 * M * (2 * N + 2 * N ^ 2) * (1 + w ^ 2)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * (w + (a + b)) ^ 2)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num)) hd' (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hd2 : d ^ 2 ≤ s * s' * (s + s') * M ^ 2 := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hd' 2).trans ?_
    calc _ = s * s' * (s * s') * M ^ 2 := by ring
      _ ≤ _ := by gcongr
  have b4 : |3 * (w + (a + b)) * d ^ 2| ≤ s * s' * (s + s') * (3 * M ^ 2 * (1 + 2 * N) * (1 + w ^ 2)) := by
    have c1 : |w + (a + b)| ≤ (1 + 2 * N) * (1 + w ^ 2) := by
      refine (abs_add_le _ _).trans ((add_le_add hw (hab'.trans (le_mul_of_one_le_right (by positivity) hw1))).trans_eq ?_)
      ring
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg d), abs_of_pos (three_pos : (0 : ℝ) < 3)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left c1 (by norm_num)) hd2 (sq_nonneg _) (by positivity)).trans_eq ?_
    ring
  have b5 : |d ^ 3| ≤ s * s' * (s + s') * (M ^ 3 * (1 + w ^ 2)) := by
    rw [abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) hd' 3).trans ?_
    calc _ = s * s' * (s * s') * (s * s') * M ^ 3 * 1 := by ring
      _ ≤ s * s' * (s + s') * 1 * M ^ 3 * (1 + w ^ 2) := by gcongr
      _ = _ := by ring
  rw [e]
  calc _ ≤ |6 * w * (a * b)| + |3 * (a * b) * (a + b)| + |3 * (w + (a + b)) ^ 2 * d| + |3 * (w + (a + b)) * d ^ 2| + |d ^ 3| :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)
    _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add b1 b2) b3) b4) b5
    _ = _ := by ring

end Phi44Eps.Proofs.CoarseDeriv
