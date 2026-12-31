module

public import Phi44.Proofs.S7b.Cond.Coarse
import Phi44.Proofs.S7b.Cond.Score
import Phi44.Proofs.S7b.HsBl.Scalar
public import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Analysis.Calculus.MeanValue

/-! Taylor's estimate of the Gibbs force at the mean, paper line 1277. -/

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

private theorem cond_exp_envelope_mass {r : ℝ} (hr : 0 < r) (x : TorusSite N) :
    ∑ i, ∑ j, env r 1 ![i, j, x] ≤ coerciveExpMass r ^ 3 := by
  let E (u v : TorusSite N) := Real.exp (-r * torusDist u v)
  have he (i j : TorusSite N) : env r 1 ![i, j, x] = ∑ u, E u x * E u i * E u j := by
    refine sum_congr rfl fun u _ => ?_
    simp only [Pi.one_apply, one_mul, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      show (![i, j, x] : Fin 3 → TorusSite N) 2 = x from rfl, E]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp only [he]
  calc
    _ = ∑ i, ∑ u, ∑ j, E u x * E u i * E u j :=
      sum_congr rfl fun i _ => sum_comm
    _ = ∑ u, ∑ i, ∑ j, E u x * E u i * E u j := sum_comm
    _ = ∑ u, E u x * (∑ i, E u i) * (∑ j, E u j) := by
      refine sum_congr rfl fun u _ => ?_
      simp only [← mul_sum, ← sum_mul]
    _ ≤ ∑ u, E u x * coerciveExpMass r * coerciveExpMass r := by
      exact sum_le_sum fun u _ =>
        mul_le_mul (mul_le_mul_of_nonneg_left (coercive_sum_exp r hr u) (Real.exp_nonneg _))
          (coercive_sum_exp r hr u) (sum_nonneg fun _ _ => Real.exp_nonneg _)
          (mul_nonneg (Real.exp_nonneg _) (coerciveExpMass_pos hr).le)
    _ ≤ _ := by
      simp only [← sum_mul, E, coercive_dist_comm _ x]
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (coercive_sum_exp r hr x) (coerciveExpMass_pos hr).le)
        (coerciveExpMass_pos hr).le
      simpa only [pow_succ, pow_zero, one_mul] using h

private theorem cond_remainder_bound {G : TorusField N → ℝ} (hG : ContDiff ℝ ∞ G)
    (M : TorusSite N → TorusSite N → ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (hDer : ∀ z i j, |sitePartial i (sitePartial j G) z| ≤ M i j)
    (m d : TorusField N) :
    |G (m + d) - G m - ∑ j, d j * sitePartial j G m| ≤
      ∑ j, ∑ i, M i j * ((d i ^ 2 + d j ^ 2) / 2) := by
  let l (s : ℝ) := G (m + s • d)
  let D (s : ℝ) := ∑ j, d j * sitePartial j G (m + s • d)
  let DD (s : ℝ) := ∑ j, d j * ∑ i, d i * sitePartial i (sitePartial j G) (m + s • d)
  let B := ∑ j, ∑ i, M i j * ((d i ^ 2 + d j ^ 2) / 2)
  have hB : 0 ≤ B := sum_nonneg fun j _ => sum_nonneg fun i _ => mul_nonneg (hM i j) (by positivity)
  have hl (s : ℝ) : HasDerivAt l (D s) s := cond_line_hasDeriv G (hG.differentiable (by simp)) m d s
  have hd (s : ℝ) : HasDerivAt D (DD s) s := by
    exact HasDerivAt.fun_sum fun j _ => (cond_line_hasDeriv (sitePartial j G)
      ((HsBl.partial_contDiff hG (m := ∞) (by simp) j).differentiable (by simp)) m d s).const_mul _
  have hx (s : ℝ) : ‖DD s‖ ≤ B := by
    rw [Real.norm_eq_abs]
    simp only [DD, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_))
    rw [abs_mul, abs_mul, ← mul_assoc, mul_comm |d j|]
    have ha : |d i| * |d j| ≤ (d i ^ 2 + d j ^ 2) / 2 := by
      nlinarith only [sq_nonneg (|d i| - |d j|), sq_abs (d i), sq_abs (d j)]
    exact (mul_le_mul ha (hDer _ i j) (abs_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
  have hy (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) : ‖D s - D 0‖ ≤ B := by
    have hh := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
      (C := B) (fun t _ => (hd t).differentiableAt) (fun t _ => by rw [(hd t).deriv]; exact hx t)
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ s)
    rw [sub_zero, Real.norm_of_nonneg hs.1] at hh
    exact hh.trans (mul_le_of_le_one_right hB hs.2.le)
  have hm := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ => ((hl s).sub ((hasDerivAt_id s).mul_const (D 0))).hasDerivWithinAt)
    (C := B) (fun s hs => by simpa only [one_mul] using hy s hs)
  simpa only [Real.norm_eq_abs, l, D, id_eq, one_smul, zero_smul, add_zero, one_mul,
    zero_mul, sub_zero, Pi.sub_apply, sub_right_comm, B] using hm

/-- At the Gibbs mean the force is bounded by the third derivative envelope
times the uniform coordinate variance. -/
public theorem cond_force_at_mean {W : TorusField N → ℝ} {ε r K : ℝ} (hε : 0 ≤ ε)
    (hr : 0 < r) (hK : 0 ≤ K) (hW : HasBoundedHigherDerivs W)
    (hD : HasGibbsDensity W) (hExp : Integrable (fun z => Real.exp ‖z‖) (gibbsLaw W))
    (hLp : ∀ i : TorusSite N, MemLp (fun z : TorusField N => z i) 2 (gibbsLaw W))
    (hVar : ∀ i : TorusSite N, variance (fun z : TorusField N => z i) (gibbsLaw W) ≤ K)
    (hDer : ∀ z i j x, |sitePartial i (sitePartial j (sitePartial x W)) z| ≤ ε * env r 1 ![i, j, x])
    (x : TorusSite N) :
    |sitePartial x W (fun i => ∫ z, z i ∂gibbsLaw W)| ≤ ε * K * coerciveExpMass r ^ 3 := by
  let μ := gibbsLaw W
  let := hD.isProbabilityMeasure
  let m (i : TorusSite N) := ∫ z, z i ∂μ
  let G := sitePartial x W
  let M (i j : TorusSite N) := ε * env r 1 ![i, j, x]
  let d (z : TorusField N) (i : TorusSite N) := z i - m i
  have hM (i j : TorusSite N) : 0 ≤ M i j := mul_nonneg hε (sum_nonneg fun _ _ => by
    simp only [Pi.one_apply, one_mul]; positivity)
  have hGs : ContDiff ℝ ∞ G := HsBl.partial_contDiff hW.contDiff (by simp) x
  have hd (i : TorusSite N) : MemLp (fun z => d z i) 2 μ := (hLp i).sub (memLp_const (m i))
  have hdI (i : TorusSite N) : Integrable (fun z => d z i) μ := (hd i).integrable (by norm_num)
  have hi (i : TorusSite N) : Integrable (fun z => d z i ^ 2) μ :=
    (memLp_two_iff_integrable_sq (hd i).aestronglyMeasurable).mp (hd i)
  have hμd (i : TorusSite N) : (∫ z, d z i ∂μ) = 0 := by
    unfold d
    rw [integral_sub ((hLp i).integrable (by norm_num)) (integrable_const (m i))]
    simp [m, μ, Measure.real]
  have hμd2 (i : TorusSite N) : (∫ z, d z i ^ 2 ∂μ) ≤ K := by
    simpa only [variance_eq_integral (hLp i).aemeasurable, d, m, μ] using hVar i
  have hR (z : TorusField N) :
      |G z - G m - ∑ j, d z j * sitePartial j G m| ≤
        ∑ j, ∑ i, M i j * ((d z i ^ 2 + d z j ^ 2) / 2) := by
    simpa only [show m + d z = z from funext fun i => by dsimp [d]; ring] using
      cond_remainder_bound hGs M hM (fun w i j => hDer w i j x) m (d z)
  obtain ⟨hgI', hμg'⟩ := cond_score_zero hW hD hExp x
  have hgI : Integrable G μ := hgI'
  have hμg : ∫ z, G z ∂μ = 0 := hμg'
  have hgSub : Integrable (fun z => G z - G m) μ := hgI.sub (integrable_const _)
  have hLin j := (hdI j).mul_const (sitePartial j G m)
  have hLinI := integrable_finsetSum univ fun j _ => hLin j
  have hRI := hgSub.sub hLinI
  have hB (i j : TorusSite N) : Integrable (fun z => M i j * ((d z i ^ 2 + d z j ^ 2) / 2)) μ :=
    (((hi i).add (hi j)).div_const _).const_mul _
  have he : |∫ z, G z - G m - ∑ j, d z j * sitePartial j G m ∂μ| = |G m| := by
    rw [integral_sub hgSub hLinI, integral_sub hgI (integrable_const (G m)),
      integral_finsetSum _ (fun j _ => hLin j)]
    simp only [integral_mul_const, hμd, zero_mul, sum_const_zero, sub_zero, integral_const, hμg,
      Measure.real, measure_univ, ENNReal.toReal_one, one_smul, zero_sub, abs_neg]
  rw [← he]
  calc
    _ ≤ ∫ z, |G z - G m - ∑ j, d z j * sitePartial j G m| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ z, ∑ j, ∑ i, M i j * ((d z i ^ 2 + d z j ^ 2) / 2) ∂μ :=
      integral_mono hRI.abs (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => hB i j) hR
    _ ≤ ∑ j, ∑ i, ε * K * env r 1 ![i, j, x] := by
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun i _ => hB i j)]
      refine sum_le_sum fun j _ => ?_
      rw [integral_finsetSum _ (fun i _ => hB i j)]
      refine sum_le_sum fun i _ => ?_
      rw [integral_const_mul, integral_div, integral_add (hi i) (hi j)]
      calc
        _ ≤ M i j * ((K + K) / 2) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (add_le_add (hμd2 i) (hμd2 j)) (by norm_num)) (hM i j)
        _ = _ := by dsimp [M]; ring
    _ ≤ _ := by
      simp only [← mul_sum]
      rw [sum_comm]
      exact mul_le_mul_of_nonneg_left (cond_exp_envelope_mass hr x) (mul_nonneg hε hK)

end Phi44.Proofs
