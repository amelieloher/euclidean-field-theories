module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.Fourier.TorusCharacter
import Phi44Eps.Proofs.S1314.LeeYang.Volumes
import Phi44Eps.Proofs.S1314.Magnetisation.Finite
import Phi44Eps.Proofs.S1314.UniformField.TorusMatrix
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S5.Infrared.Torus
import Phi44Eps.Proofs.S8.Cutoff.Flow
import Phi44Eps.Statements.S8.GaussianCutoff
import Mathlib.Probability.Moments.Covariance

/-!
# The energy of the fluctuations on a torus

Paper `paper/phi44eps.tex`, lines 4766–4777. On a torus of even side, without cutoff, in a field `h > 0`, the sum `∑_{x,y} D_R(x-y) cov(φ(x), φ(y))` is at most
`∑_{p≠0} D̂_R(p)/ω(p) + d_R M/h`, and `D̂_R(p) ≤ d_R exp(-R² ω(p)^{2/α})`.

The paper uses the Fourier transform of the covariance. Here `D_R` is the square of a kernel `B` with the sum zero, plus the constant `d_R/N³` (the momentum `p = 0`). The infrared bound for the
functions `B(· - z)` gives the first term without complex numbers.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.PressureComparison

variable {N : ℕ} [NeZero N] {ε R : ℝ}

/-- `D̂_R(p) ≤ d_R exp(-R² ω(p)^{2/α})` (line 4769). -/
private theorem cutMultiplier_le_exp (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) {s : ℝ} (hs : 0 ≤ s) :
    cutMultiplier ε R s ≤ cutMass ε R * Real.exp (-R ^ 2 * s) := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hβ : 0 < alphaExp ε := by unfold alphaExp; linarith [hε.1]
  have hc : 0 ≤ subordConst ε := by
    refine div_nonneg (by linarith) (Real.Gamma_pos_of_pos ?_).le
    unfold alphaExp
    linarith [hε.2]
  rw [← cutMultiplier_zero hε.1 hR, cutMultiplier, cutMultiplier, mul_assoc, ← integral_mul_const]
  refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg ?_ ?_ ?_) hc
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_)
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hR2.trans ht).le _)
  · simp only [mul_zero, Real.exp_zero, one_mul]
    exact (integrableOn_Ioi_rpow_of_lt (by linarith) hR2).mul_const _
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_)
    have ht : R ^ 2 < t := ht
    simp only [mul_zero, Real.exp_zero, one_mul]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (hR2.trans ht).le _)
    nlinarith

/-- The symbol of `B`: the root of `D̂_R` away from the momentum `0`. -/
private noncomputable def rootSymbol (ε R s : ℝ) : ℝ := if s = 0 then 0 else √(cutMultiplier ε R s)

omit [NeZero N] in
private theorem lapSymbol_momentum_nonneg (k : TorusSite N) : 0 ≤ lapSymbol (torusMomentum k) := Fourier.lapSymbol_nonneg _

private theorem rootSymbol_sq (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) (s : ℝ) :
    rootSymbol ε R s * rootSymbol ε R s = if s = 0 then 0 else cutMultiplier ε R s := by
  unfold rootSymbol
  split_ifs
  · exact mul_zero 0
  · exact Real.mul_self_sqrt (Cutoff.cutMultiplier_nonneg hε.1 hε.2 hR s)

/-- `D_R = B² + d_R/N³`. -/
private theorem torusCutKernel_split (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hR : 0 < R) (x : TorusSite N) :
    torusCutKernel N ε R x = torusLaplaceKernel N (fun s => rootSymbol ε R s * rootSymbol ε R s) x + (N : ℝ)⁻¹ ^ 3 * cutMass ε R := by
  rw [LowerKernel.torusCutKernel_eq hε.1 hε.2 hR, torusLaplaceKernel, torusLaplaceKernel, ← mul_add]
  congr 1
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single (0 : TorusSite N)]
  · have h0 : lapSymbol (torusMomentum (0 : TorusSite N)) = 0 := (Fourier.lapSymbol_torusMomentum_eq_zero_iff 0).2 rfl
    have h1 : momentumDot (torusMomentum (0 : TorusSite N)) (torusRep x) = 0 := by simp [momentumDot, torusMomentum]
    rw [rootSymbol_sq hε hR, h0, h1, cutMultiplier_zero hε.1 hR]
    simp
  · intro k _ hk
    have h0 : lapSymbol (torusMomentum k) ≠ 0 := fun h => hk ((Fourier.lapSymbol_torusMomentum_eq_zero_iff k).1 h)
    rw [rootSymbol_sq hε hR, ite_eq_right h0, sub_self]
  · exact fun h => absurd (mem_univ _) h

private theorem card_torus : (Fintype.card (TorusSite N) : ℝ) = (N : ℝ) ^ 3 := by simp [ZMod.card]

/-- `∑_z B(x-z)B(y-z) = B²(x-y)`. -/
private theorem sum_kernel_mul (S : ℝ → ℝ) (x y : TorusSite N) :
    ∑ z, torusLaplaceKernel N S (x - z) * torusLaplaceKernel N S (y - z) = torusLaplaceKernel N (fun s => S s * S s) (x - y) := by
  rw [← (Phi44Eps.Proofs.torusFourier N).2.2.2.2.1 S S (x - y)]
  refine (Equiv.sum_comp (Equiv.addLeft y) fun z => torusLaplaceKernel N S (x - z) * torusLaplaceKernel N S (y - z)).symm.trans ?_
  refine sum_congr rfl fun u _ => ?_
  rw [Equiv.coe_addLeft, sub_add_eq_sub_sub, sub_add_cancel_left, LowerKernel.torusLaplaceKernel_neg]

/-- The energy of the fluctuations of the field in the kernel `D_R` (lines 4766–4777). -/
theorem torus_trace_le {g : ℝ≥0∞} {lam h : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hN : Even N) (hR : 0 < R) (hh : 0 < h) :
    let μ := torusLaw N ε g lam 0 fun _ => h
    ((N : ℝ) ^ 3)⁻¹ * ∑ x, ∑ y, torusCutKernel N ε R (x - y) * fieldCov μ x y ≤
      cutMass ε R * ((N : ℝ)⁻¹ ^ 3 * ∑ k : TorusSite N, Real.exp (-R ^ 2 * lapSymbol (torusMomentum k)) * (latticeSymbol ε (torusMomentum k))⁻¹) +
        (N : ℝ)⁻¹ ^ 3 * (cutMass ε R * (fieldMean μ 0 / h)) := by
  intro μ
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (NeZero.pos N)) 3
  have hP : IsProbabilityMeasure μ := isProbabilityMeasure_ferroLaw hgb.1 _ _ _
  have hd : 0 ≤ cutMass ε R := (Cutoff.cutMultiplier_nonneg hε.1 hε.2 hR 0).trans_eq (cutMultiplier_zero hε.1 hR)
  set S : ℝ → ℝ := fun s => rootSymbol ε R s * rootSymbol ε R s with hS
  set B : TorusSite N → ℝ := torusLaplaceKernel N (rootSymbol ε R) with hB
  set V : ℝ → ℝ := fun s => (s ^ (alphaExp ε / 2))⁻¹ with hV
  -- the infrared bound for one translate of `B`
  have h1 (z : TorusSite N) : ∑ x, ∑ y, B (x - z) * fieldCov μ x y * B (y - z) ≤ ∑ x, ∑ y, B (x - z) * torusGreenKernel N ε (x - y) * B (y - z) := by
    have hsum : ∑ x, B (x - z) = 0 := by
      refine ((Equiv.subRight z).sum_comp B).trans ?_
      rw [hB, LowerKernel.sum_torusLaplaceKernel, rootSymbol, ite_eq_left rfl]
    have h2 := (infraredBoundTorus ε hε g lam h hgb N hN).2 (fun x => B (x - z)) hsum
    have h3 := FieldCovariance.covariance_linearSum (μ := μ) (FieldCovariance.memLp_apply hgb.1 _ _ _) univ univ (fun x => B (x - z)) fun x => B (x - z)
    have hm : Measurable (linearSum univ fun x : TorusSite N => B (x - z)) := Finset.measurable_fun_sum _ fun x _ => (measurable_pi_apply x).const_mul _
    rw [covariance_self hm.aemeasurable] at h3
    rw [← h3]
    exact h2
  -- the sum over the translates
  have h2 : ∑ x, ∑ y, torusLaplaceKernel N S (x - y) * fieldCov μ x y ≤ ∑ x, ∑ y, torusGreenKernel N ε (x - y) * torusLaplaceKernel N S (x - y) := by
    have e (K : TorusSite N → TorusSite N → ℝ) : ∑ z, ∑ x, ∑ y, B (x - z) * K x y * B (y - z) = ∑ x, ∑ y, K x y * torusLaplaceKernel N S (x - y) := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [hS, ← sum_kernel_mul, mul_sum]
      exact sum_congr rfl fun z _ => by ring
    have h3 := sum_le_sum fun z (_ : z ∈ univ) => h1 z
    rw [e, e fun x y => torusGreenKernel N ε (x - y)] at h3
    simpa only [mul_comm (fieldCov μ _ _)] using h3
  -- the convolution of the kernels
  have h3 : ∑ x, ∑ y, torusGreenKernel N ε (x - y) * torusLaplaceKernel N S (x - y) = (N : ℝ) ^ 3 * torusLaplaceKernel N (fun s => V s * S s) 0 := by
    have e (x : TorusSite N) : ∑ y, torusGreenKernel N ε (x - y) * torusLaplaceKernel N S (x - y) = torusLaplaceKernel N (fun s => V s * S s) 0 := by
      refine ((Equiv.subLeft x).sum_comp fun u => torusGreenKernel N ε u * torusLaplaceKernel N S u).trans ?_
      rw [← (Phi44Eps.Proofs.torusFourier N).2.2.2.2.1 V S 0]
      refine sum_congr rfl fun u _ => ?_
      rw [zero_sub, LowerKernel.torusLaplaceKernel_neg, torusGreenKernel]
    simp only [e, sum_const, card_univ, nsmul_eq_mul, card_torus]
  have h4 : torusLaplaceKernel N (fun s => V s * S s) 0 ≤
      cutMass ε R * ((N : ℝ)⁻¹ ^ 3 * ∑ k : TorusSite N, Real.exp (-R ^ 2 * lapSymbol (torusMomentum k)) * (latticeSymbol ε (torusMomentum k))⁻¹) := by
    rw [torusLaplaceKernel, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    have hk := lapSymbol_momentum_nonneg k
    have hVk : 0 ≤ V (lapSymbol (torusMomentum k)) := inv_nonneg.2 (Real.rpow_nonneg hk _)
    have hS0 : 0 ≤ S (lapSymbol (torusMomentum k)) := mul_self_nonneg _
    have hS1 : S (lapSymbol (torusMomentum k)) ≤ cutMass ε R * Real.exp (-R ^ 2 * lapSymbol (torusMomentum k)) := by
      rw [hS]
      simp only
      rw [rootSymbol_sq hε hR]
      split_ifs
      · positivity
      · exact cutMultiplier_le_exp hε hR hk
    calc _ ≤ V (lapSymbol (torusMomentum k)) * S (lapSymbol (torusMomentum k)) := mul_le_of_le_one_right (mul_nonneg hVk hS0) (Real.cos_le_one _)
      _ ≤ V (lapSymbol (torusMomentum k)) * (cutMass ε R * Real.exp (-R ^ 2 * lapSymbol (torusMomentum k))) := mul_le_mul_of_nonneg_left hS1 hVk
      _ = _ := by
        rw [hV, latticeSymbol]
        ring
  -- the momentum zero
  have h5 : ((N : ℝ) ^ 3)⁻¹ * ∑ x, ∑ y, fieldCov μ x y ≤ fieldMean μ 0 / h := by
    have hF : IsFerromagnetic (torusMatrix N ε lam 0) := by
      have := UniformField.isFerromagnetic_torusCutInteraction (N := N) hε lam ENNReal.zero_lt_top
      simpa only [torusCutInteraction, torusCutKernelTop, ite_true] using this
    rw [← UniformLeeYang.sum_torus_mean N ε g lam 0 h, mul_div_assoc, sum_div]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => CutMagnetisation.sum_cov_le hgb hF hh x) (inv_pos.2 hNpos).le
  have h6 : ∑ x, ∑ y, torusCutKernel N ε R (x - y) * fieldCov μ x y =
      ∑ x, ∑ y, torusLaplaceKernel N S (x - y) * fieldCov μ x y + (N : ℝ)⁻¹ ^ 3 * cutMass ε R * ∑ x, ∑ y, fieldCov μ x y := by
    simp only [torusCutKernel_split hε hR, add_mul, sum_add_distrib, mul_sum, hS]
  rw [h6, mul_add]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ h4
    rw [inv_mul_le_iff₀ hNpos, ← h3]
    exact h2
  · calc _ = (N : ℝ)⁻¹ ^ 3 * (cutMass ε R * (((N : ℝ) ^ 3)⁻¹ * ∑ x, ∑ y, fieldCov μ x y)) := by ring
      _ ≤ _ := by gcongr

end Phi44Eps.Proofs.PressureComparison
