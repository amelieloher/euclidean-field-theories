module

public import Phi44Eps.Defs.Core.Running
import Phi44Eps.Statements.S8.GaussianCutoff
import Phi44Eps.Proofs.Foundations.HeatLine.Basic
import Phi44Eps.Proofs.Foundations.HeatLine.Fourier
import Phi44Eps.Proofs.Foundations.HeatLine.Product
import Phi44Eps.Proofs.Foundations.Kernels.Cut
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Kernels.Subordination
import Phi44Eps.Proofs.S8.Cutoff.Profile
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Exponential moments of the kernel of `A + D_R`

The heat kernel has `∑ₓ p_t(x) e^{θ·x} = e^{th}` with `h = 2 ∑ₖ (cosh θₖ - 1)`. By (e.subordination) and (e.DR) the kernel of `A + D_R` is
`d_R δ₀(x) + c_α ∫_0^{R²} (δ₀(x) - p_t(x)) t^{-1-α/2} dt`. So its entries off the diagonal are nonpositive, and its sum with the weight `e^{θ·x}` is at least `d_R/2` if `R²h ≤ 1/10`
(`sum_symbolKernel_ge`). This replaces the derivatives of the characteristic function at line 2489 of `paper/phi44eps.tex`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.Cutoff

/-- The exponential weight `e^{θ·x}`. -/
@[expose] noncomputable def expWeight (θ : Fin 3 → ℝ) (x : Site) : ℝ := Real.exp (∑ k, θ k * (x k : ℝ))

/-- The exponent `2 ∑ₖ (cosh θₖ - 1)`. -/
@[expose] noncomputable def expRate (θ : Fin 3 → ℝ) : ℝ := ∑ k, 2 * (Real.cosh (θ k) - 1)

theorem expRate_nonneg (θ : Fin 3 → ℝ) : 0 ≤ expRate θ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg zero_le_two (sub_nonneg.mpr (Real.one_le_cosh _))

theorem expWeight_nonneg (θ : Fin 3 → ℝ) (x : Site) : 0 ≤ expWeight θ x := (Real.exp_pos _).le

theorem expWeight_add (θ : Fin 3 → ℝ) (x y : Site) : expWeight θ (x + y) = expWeight θ x * expWeight θ y := by
  simp only [expWeight, ← Real.exp_add, ← Finset.sum_add_distrib, Pi.add_apply, Int.cast_add, mul_add]

theorem expWeight_zero (θ : Fin 3 → ℝ) : expWeight θ 0 = 1 := by simp [expWeight]

/-- The exponential moments of the heat kernel of `ℤ`. -/
private theorem hasSum_line {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    HasSum (fun n : ℤ => lineHeatKernel t n * Real.exp (θ * n)) (Real.exp (t * (2 * (Real.cosh θ - 1)))) := by
  have hexp (u : ℝ) : HasSum (fun k : ℕ => u ^ k / k.factorial) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp u
  have hu (σ : ℝ) (k : ℕ) : 0 ≤ (t * Real.exp σ) ^ k / k.factorial := by positivity
  have h := ((hexp (t * Real.exp θ)).mul (hexp (t * Real.exp (-θ)))
    ((hexp _).summable.mul_of_nonneg (hexp _).summable (hu θ) (hu (-θ)))).mul_left (Real.exp (-(2 * t)))
  have hv : Real.exp (-(2 * t)) * (Real.exp (t * Real.exp θ) * Real.exp (t * Real.exp (-θ))) = Real.exp (t * (2 * (Real.cosh θ - 1))) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.cosh_eq]
    congr 1
    ring
  rw [hv] at h
  refine ((Equiv.sigmaFiberEquiv fun p : ℕ × ℕ => (p.1 : ℤ) - p.2).hasSum_iff.mpr h).sigma fun n => ?_
  refine ((HeatLine.hasSum_lineHeatKernel t n).mul_right (Real.exp (θ * n))).congr_fun fun p => ?_
  obtain ⟨⟨k, l⟩, rfl⟩ := p
  have he : Real.exp (θ * ((k : ℤ) - (l : ℤ) : ℤ)) = Real.exp θ ^ k * Real.exp (-θ) ^ l := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  simp only [Function.comp_apply, Equiv.sigmaFiberEquiv_apply, HeatLine.pairWeight, he]
  ring

private theorem hasSum_prod_three' {f : Fin 3 → ℤ → ℝ} {a : Fin 3 → ℝ} (hf0 : ∀ k n, 0 ≤ f k n) (hf : ∀ k, HasSum (f k) (a k)) :
    HasSum (fun x : Site => ∏ k, f k (x k)) (∏ k, a k) := by
  have h2 := (hf 1).mul (hf 2) ((hf 1).summable.mul_of_nonneg (hf 2).summable (hf0 1) (hf0 2))
  have h3 := (hf 0).mul h2 ((hf 0).summable.mul_of_nonneg h2.summable (hf0 0) fun p => mul_nonneg (hf0 1 _) (hf0 2 _))
  let e : Site ≃ ℤ × ℤ × ℤ :=
    { toFun := fun x => (x 0, x 1, x 2)
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun x => by funext k; fin_cases k <;> rfl
      right_inv := fun p => rfl }
  rw [Fin.prod_univ_three, mul_assoc]
  refine (e.hasSum_iff.mpr h3).congr_fun fun x => ?_
  rw [Fin.prod_univ_three, mul_assoc]
  rfl

/-- The exponential moments of the heat kernel. -/
theorem hasSum_heatKernel_mul_expWeight {t : ℝ} (ht : 0 ≤ t) (θ : Fin 3 → ℝ) :
    HasSum (fun x => heatKernel t x * expWeight θ x) (Real.exp (t * expRate θ)) := by
  have h := hasSum_prod_three' (f := fun k n => lineHeatKernel t n * Real.exp (θ k * n))
    (fun k n => mul_nonneg (HeatLine.lineHeatKernel_nonneg ht n) (Real.exp_pos _).le) fun k => hasSum_line ht (θ k)
  rw [← Real.exp_sum, ← Finset.mul_sum] at h
  refine h.congr_fun fun x => ?_
  rw [heatKernelProduct t x, expWeight, Real.exp_sum, Finset.prod_mul_distrib]

private theorem one_sub_sum_mul (θ : Fin 3 → ℝ) {s : Finset Site} (hs : 0 ∈ s) (t a : ℝ) :
    (1 - ∑ x ∈ s, heatKernel t x * expWeight θ x) * a = ∑ x ∈ s, ((if x = 0 then 1 else 0) - heatKernel t x) * a * expWeight θ x := by
  have h3 : ∑ x ∈ s, (if x = 0 then (1 : ℝ) else 0) * expWeight θ x = 1 := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', ite_eq_left hs, expWeight_zero]
  calc _ = (∑ x ∈ s, (if x = 0 then (1 : ℝ) else 0) * expWeight θ x - ∑ x ∈ s, heatKernel t x * expWeight θ x) * a := by rw [h3]
    _ = _ := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring

section

variable {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) {R : ℝ} (hR : 0 < R)
include hε hε1 hR

/-- The kernel of `A + D_R` as an integral over the heat times below `R²`. -/
theorem symbolKernel_eq (x : Site) :
    IntegrableOn (fun t => ((if x = 0 then 1 else 0) - heatKernel t x) * t ^ (-1 - alphaExp ε / 2)) (Ioc 0 (R ^ 2)) ∧
    kineticKernel ε x + cutKernel ε R x = (if x = 0 then cutMass ε R else 0) +
      subordConst ε * ∫ t in Ioc 0 (R ^ 2), ((if x = 0 then 1 else 0) - heatKernel t x) * t ^ (-1 - alphaExp ε / 2) := by
  have hR2 : 0 < R ^ 2 := by positivity
  obtain ⟨hint, hA⟩ := kineticSubordination ε hε (by linarith) x
  have hD := (cutKernelMass ε hε (by linarith) R hR).1 x
  have h0 : IntegrableOn (fun t => ((if x = 0 then 1 else 0) - heatKernel t x) * t ^ (-1 - alphaExp ε / 2)) (Ioc 0 (R ^ 2)) :=
    hint.mono_set fun t ht => ht.1
  have h1 := hint.mono_set (Ioi_subset_Ioi hR2.le)
  have hsplit := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h0 h1
  rw [Ioc_union_Ioi_eq_Ioi hR2.le] at hsplit
  have hadd := integral_add h1 hD
  have hm : ∫ t in Ioi (R ^ 2), (((if x = 0 then 1 else 0) - heatKernel t x) * t ^ (-1 - alphaExp ε / 2) + heatKernel t x * t ^ (-1 - alphaExp ε / 2)) =
      (if x = 0 then 1 else 0) * ∫ t in Ioi (R ^ 2), t ^ (-1 - alphaExp ε / 2) := by
    rw [← integral_const_mul]
    congr 1
    funext t
    ring
  have hd : subordConst ε * ∫ t in Ioi (R ^ 2), t ^ (-1 - alphaExp ε / 2) = cutMass ε R := by
    rw [← cutMultiplier_zero hε hR, cutMultiplier]
    simp only [mul_zero, Real.exp_zero, one_mul]
  have hd' : (if x = 0 then cutMass ε R else 0) = subordConst ε * ((if x = 0 then 1 else 0) * ∫ t in Ioi (R ^ 2), t ^ (-1 - alphaExp ε / 2)) := by
    split_ifs
    · rw [one_mul, hd]
    · rw [zero_mul, mul_zero]
  refine ⟨h0, ?_⟩
  rw [hA, cutKernel, hsplit, hd', ← hm, hadd]
  ring

theorem symbolKernel_nonpos {x : Site} (hx : x ≠ 0) : kineticKernel ε x + cutKernel ε R x ≤ 0 := by
  rw [(symbolKernel_eq hε hε1 hR x).2, ite_eq_right hx, zero_add]
  refine mul_nonpos_of_nonneg_of_nonpos (subordConst_pos hε hε1).le (setIntegral_nonpos measurableSet_Ioc fun t ht => ?_)
  rw [ite_eq_right hx, zero_sub]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Kernels.heatKernel_nonneg ht.1.le x)) (Real.rpow_nonneg ht.1.le _)

theorem cutMass_pos : 0 < cutMass ε R := by
  rw [cutMass_eq_mul_cutoffProfile]
  exact mul_pos (Real.rpow_pos_of_pos hR _) (cutoffProfile_zero_pos hε hε1)

/-- **The weighted sums of the kernel of `A + D_R`** are at least `d_R/2` for exponential weights of the length `R`. -/
theorem sum_symbolKernel_ge {θ : Fin 3 → ℝ} (hθ : R ^ 2 * expRate θ ≤ 1 / 10) (s : Finset Site) (hs : 0 ∈ s) :
    cutMass ε R / 2 ≤ ∑ x ∈ s, (kineticKernel ε x + cutKernel ε R x) * expWeight θ x := by
  obtain ⟨hβ, hβ1⟩ := half_alphaExp_bounds hε hε1
  have hR2 : 0 < R ^ 2 := by positivity
  have hF := cutoffProfile_zero_pos hε hε1
  have hh := expRate_nonneg θ
  have hc := subordConst_pos hε hε1
  set h := expRate θ
  set y := R ^ 2 * h with hy
  have hy0 : 0 ≤ y := mul_nonneg hR2.le hh
  have hsum : ∑ x ∈ s, (kineticKernel ε x + cutKernel ε R x) * expWeight θ x = cutMass ε R +
      subordConst ε * ∫ t in Ioc 0 (R ^ 2), (1 - ∑ x ∈ s, heatKernel t x * expWeight θ x) * t ^ (-1 - alphaExp ε / 2) := by
    have h1 (x : Site) := (symbolKernel_eq hε hε1 hR x).1.mul_const (expWeight θ x)
    simp_rw [one_sub_sum_mul θ hs]
    rw [integral_finsetSum _ fun x _ => h1 x, Finset.mul_sum]
    have h4 : cutMass ε R = ∑ x ∈ s, (if x = 0 then cutMass ε R else 0) * expWeight θ x := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', ite_eq_left hs, expWeight_zero, mul_one]
    nth_rewrite 1 [h4]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [(symbolKernel_eq hε hε1 hR x).2, integral_mul_const]
    ring
  have hpow : ∫ t in Ioc 0 (R ^ 2), t ^ (-(alphaExp ε / 2)) = R ^ 2 * R ^ (-alphaExp ε) / (1 - alphaExp ε / 2) := by
    rw [← intervalIntegral.integral_of_le hR2.le, integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero, neg_add_eq_sub]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_add hR]
    congr 1
    push_cast
    ring
  have hpint : IntegrableOn (fun t : ℝ => t ^ (-(alphaExp ε / 2))) (Ioc 0 (R ^ 2)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR2.le).mp (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hlower : -(h * Real.exp y) * ∫ t in Ioc 0 (R ^ 2), t ^ (-(alphaExp ε / 2)) ≤
      ∫ t in Ioc 0 (R ^ 2), (1 - ∑ x ∈ s, heatKernel t x * expWeight θ x) * t ^ (-1 - alphaExp ε / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hpint.const_mul _) ?_ measurableSet_Ioc fun t ht => ?_
    · have h1 : IntegrableOn (fun t => ∑ x ∈ s, ((if x = 0 then 1 else 0) - heatKernel t x) * t ^ (-1 - alphaExp ε / 2) * expWeight θ x) (Ioc 0 (R ^ 2)) :=
        integrable_finsetSum _ fun x _ => (symbolKernel_eq hε hε1 hR x).1.mul_const _
      exact h1.congr (.of_forall fun t => (one_sub_sum_mul θ hs t _).symm)
    · have ht0 : 0 < t := ht.1
      have hp : t ^ (-(alphaExp ε / 2)) = t * t ^ (-1 - alphaExp ε / 2) := by
        nth_rewrite 2 [← Real.rpow_one t]
        rw [← Real.rpow_add ht0]
        congr 1
        ring
      have h1 : ∑ x ∈ s, heatKernel t x * expWeight θ x ≤ Real.exp (t * h) :=
        sum_le_hasSum s (fun x _ => mul_nonneg (Kernels.heatKernel_nonneg ht0.le x) (expWeight_nonneg θ x)) (hasSum_heatKernel_mul_expWeight ht0.le θ)
      have h2 : Real.exp (t * h) - 1 ≤ t * h * Real.exp (t * h) := by
        have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(t * h))) (Real.exp_pos (t * h)).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
        linarith
      have h4 : Real.exp (t * h) ≤ Real.exp y := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 hh)
      have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg ht0.le hh)
      rw [hp, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht0.le _)
  have hy1 : y * Real.exp y ≤ 1 / 8 := by
    have h1 : Real.exp y ≤ 10 / 9 := by
      have h2 := Real.add_one_le_exp (-y)
      have h3 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
      have h4 : 9 / 10 * Real.exp y ≤ Real.exp (-y) * Real.exp y := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos y).le
      linarith
    calc y * Real.exp y ≤ 1 / 10 * (10 / 9) := mul_le_mul hθ h1 (Real.exp_pos y).le (by norm_num)
      _ ≤ 1 / 8 := by norm_num
  have hb : alphaExp ε / 2 / (1 - alphaExp ε / 2) ≤ 4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hfin : subordConst ε * (h * Real.exp y * (R ^ 2 * R ^ (-alphaExp ε) / (1 - alphaExp ε / 2))) ≤ cutMass ε R / 2 := by
    rw [subordConst_eq, cutMass_eq_mul_cutoffProfile]
    have hq : 0 ≤ R ^ (-alphaExp ε) * cutoffProfile ε 0 := (mul_pos (Real.rpow_pos_of_pos hR _) hF).le
    calc _ = R ^ (-alphaExp ε) * cutoffProfile ε 0 * (alphaExp ε / 2 / (1 - alphaExp ε / 2) * (y * Real.exp y)) := by rw [hy]; ring
      _ ≤ R ^ (-alphaExp ε) * cutoffProfile ε 0 * (4 * (1 / 8)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hb hy1 (mul_nonneg hy0 (Real.exp_pos y).le) (by norm_num)) hq
      _ = _ := by ring
  have hlast := mul_le_mul_of_nonneg_left hlower hc.le
  rw [hpow] at hlast
  rw [hsum]
  linarith

end

end Phi44Eps.Proofs.Cutoff
