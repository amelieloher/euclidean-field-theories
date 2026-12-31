module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The interaction `J_R`: sign, symmetry and polynomial moments

Paper `paper/phi44eps.tex`, lines 749–758 and 974. Off the diagonal `J_R(x) = c_α ∫₀^{R²} p_t(x) t^{-1-α/2} dt`. So `J_R` is an interaction kernel for `0 < R ≤ ∞`. For `R < ∞` the
bounds of the heat kernel give `p_t(x) ≤ K t e^{-|x|}` for `0 < t ≤ R²` and `x ≠ 0`, with `K` depending on `R`. So `J_R` decays exponentially and has all polynomial moments.
-/

public section

open Finset MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.Sources

/-! ### Symmetry and sign -/

private theorem laplaceKernel_neg (F : ℝ → ℝ) (x : Site) : laplaceKernel F (-x) = laplaceKernel F x := by
  have h (p : Space) : momentumDot p (-x) = -momentumDot p x := by simp [momentumDot]
  simp only [laplaceKernel, h, Real.cos_neg]

private theorem cutKernel_neg (ε R : ℝ) (x : Site) : cutKernel ε R (-x) = cutKernel ε R x := by
  simp only [cutKernel, heatKernel, laplaceKernel_neg]

private theorem subordConst_pos {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) : 0 < subordConst ε := by
  have h1 := hε.1
  have h2 := hε.2
  unfold subordConst alphaExp
  exact div_pos (by linarith) (Real.Gamma_pos_of_pos (by linarith))

/-- Off the diagonal `J_R` contains the heat times below `R²`. -/
private theorem interactionKernel_eq {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {R : ℝ} {x : Site} (hx : x ≠ 0) :
    interactionKernel ε lam (cutKernel ε R) x = subordConst ε * ∫ t in Ioc 0 (R ^ 2), heatKernel t x * t ^ (-1 - alphaExp ε / 2) := by
  obtain ⟨hi, he⟩ := (kernelRowSums ε hε).2.1 x hx
  have hs := setIntegral_union (Ioc_disjoint_Ioi (le_refl (R ^ 2))) measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
    (hi.mono_set (Ioi_subset_Ioi (sq_nonneg R)))
  rw [Ioc_union_Ioi_eq_Ioi (sq_nonneg R)] at hs
  rw [interactionKernel, ite_eq_right hx, neg_add, neg_add, neg_zero, add_zero, he, hs, cutKernel]
  ring

/-- `J_R` is an interaction kernel, for `0 < R ≤ ∞`. -/
theorem isInteractionKernel_cut {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {R : ℝ≥0∞} (hR : 0 < R) :
    IsInteractionKernel (interactionKernel ε lam (cutKernelTop ε R)) := by
  have hrow := kernelRowSums ε hε
  have hδ : Summable fun x : Site => if x = 0 then lam else 0 := summable_of_ne_finset_zero (s := {0}) fun x hx => by
    rw [ite_eq_right (by simpa using hx)]
  by_cases ht : R = ⊤
  · have hD : cutKernelTop ε R = 0 := by simp [cutKernelTop, ht]
    refine ⟨fun x => ?_, fun x hx => ?_, ?_⟩
    · simp only [interactionKernel, hD, Pi.zero_apply, neg_eq_zero, kineticKernel, laplaceKernel_neg]
    · rw [interactionKernel, hD, ite_eq_right hx, Pi.zero_apply, add_zero, add_zero, (hrow.2.1 x hx).2]
      exact mul_nonneg (subordConst_pos hε).le (setIntegral_nonneg measurableSet_Ioi fun t ht' =>
        mul_nonneg (Kernels.heatKernel_nonneg (le_of_lt ht') x) (Real.rpow_nonneg (le_of_lt ht') _))
    · rw [hD]
      exact ((hrow.1.summable.add hδ).add summable_zero).neg
  · have hD : cutKernelTop ε R = cutKernel ε R.toReal := by simp [cutKernelTop, ht]
    have hR' := ENNReal.toReal_pos hR.ne' ht
    refine ⟨fun x => ?_, fun x hx => ?_, ?_⟩
    · simp only [interactionKernel, hD, neg_eq_zero, kineticKernel, laplaceKernel_neg, cutKernel_neg]
    · rw [hD, interactionKernel_eq hε lam hx]
      exact mul_nonneg (subordConst_pos hε).le (setIntegral_nonneg measurableSet_Ioc fun t ht' =>
        mul_nonneg (Kernels.heatKernel_nonneg ht'.1.le x) (Real.rpow_nonneg ht'.1.le _))
    · rw [hD]
      exact ((hrow.1.summable.add hδ).add (hrow.2.2.1 _ hR').2.summable).neg

/-! ### Decay -/

private theorem siteOneNorm_pos {x : Site} (hx : x ≠ 0) : 1 ≤ siteOneNorm x := by
  by_contra! h
  refine hx (funext fun k => ?_)
  have h1 : (x k).natAbs ≤ siteOneNorm x := Finset.single_le_sum (f := fun k => (x k).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  simp only [Pi.zero_apply]
  omega

/-- For heat times below `R²` the heat kernel decays exponentially, and it is at most of order `t` off the diagonal. -/
private theorem exists_heatKernel_le {R : ℝ} (hR : 0 < R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Site, x ≠ 0 → ∀ t ∈ Ioc 0 (R ^ 2), heatKernel t x ≤ K * Real.exp (-siteNorm x) * t := by
  obtain ⟨C, hC⟩ := heatKernelBounds.1 0 R hR
  refine ⟨Real.exp (6 * Real.exp 1) + |C|, by positivity, fun x hx t ht => ?_⟩
  have ht0 := ht.1
  rcases le_total t 1 with h1 | h1
  · set n := siteOneNorm x
    have hn : 1 ≤ n := siteOneNorm_pos hx
    have h2 : (6 * t) ^ n / n.factorial ≤ Real.exp (6 * Real.exp 1) * Real.exp (-siteNorm x) * t := by
      have h3 := Real.pow_div_factorial_le_exp (6 * Real.exp 1) (by positivity) n
      have h4 : t ^ n ≤ t := pow_le_of_le_one ht0.le h1 (by omega)
      have h5 : Real.exp (-(n : ℝ)) ≤ Real.exp (-siteNorm x) := Real.exp_le_exp.2 (neg_le_neg (KernelBounds.siteNorm_le_siteOneNorm x))
      have h6 : Real.exp 1 ^ n * Real.exp (-(n : ℝ)) = 1 := by
        rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc (6 * t) ^ n / n.factorial = (6 * Real.exp 1) ^ n / n.factorial * Real.exp (-(n : ℝ)) * t ^ n := by
            rw [mul_pow, mul_pow]
            linear_combination (-(6 ^ n * t ^ n / (n.factorial : ℝ))) * h6
        _ ≤ _ := by gcongr
    calc heatKernel t x ≤ (6 * t) ^ n / n.factorial := heatKernelBounds.2.2 t ht0.le h1 x
      _ ≤ _ := h2
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (abs_nonneg C)
  · have h2 := (le_abs_self _).trans (hC t h1 x [] rfl)
    have h3 : t ^ (-((3 + (0 : ℕ) : ℝ) / 2)) ≤ t := (Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)).trans h1
    have h4 : √t ≤ R := Real.sqrt_le_iff.2 ⟨hR.le, ht.2⟩
    have h5 : siteNorm x ≤ R * siteNorm x / √t := by
      rw [le_div_iff₀ (Real.sqrt_pos.2 ht0), mul_comm]
      exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    calc heatKernel t x ≤ C * t ^ (-((3 + (0 : ℕ) : ℝ) / 2)) * Real.exp (-(R * siteNorm x / √t)) := h2
      _ ≤ |C| * t * Real.exp (-siteNorm x) := by
        gcongr
        exact le_abs_self C
      _ = |C| * Real.exp (-siteNorm x) * t := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (Real.exp_pos _).le

private theorem exists_interactionKernel_le {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ K : ℝ, ∀ x : Site, x ≠ 0 → interactionKernel ε lam (cutKernel ε R) x ≤ K * Real.exp (-siteNorm x) := by
  obtain ⟨K, hK0, hK⟩ := exists_heatKernel_le hR
  set γ : ℝ := -1 - alphaExp ε / 2 with hγ
  have hγ1 : -1 < γ + 1 := by
    have := hε.2
    rw [hγ, alphaExp]
    linarith
  have hR2 : 0 < R ^ 2 := by positivity
  refine ⟨subordConst ε * (K * ((R ^ 2) ^ (γ + 1 + 1) / (γ + 1 + 1))), fun x hx => ?_⟩
  have hc : ∀ t : ℝ, heatKernel t x * t ^ γ = t ^ γ * heatKernel t x := fun t => mul_comm _ _
  have hi := ((kernelRowSums ε hε).2.1 x hx).1
  rw [interactionKernel_eq hε lam hx]
  simp only [← hγ, hc] at hi ⊢
  have h1 : ∫ t in Ioc 0 (R ^ 2), t ^ γ * heatKernel t x ≤ ∫ t in Ioc 0 (R ^ 2), K * Real.exp (-siteNorm x) * t ^ (γ + 1) := by
    refine setIntegral_mono_on (hi.mono_set Ioc_subset_Ioi_self)
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hR2.le).mp (intervalIntegral.intervalIntegrable_rpow' hγ1)).const_mul _) measurableSet_Ioc
      fun t ht => ?_
    have h2 := mul_le_mul_of_nonneg_left (hK x hx t ht) (Real.rpow_nonneg ht.1.le γ)
    rwa [mul_left_comm, ← Real.rpow_add_one ht.1.ne'] at h2
  have h3 : ∫ t in Ioc 0 (R ^ 2), t ^ (γ + 1) = (R ^ 2) ^ (γ + 1 + 1) / (γ + 1 + 1) := by
    rw [← intervalIntegral.integral_of_le hR2.le, integral_rpow (Or.inl hγ1), Real.zero_rpow (by linarith), sub_zero]
  rw [integral_const_mul, h3] at h1
  calc subordConst ε * ∫ t in Ioc 0 (R ^ 2), t ^ γ * heatKernel t x ≤ subordConst ε * (K * Real.exp (-siteNorm x) * ((R ^ 2) ^ (γ + 1 + 1) / (γ + 1 + 1))) :=
        mul_le_mul_of_nonneg_left h1 (subordConst_pos hε).le
    _ = _ := by ring

/-! ### Polynomial moments -/

private noncomputable def lineWeight (m : ℤ) : ℝ := ((1 + ‖m‖) ^ 2)⁻¹

private theorem lineWeight_nonneg (m : ℤ) : 0 ≤ lineWeight m := by unfold lineWeight; positivity

private theorem summable_lineWeight : Summable lineWeight := by
  have h : Summable fun m : ℤ => 1 / (m : ℝ) ^ 2 := Real.summable_one_div_int_pow.2 one_lt_two
  refine Summable.of_norm_bounded_eventually (g := fun m : ℤ => 1 / (m : ℝ) ^ 2) h ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with m hm
  have hm' : 0 < |(m : ℝ)| := abs_pos.2 (by exact_mod_cast hm)
  rw [Real.norm_of_nonneg (lineWeight_nonneg m), one_div, ← sq_abs (m : ℝ), lineWeight, Int.norm_eq_abs]
  gcongr
  linarith

private theorem summable_siteWeight : Summable fun x : Site => ((1 + siteNorm x) ^ 6)⁻¹ := by
  have h := (summable_lineWeight.mul_of_nonneg (summable_lineWeight.mul_of_nonneg summable_lineWeight lineWeight_nonneg lineWeight_nonneg) lineWeight_nonneg
    fun p => mul_nonneg (lineWeight_nonneg _) (lineWeight_nonneg _)).comp_injective (i := fun m : Site => (m 0, m 1, m 2)) (by
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      funext i
      fin_cases i
      · exact hab.1
      · exact hab.2.1
      · exact hab.2.2)
  have h0 (x : Site) : 0 ≤ siteNorm x := norm_nonneg _
  refine Summable.of_nonneg_of_le (fun x => by have := h0 x; positivity) (fun x => ?_) h
  simp only [Function.comp_apply, lineWeight, ← mul_inv, Int.norm_eq_abs]
  have h1 := KernelBounds.abs_coord_le_siteNorm x
  calc ((1 + siteNorm x) ^ 6)⁻¹ = ((1 + siteNorm x) ^ 2 * ((1 + siteNorm x) ^ 2 * (1 + siteNorm x) ^ 2))⁻¹ := by ring
    _ ≤ _ := by
      gcongr
      · exact h1 0
      · exact h1 1
      · exact h1 2

/-- For `R < ∞` the interaction `J_R` has all polynomial moments. -/
theorem summable_interactionKernel_mul_pow {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {R : ℝ} (hR : 0 < R) (p : ℕ) :
    Summable fun x : Site => |interactionKernel ε lam (cutKernel ε R) x| * (1 + siteNorm x) ^ p := by
  obtain ⟨K, hK⟩ := exists_interactionKernel_le hε lam hR
  have hJ := (isInteractionKernel_cut hε lam (ENNReal.ofReal_pos.2 hR)).2.1
  have hD : cutKernelTop ε (ENNReal.ofReal R) = cutKernel ε R := by simp [cutKernelTop, ENNReal.toReal_ofReal hR.le]
  rw [hD] at hJ
  refine Summable.of_norm_bounded_eventually (g := fun x : Site => |K| * ((p + 6).factorial * Real.exp 1) * ((1 + siteNorm x) ^ 6)⁻¹)
    (summable_siteWeight.mul_left _) ?_
  filter_upwards [(Set.finite_singleton (0 : Site)).compl_mem_cofinite] with x hx
  have hx' : x ≠ 0 := hx
  have h0 : 0 ≤ siteNorm x := norm_nonneg _
  set r := siteNorm x
  have h1 : (1 + r) ^ p * (1 + r) ^ 6 ≤ (p + 6).factorial * (Real.exp 1 * Real.exp r) := by
    have := Real.pow_div_factorial_le_exp (1 + r) (by positivity) (p + 6)
    rwa [div_le_iff₀' (by positivity), pow_add, Real.exp_add] at this
  have h2 : Real.exp (-r) * (1 + r) ^ p ≤ (p + 6).factorial * Real.exp 1 * ((1 + r) ^ 6)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc Real.exp (-r) * (1 + r) ^ p * (1 + r) ^ 6 = Real.exp (-r) * ((1 + r) ^ p * (1 + r) ^ 6) := by ring
      _ ≤ Real.exp (-r) * ((p + 6).factorial * (Real.exp 1 * Real.exp r)) := by gcongr
      _ = (p + 6).factorial * Real.exp 1 * (Real.exp (-r) * Real.exp r) := by ring
      _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [Real.norm_of_nonneg (by positivity), abs_of_nonneg (hJ x hx')]
  calc interactionKernel ε lam (cutKernel ε R) x * (1 + r) ^ p ≤ |K| * Real.exp (-r) * (1 + r) ^ p := by
        gcongr
        exact (hK x hx').trans (by gcongr; exact le_abs_self K)
    _ = |K| * (Real.exp (-r) * (1 + r) ^ p) := by ring
    _ ≤ |K| * ((p + 6).factorial * Real.exp 1 * ((1 + r) ^ 6)⁻¹) := by gcongr
    _ = _ := by ring

end Phi44Eps.Proofs.Sources
