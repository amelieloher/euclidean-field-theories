module

public import Phi44Eps.Defs.S20.Trial
import Phi44Eps.Proofs.S20.Identity.Mean
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Kernels.Levels

/-!
# The mean of the cubic function given `h_0`

Paper `paper/phi44eps.tex`, line 8719. `ψ̄(x)` is an integral over the levels `0 ≤ t ≤ K-1` of the means of `u_t(x)³` for the base `(r_0,k)`. These means are in the class of line 8660 with constants that do not depend on `t`
(`exists_cube_bounds`), and they are measurable in `(t,k)` (`exists_measurable_cube`). So `ψ̄(x)` is in the class too (`polyLipschitz_psiBar`).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Phi44Eps.Proofs.LowerIdentity

variable {B : LowerBlock} (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀)
include hε hε1 hg hr

theorem exists_cube_bounds (x : TorusSite B.N) : ∃ (A : ℝ) (m : ℕ), 0 ≤ A ∧ ∀ t ∈ Icc 0 B.last,
    (∀ k : B.Fld, |∫ k', B.u t k' x ^ 3 ∂B.stepLaw 0 t k| ≤ A * (1 + ‖k‖) ^ m) ∧
      ∀ k k' : B.Fld, |∫ z, B.u t z x ^ 3 ∂B.stepLaw 0 t k - ∫ z, B.u t z x ^ 3 ∂B.stepLaw 0 t k'| ≤ A * (1 + ‖k‖ + ‖k'‖) ^ m * ‖k - k'‖ := by
  have hl := last_nonneg (B := B) hε
  obtain ⟨K, hK, hu⟩ := exists_u_bound hε hε1 hr 0 B.last x
  obtain ⟨A, hA, h⟩ := exists_mean_bounds (N := B.N) hε.le hε1 hg (B.len_pos hr 0) ⟨B.len_pos hr B.last, LowerKernel.len_anti hr hl⟩ 3
  refine ⟨3 * K ^ 3 * A, 3, by positivity, fun t ht => ?_⟩
  have hsub (z z' : B.Fld) : B.u t z x - B.u t z' x = B.u t (z - z') x := by
    simp only [u_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hc : Continuous fun z : B.Fld => B.u t z x ^ 3 := ((continuous_u hε hε1 hr x).comp (continuous_const.prodMk continuous_id)).pow 3
  have hb (z : B.Fld) : |B.u t z x ^ 3| ≤ 3 * K ^ 3 * (1 + ‖z‖) ^ 3 := by
    rw [abs_pow]
    calc |B.u t z x| ^ 3 ≤ (K * (1 + ‖z‖)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) ((hu t ht z).trans (mul_le_mul_of_nonneg_left (by linarith) hK)) 3
      _ = 1 * K ^ 3 * (1 + ‖z‖) ^ 3 := by ring
      _ ≤ _ := by gcongr; norm_num
  have hlip (z z' : B.Fld) : |B.u t z x ^ 3 - B.u t z' x ^ 3| ≤ 3 * K ^ 3 * (1 + ‖z‖ + ‖z'‖) ^ 3 * ‖z - z'‖ := by
    set c := 1 + ‖z‖ + ‖z'‖
    have hc1 : 1 ≤ c := by simp only [c]; linarith [norm_nonneg z, norm_nonneg z']
    have h1 : |B.u t z x| ≤ K * c := (hu t ht z).trans (mul_le_mul_of_nonneg_left (by simp only [c]; linarith [norm_nonneg z']) hK)
    have h2 : |B.u t z' x| ≤ K * c := (hu t ht z').trans (mul_le_mul_of_nonneg_left (by simp only [c]; linarith [norm_nonneg z]) hK)
    have h3 : |B.u t z x - B.u t z' x| ≤ K * ‖z - z'‖ := hsub z z' ▸ hu t ht (z - z')
    have hKc : 0 ≤ K * c := by positivity
    have e : B.u t z x ^ 3 - B.u t z' x ^ 3 = (B.u t z x - B.u t z' x) * (B.u t z x ^ 2 + B.u t z x * B.u t z' x + B.u t z' x ^ 2) := by ring
    have h4 : |B.u t z x ^ 2 + B.u t z x * B.u t z' x + B.u t z' x ^ 2| ≤ 3 * (K * c) ^ 2 := by
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      rw [abs_mul, abs_pow, abs_pow]
      have a1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      have a2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      have a3 := mul_le_mul h1 h2 (abs_nonneg _) hKc
      linarith
    rw [e, abs_mul]
    calc _ ≤ (K * ‖z - z'‖) * (3 * (K * c) ^ 2) := mul_le_mul h3 h4 (abs_nonneg _) (by positivity)
      _ = 3 * K ^ 3 * c ^ 2 * ‖z - z'‖ := by ring
      _ ≤ _ := by gcongr; norm_num
  obtain ⟨h1, h2⟩ := h (fun z => B.u t z x ^ 3) (3 * K ^ 3) hc (by positivity) hb (B.len t) ⟨LowerKernel.len_anti hr ht.2, LowerKernel.len_anti hr ht.1⟩
  exact ⟨fun k => (h1 k).2, h2 hlip⟩

theorem exists_measurable_cube (x : TorusSite B.N) : ∃ y : ℝ → B.Fld → ℝ, Measurable (Function.uncurry y) ∧
    ∀ t ∈ Icc 0 B.last, ∀ k : B.Fld, y t k = ∫ k', B.u t k' x ^ 3 ∂B.stepLaw 0 t k := by
  have hl := last_nonneg (B := B) hε
  have hmem : B.len B.last ∈ Ioc 0 (B.len 0) := ⟨B.len_pos hr B.last, LowerKernel.len_anti hr hl⟩
  let L : ℝ → ℝ := fun r => Real.log (B.r₀ / r)
  have hL : Measurable L := Real.measurable_log.comp (measurable_const.div measurable_id)
  have hlog (t : ℝ) : L (B.len t) = t := by
    simp only [L]
    rw [LowerBlock.len, div_mul_eq_div_div, div_self hr.ne', one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hf : Measurable (Function.uncurry fun (r : ℝ) (z : B.Fld) => B.u (L r) z x ^ 3) :=
    ((continuous_u hε hε1 hr x).measurable.comp ((hL.comp measurable_fst).prodMk measurable_snd)).pow_const 3
  have h := measurable_mean (N := B.N) hε.le hε1 hg (B.len_pos hr 0) hmem hf
  refine ⟨fun t k => ∫ z, B.u (L (projIcc (B.len B.last) (B.len 0) hmem.2 (B.len t))) z x ^ 3
    ∂torusObsLaw B.N B.ε B.g B.lam (projIcc (B.len B.last) (B.len 0) hmem.2 (B.len t)) (.ofReal (B.len 0)) k,
    h.comp (((continuous_len B).measurable.comp measurable_fst).prodMk measurable_snd), fun t ht k => ?_⟩
  have e : (projIcc (B.len B.last) (B.len 0) hmem.2 (B.len t) : ℝ) = B.len t := by
    rw [projIcc_of_mem hmem.2 ⟨LowerKernel.len_anti hr ht.2, LowerKernel.len_anti hr ht.1⟩]
  simp only [e, hlog]
  rfl

theorem polyLipschitz_psiBar (x : TorusSite B.N) : PolyLipschitz fun k => B.psiBar k x := by
  have hl := last_nonneg (B := B) hε
  obtain ⟨A, m, hA, h⟩ := exists_cube_bounds hε hε1 hg hr x
  obtain ⟨y, hy, hye⟩ := exists_measurable_cube hε hε1 hg hr x
  have hσ := continuous_sigma (B := B) hε hr
  have hσi : IntervalIntegrable (fun t => |B.σ t|) volume 0 B.last := hσ.abs.intervalIntegrable _ _
  have hi (k : B.Fld) : IntervalIntegrable (fun t => B.σ t * ∫ k', B.u t k' x ^ 3 ∂B.stepLaw 0 t k) volume 0 B.last := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl] at hσi ⊢
    refine IntegrableOn.congr_fun ((hσi.mul_const (A * (1 + ‖k‖) ^ m)).mono' (f := fun t => B.σ t * y t k) (hσ.measurable.mul (hy.comp measurable_prodMk_right)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht => ?_))) (fun t ht => ?_) measurableSet_Ioc
    · rw [hye t (Ioc_subset_Icc_self ht), norm_mul]
      exact mul_le_mul_of_nonneg_left ((h t (Ioc_subset_Icc_self ht)).1 k) (abs_nonneg _)
    · rw [hye t (Ioc_subset_Icc_self ht)]
  refine ⟨(∫ t in (0 : ℝ)..B.last, |B.σ t|) * A, m, fun k k' => ?_⟩
  have hS : 0 ≤ ∫ t in (0 : ℝ)..B.last, |B.σ t| := intervalIntegral.integral_nonneg hl fun t _ => abs_nonneg _
  change |B.psiBar k x - B.psiBar k' x| ≤ _
  rw [LowerBlock.psiBar, LowerBlock.psiBar, ← mul_sub, ← intervalIntegral.integral_sub (hi k) (hi k'), abs_mul]
  have h1 : |∫ t in (0 : ℝ)..B.last, (B.σ t * ∫ z, B.u t z x ^ 3 ∂B.stepLaw 0 t k - B.σ t * ∫ z, B.u t z x ^ 3 ∂B.stepLaw 0 t k')| ≤
      (∫ t in (0 : ℝ)..B.last, |B.σ t|) * (A * (1 + ‖k‖ + ‖k'‖) ^ m * ‖k - k'‖) := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.norm_integral_le_of_norm_le (E := ℝ) (μ := volume) hl (Filter.Eventually.of_forall fun t ht => ?_) (hσi.mul_const _)
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left ((h t (Ioc_subset_Icc_self ht)).2 k k') (abs_nonneg _)
  have h2 : |(-(1 / 3) : ℝ)| ≤ 1 := by norm_num [abs_of_nonneg]
  refine (mul_le_mul h2 h1 (abs_nonneg _) zero_le_one).trans_eq ?_
  ring

end Phi44Eps.Proofs.LowerIdentity
