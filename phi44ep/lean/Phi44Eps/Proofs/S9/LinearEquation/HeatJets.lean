module

public import Phi44Eps.Defs.S1112.ContinuumKernels
public import Phi44Eps.Proofs.S10.Calculus.Tests
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The derivatives of the heat kernel up to order four

Paper `paper/phi44eps.tex`, line 3270: the function `Q_r ∂^{|I|+1}W̄` is a smooth function, and its derivatives of order at most two are values of `∂^{|I|+1}W̄` at derivatives of the heat kernel. These are again multiples of functions with
two bounded derivatives, so derivatives of order four are needed (`hasJet_heatRow`).
-/

public section

open scoped ContDiff
open Finset

namespace Phi44Eps.Proofs.LinearEq

open KernelNorm

private theorem jet_quadratic (z : Space) (i : ℕ) (h1 : 1 ≤ i) : ‖iteratedFDeriv ℝ i (fun z : Space => -(‖z‖ ^ 2 / 4)) z‖ ≤ (1 + ‖z‖) ^ i := by
  let f : Space → ℝ := fun z => -(‖z‖ ^ 2 / 4)
  have hd : fderiv ℝ f = fun x => (-(1 / 2 : ℝ) • (innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ)) x := by
    funext x
    have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 4 : ℝ)).neg)
    have h' : HasFDerivAt f (-((1 / 4 : ℝ) • ((2 : ℕ) • (innerSL ℝ x)))) x := by
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      simp only [f, Pi.neg_apply]
      ring
    rw [h'.fderiv]
    ext v
    simp
    ring
  have hn0 : 0 ≤ ‖z‖ := norm_nonneg z
  change ‖iteratedFDeriv ℝ i f z‖ ≤ _
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv, hd]
  rcases j with _ | j
  · rw [norm_iteratedFDeriv_zero]
    simp only [smul_apply, norm_smul, innerSL_apply_norm]
    norm_num
    linarith
  · rw [← norm_iteratedFDeriv_fderiv]
    have h2 : fderiv ℝ (fun x : Space => (-(1 / 2 : ℝ) • (innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ)) x) = fun _ => -(1 / 2 : ℝ) • (innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ) := by
      funext x
      exact ContinuousLinearMap.fderiv _
    rw [h2]
    rcases j with _ | j
    · rw [norm_iteratedFDeriv_zero, norm_smul]
      have h3 := norm_innerSL_le (E := Space) ℝ
      have h4 : (1 : ℝ) ≤ (1 + ‖z‖) ^ (0 + 1 + 1) := one_le_pow₀ (by linarith)
      have h5 : ‖(-(1 / 2) : ℝ)‖ ≤ 1 := by norm_num
      calc _ ≤ 1 * ‖(innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ)‖ := mul_le_mul_of_nonneg_right h5 (ContinuousLinearMap.opNorm_nonneg _)
        _ ≤ 1 := (one_mul _).trans_le h3
        _ ≤ _ := h4
    · rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
      positivity

/-- **The derivatives of the heat kernel** at the length one. -/
theorem exists_heat_jets : ∃ C : ℝ, 0 < C ∧ ∀ (z : Space) (k : ℕ), k ≤ 4 → ‖iteratedFDeriv ℝ k (spaceHeatKernel 1) z‖ ≤ C * Real.exp (-‖z‖) := by
  let f : Space → ℝ := fun z => -(‖z‖ ^ 2 / 4)
  have hf : ContDiff ℝ 4 f := ((contDiff_id.norm_sq ℝ).div_const 4).neg
  set G : ℝ := (4 * Real.pi * 1 ^ 2) ^ (-(3 / 2) : ℝ) with hG
  have hG0 : 0 < G := by positivity
  have hK : spaceHeatKernel 1 = fun z => G • Real.exp (f z) := by
    funext z
    simp only [spaceHeatKernel, f, smul_eq_mul, hG]
    norm_num
  refine ⟨G * (24 * Real.exp 25), by positivity, fun z k hk => ?_⟩
  have hn0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hE (i : ℕ) (_ : i ≤ k) : ‖iteratedFDeriv ℝ i Real.exp (f z)‖ ≤ Real.exp (f z) := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h := norm_iteratedFDeriv_comp_le (N := 4) Real.contDiff_exp hf (by exact_mod_cast hk) z hE fun i h1 _ => jet_quadratic z i h1
  have h1 : (k.factorial : ℝ) ≤ 24 := by interval_cases k <;> norm_num [Nat.factorial]
  have h2 : (1 + ‖z‖) ^ k ≤ Real.exp (4 * ‖z‖) := by
    calc _ ≤ (1 + ‖z‖) ^ 4 := pow_le_pow_right₀ (by linarith) hk
      _ ≤ Real.exp ‖z‖ ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ‖z‖]) 4
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : Real.exp (f z) * Real.exp (4 * ‖z‖) ≤ Real.exp 25 * Real.exp (-‖z‖) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    simp only [f]
    nlinarith [sq_nonneg (‖z‖ - 10)]
  have hexp : ContDiff ℝ 4 fun z => Real.exp (f z) := Real.contDiff_exp.comp hf
  have h4 : iteratedFDeriv ℝ k (spaceHeatKernel 1) z = G • iteratedFDeriv ℝ k (fun z => Real.exp (f z)) z := by
    rw [hK]
    exact iteratedFDeriv_const_smul_apply' (hexp.contDiffAt.of_le (by exact_mod_cast hk))
  rw [h4, norm_smul, Real.norm_of_nonneg hG0.le, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) hG0.le
  calc _ ≤ 24 * Real.exp (f z) * Real.exp (4 * ‖z‖) := by gcongr
    _ = 24 * (Real.exp (f z) * Real.exp (4 * ‖z‖)) := by ring
    _ ≤ _ := by rw [mul_assoc]; gcongr

theorem contDiff_heat_nat (n : ℕ) : ContDiff ℝ n (spaceHeatKernel 1) := by
  unfold spaceHeatKernel
  exact contDiff_const.mul (((contDiff_id.norm_sq ℝ).div_const _).neg.exp)

private theorem row_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (n m : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}, ContDiff ℝ (n + m : ℕ) f → ∀ e : Fin m → E,
    ContDiff ℝ n (fun x => iteratedFDeriv ℝ m f x e) ∧ ∀ x, ‖iteratedFDeriv ℝ n (fun x => iteratedFDeriv ℝ m f x e) x‖ ≤ (∏ i, ‖e i‖) * ‖iteratedFDeriv ℝ (n + m) f x‖ := by
  induction m with
  | zero =>
    intro F _ _ f hf e
    simp only [iteratedFDeriv_zero_apply, univ_eq_empty, prod_empty, one_mul]
    exact ⟨hf, fun x => le_rfl⟩
  | succ m ih =>
    intro F _ _ f hf e
    have h1 : ContDiff ℝ (n + m : ℕ) (fderiv ℝ f) := hf.fderiv_right (by norm_cast)
    obtain ⟨h2, h3⟩ := ih h1 (Fin.init e)
    simp only [iteratedFDeriv_succ_apply_right]
    refine ⟨h2.clm_apply contDiff_const, fun x => (norm_iteratedFDeriv_clm_apply_const h2.contDiffAt le_rfl).trans ?_⟩
    rw [Fin.prod_univ_castSucc, mul_comm (∏ i, _), mul_assoc, ← add_assoc, ← norm_iteratedFDeriv_fderiv]
    exact mul_le_mul_of_nonneg_left (h3 x) (norm_nonneg _)

/-- The derivative of order `m` of the heat kernel in the directions `e`, as a function of the second point. -/
@[expose] noncomputable def heatRow (z : Space) {m : ℕ} (e : Fin m → Space) (w : Space) : ℝ := iteratedFDeriv ℝ m (spaceHeatKernel 1) (z - w) e

theorem contDiff_heatRow (z : Space) {m : ℕ} (e : Fin m → Space) : ContDiff ℝ 2 (heatRow z e) :=
  (row_bound 2 m (contDiff_heat_nat (2 + m)) e).1.comp (contDiff_const.sub contDiff_id)

/-- The derivatives of order at most two of `heatRow`, for `m ≤ 2`. -/
theorem hasJet_heatRow {C : ℝ} (hC : ∀ (z : Space) (k : ℕ), k ≤ 4 → ‖iteratedFDeriv ℝ k (spaceHeatKernel 1) z‖ ≤ C * Real.exp (-‖z‖)) (z : Space) {m : ℕ} (hm : m ≤ 2) (e : Fin m → Space) (w : Space) :
    HasJet (C * Real.exp (-‖z - w‖) * ∏ i, ‖e i‖) (heatRow z e) w := by
  intro k hk
  let G : Space → ℝ := fun x => iteratedFDeriv ℝ m (spaceHeatKernel 1) x e
  have h2 (x : Space) : ‖iteratedFDeriv ℝ k G x‖ ≤ C * Real.exp (-‖x‖) * ∏ i, ‖e i‖ := by
    refine ((row_bound k m (contDiff_heat_nat (k + m)) e).2 x).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x _ (by omega)) (prod_nonneg fun _ _ => norm_nonneg _)
  have h3 : heatRow z e = fun w => (G ∘ LinearIsometryEquiv.neg ℝ) (w - z) := by
    funext w
    simp only [heatRow, G, Function.comp_apply, LinearIsometryEquiv.coe_neg, neg_sub]
  rw [h3, iteratedFDeriv_comp_sub, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  simpa using h2 (z - w)

end Phi44Eps.Proofs.LinearEq
