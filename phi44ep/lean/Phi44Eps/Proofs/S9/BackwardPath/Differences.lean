module

public import Phi44Eps.Statements.S5.KernelStatements
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Phi44Eps.Proofs.S9.BackwardPath.Blend
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Lattice differences of the restriction of a smooth function

For the restriction `y ↦ f(ty)` of a `C²` function `f` on `ℝ³` to `ℤ³`, a difference of order `k ≤ 2` at `x` is at most `t^k |D^k f(ξ)|` for a point `ξ` with `|ξ - tx| ≤ kt`. It is used for the noise on `ℤ³` in the paper's Lemma 9.11
(`paper/phi44eps.tex`, line 3240).
-/

public section

open Set
open scoped Topology

namespace Phi44Eps.Proofs.BackPath

private theorem exists_mean {f : Space → ℝ} (hf : Differentiable ℝ f) {t : ℝ} (ht : 0 ≤ t) (w : Space) (i : Fin 3) :
    ∃ ξ, ‖ξ - w‖ ≤ t ∧ f (w + t • EuclideanSpace.single i 1) - f w = t * fderiv ℝ f ξ (EuclideanSpace.single i 1) := by
  set e : Space := EuclideanSpace.single i 1 with he
  have he1 : ‖e‖ = 1 := by simp [he]
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => f (w + (s * t) • e)) (t * fderiv ℝ f (w + (s * t) • e) e) s := by
    have h1 : HasDerivAt (fun s : ℝ => w + (s * t) • e) (t • e) s := by
      have := (((hasDerivAt_id s).mul_const t).smul_const e).const_add w
      simpa using this
    have h2 := (hf (w + (s * t) • e)).hasFDerivAt.comp_hasDerivAt s h1
    rw [map_smul, smul_eq_mul] at h2
    exact h2
  obtain ⟨s, hs, h⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => f (w + (s * t) • e)) (fun s => t * fderiv ℝ f (w + (s * t) • e) e) one_pos (fun s _ => (hd s).continuousAt.continuousWithinAt) fun s _ => hd s
  refine ⟨w + (s * t) • e, ?_, ?_⟩
  · rw [add_sub_cancel_left, norm_smul, he1, mul_one, Real.norm_of_nonneg (mul_nonneg hs.1.le ht)]
    exact mul_le_of_le_one_left ht hs.2.le
  · rw [h]
    simp

/-- **Differences and derivatives.** -/
theorem exists_iteratedLatticeDiff_le {f : Space → ℝ} (hf : ContDiff ℝ 2 f) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : k ≤ 2) (i : Fin k → Fin 3) (x : Site) :
    ∃ ξ, ‖ξ - t • siteToSpace x‖ ≤ 2 * t ∧ |iteratedLatticeDiff (List.ofFn i) (fun y => f (t • siteToSpace y)) x| ≤ t ^ k * ‖iteratedFDeriv ℝ k f ξ‖ := by
  have hshift (j : Fin 3) (y : Site) : t • siteToSpace (y + Pi.single j 1) = t • siteToSpace y + t • EuclideanSpace.single j 1 := by
    rw [siteToSpace_add_single, smul_add]
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  match k, hk, i with
  | 0, _, i => exact ⟨t • siteToSpace x, by simpa using ht, by simp [iteratedLatticeDiff]⟩
  | 1, _, i =>
    obtain ⟨ξ, h1, h2⟩ := exists_mean hdf ht (t • siteToSpace x) (i 0)
    refine ⟨ξ, h1.trans (by linarith), ?_⟩
    have e1 : iteratedLatticeDiff (List.ofFn i) (fun y => f (t • siteToSpace y)) x = f (t • siteToSpace x + t • EuclideanSpace.single (i 0) 1) - f (t • siteToSpace x) := by
      rw [← hshift]
      rfl
    rw [e1, h2, abs_mul, abs_of_nonneg ht, pow_one]
    refine mul_le_mul_of_nonneg_left ?_ ht
    have h3 := abs_coordDeriv_le i f ξ
    rw [coordDeriv_succ (n := 2) hf (by exact_mod_cast two_pos)] at h3
    exact h3
  | 2, _, i =>
    let g : Space → ℝ := fun w => f (w + t • EuclideanSpace.single (i 1) 1) - f w
    have hg : Differentiable ℝ g := (hdf.comp (differentiable_id.add_const _)).sub hdf
    obtain ⟨ξ, h1, h2⟩ := exists_mean hg ht (t • siteToSpace x) (i 0)
    let F : Space → ℝ := fun w => fderiv ℝ f w (EuclideanSpace.single (i 0) 1)
    have hF : Differentiable ℝ F := by
      have h3 : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.1 (by exact_mod_cast hf : ContDiff ℝ (1 + 1) f)).2.2
      exact (h3.clm_apply contDiff_const).differentiable one_ne_zero
    obtain ⟨ξ', h3, h4⟩ := exists_mean hF ht ξ (i 1)
    refine ⟨ξ', by linarith [norm_sub_le_norm_sub_add_norm_sub ξ' ξ (t • siteToSpace x)], ?_⟩
    have e1 : iteratedLatticeDiff (List.ofFn i) (fun y => f (t • siteToSpace y)) x = g (t • siteToSpace x + t • EuclideanSpace.single (i 0) 1) - g (t • siteToSpace x) := by
      simp only [g]
      rw [← hshift, ← hshift, ← hshift]
      rfl
    have e2 : fderiv ℝ g ξ (EuclideanSpace.single (i 0) 1) = F (ξ + t • EuclideanSpace.single (i 1) 1) - F ξ := by
      have h5 : HasFDerivAt g (fderiv ℝ f (ξ + t • EuclideanSpace.single (i 1) 1) - fderiv ℝ f ξ) ξ :=
        ((hasFDerivAt_comp_add_right (t • EuclideanSpace.single (i 1) 1)).2 (hdf _).hasFDerivAt).sub (hdf ξ).hasFDerivAt
      rw [h5.fderiv]
      rfl
    have h6 : |fderiv ℝ F ξ' (EuclideanSpace.single (i 1) 1)| ≤ ‖iteratedFDeriv ℝ 2 f ξ'‖ := by
      have h7 := abs_coordDeriv_le ![i 1, i 0] f ξ'
      rw [coordDeriv_succ (n := 2) hf (by exact_mod_cast one_lt_two)] at h7
      have e3 : coordDeriv (Fin.tail ![i 1, i 0]) f = F := by
        funext w
        rw [coordDeriv_succ (n := 2) hf (by exact_mod_cast two_pos)]
        rfl
      rwa [e3] at h7
    rw [e1, h2, e2, h4, ← mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg ht ht), pow_two]
    exact mul_le_mul_of_nonneg_left h6 (mul_nonneg ht ht)

end Phi44Eps.Proofs.BackPath
