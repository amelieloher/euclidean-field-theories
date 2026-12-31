module

public import SigmaModel.Proofs.Screen.Fixing.Coordinates
import SigmaModel.Proofs.Screen.Fixing.Scalar
import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Pasting scalar tests with exterior coefficients
A finite measurable choice of fibre tests is approximated by smooth tests in
the integrated dual functional for `ScreenFixDual`, L5820–L5822.
-/

public section

open MeasureTheory Filter
open scoped ENat Topology

namespace SigmaModel.ScreenFixing

open Bg FormCalc

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}

/-- Pointwise integrand of the scalar dual functional. -/
@[expose] noncomputable def testIntegrand (w : ι → ℝ) (G : Config ι n → ℝ)
    (a : Smooth ℝ ι n 0) (q : Config ι n) : ℝ :=
  2 * G q * a.val q default - (a.val q default) ^ 2 - ∑ D, (a.ext w q D) ^ 2

theorem continuous_testIntegrand {w : ι → ℝ} {G : Config ι n → ℝ}
    (hG : Continuous G) (a : Smooth ℝ ι n 0) : Continuous (testIntegrand w G a) := by
  have ha := (SmoothFormClass.proof ℝ ι n 0 a w).2.1
  have hd : Continuous (a.ext w) := by
    rw [← Smooth.val_d]
    exact (SmoothFormClass.proof ℝ ι n 1 _ w).2.1
  exact (((continuous_const.mul hG).mul ((continuous_apply _).comp ha)).sub
    (((continuous_apply _).comp ha).pow _)).sub
      (continuous_finsetSum _ fun D _ => ((continuous_apply D).comp hd).pow _)

private noncomputable def pasteTests (a : κ → Smooth ℝ ι n 0)
    (b : κ → (ι → Amb n) → ℝ) (hb : ∀ i, ContDiff ℝ smoothOrder (b i)) : Smooth ℝ ι n 0 :=
  scalarForm (fun u => ∑ i, b i u * scalarFun (a i) u)
    (by simpa only [Finset.sum_apply, Pi.mul_apply] using
      (ContDiff.sum (s := Finset.univ) fun i _ => (hb i).mul (scalarFun_smooth (a i))))

private theorem pasteTests_val (a : κ → Smooth ℝ ι n 0)
    (b : κ → (ι → Amb n) → ℝ) (hb : ∀ i, ContDiff ℝ smoothOrder (b i)) (q : Config ι n) :
    (pasteTests a b hb).val q default = ∑ i, b i (ambient q) * (a i).val q default := by
  simp only [pasteTests, scalarFun_val, scalarForm_fun]

private theorem pasteTests_ext (w : ι → ℝ) (a : κ → Smooth ℝ ι n 0)
    (b : κ → (ι → Amb n) → ℝ) (hb : ∀ i, ContDiff ℝ smoothOrder (b i)) (q : Config ι n)
    (D : Idx ι n 1) (hz : w (D 0).1 ≠ 0 →
      ∀ i, fderiv ℝ (b i) (ambient q) (frame q (D 0)) = 0) :
    (pasteTests a b hb).ext w q D = ∑ i, b i (ambient q) * (a i).ext w q D := by
  simp only [pasteTests, scalarFun_ext, scalarForm_fun]
  by_cases hw : w (D 0).1 = 0
  · simp [hw]
  have hd (i : κ) := ((hb i).differentiable (by simp) (ambient q)).hasFDerivAt.mul
    ((scalarFun_smooth (a i)).differentiable (by simp) (ambient q)).hasFDerivAt
  have hs := HasFDerivAt.sum (u := Finset.univ) (fun i _ => hd i)
  have hfun : (fun u => ∑ i, b i u * scalarFun (a i) u) = ∑ i, b i * scalarFun (a i) := by
    funext u
    simp
  rw [hfun, hs.fderiv, _root_.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [hz hw i, mul_left_comm]

private theorem paste_sum_bound (b c : κ → ℝ) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ‖∑ i, b i * c i‖ ≤ ∑ i, ‖c i‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _)).trans_eq (one_mul _))

private theorem tendsto_paste_sum [DecidableEq κ] (b : ℕ → κ → ℝ) (c : κ → ℝ) (j : κ)
    (hb : ∀ i, Tendsto (fun k => b k i) atTop (𝓝 (if i = j then 1 else 0))) :
    Tendsto (fun k => ∑ i, b k i * c i) atTop (𝓝 (c j)) := by
  classical
  have ht := tendsto_finsetSum Finset.univ fun i _ => (hb i).mul_const (c i)
  simpa [ite_mul] using ht

/-- Passing smooth exterior coefficients to the indicators of a finite selector. -/
theorem pasted_dual_le [DecidableEq κ] (ν : Measure (Config ι n)) [IsFiniteMeasure ν]
    (w : ι → ℝ) {G : Config ι n → ℝ} (hG : Continuous G)
    (a : κ → Smooth ℝ ι n 0) (σ : Config ι n → κ)
    (b : ℕ → κ → (ι → Amb n) → ℝ) (hb : ∀ k i, ContDiff ℝ smoothOrder (b k i))
    (hbound : ∀ k i q, ‖b k i (ambient q)‖ ≤ 1)
    (hfreeze : ∀ k i q (D : Idx ι n 1), w (D 0).1 ≠ 0 →
      fderiv ℝ (b k i) (ambient q) (frame q (D 0)) = 0)
    (hlim : ∀ᵐ q ∂ν, ∀ i, Tendsto (fun k => b k i (ambient q)) atTop
      (𝓝 (if i = σ q then 1 else 0)))
    (upper : ℝ) (hupper : ∀ A : Smooth ℝ ι n 0,
      fibreDual ν w (fun q => funArr (G q)) A ≤ upper) :
    (∫ q, testIntegrand w G (a (σ q)) q ∂ν) ≤ upper := by
  let A k := pasteTests a (b k) (hb k)
  have ha k q := pasteTests_val a (b k) (hb k) q
  have hd k q D := pasteTests_ext w a (b k) (hb k) q D (fun hz i => hfreeze k i q D hz)
  let M := fun q => ∑ i, ‖(a i).val q default‖
  let N := fun q D => ∑ i, ‖(a i).ext w q D‖
  have hM : Continuous M := continuous_finsetSum _ fun i _ =>
    ((continuous_apply _).comp (SmoothFormClass.proof ℝ ι n 0 (a i) w).2.1).norm
  have hN (D : Idx ι n 1) : Continuous (fun q => N q D) := by
    apply continuous_finsetSum
    intro i _
    rw [← Smooth.val_d]
    exact ((continuous_apply D).comp (SmoothFormClass.proof ℝ ι n 1 _ w).2.1).norm
  let C := fun q => 2 * ‖G q‖ * M q + M q ^ 2 + ∑ D, N q D ^ 2
  have hC : Integrable C ν :=
    ((((continuous_const.mul hG.norm).mul hM).add (hM.pow 2)).add
      (continuous_finsetSum _ fun D _ => (hN D).pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hdom k q : ‖testIntegrand w G (A k) q‖ ≤ C q := by
    have hval : ‖(A k).val q default‖ ≤ M q :=
      (ha k q).symm ▸ paste_sum_bound _ _ (fun i => hbound k i q)
    have hext (D : Idx ι n 1) : ‖(A k).ext w q D‖ ≤ N q D :=
      (hd k q D).symm ▸ paste_sum_bound _ _ (fun i => hbound k i q)
    unfold testIntegrand C
    calc
      _ ≤ ‖2 * G q * (A k).val q default‖ + ‖(A k).val q default ^ 2‖ +
          ∑ D, ‖(A k).ext w q D ^ 2‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sum_le _ _))
      _ ≤ _ := by
        simp only [norm_mul, norm_pow, Real.norm_ofNat]
        exact add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hval (mul_nonneg (by norm_num) (norm_nonneg _)))
          (pow_le_pow_left₀ (norm_nonneg _) hval _))
          (Finset.sum_le_sum fun D _ => pow_le_pow_left₀ (norm_nonneg _) (hext D) _)
  have hconv : ∀ᵐ q ∂ν, Tendsto (fun k => testIntegrand w G (A k) q) atTop
      (𝓝 (testIntegrand w G (a (σ q)) q)) := by
    filter_upwards [hlim] with q hq
    have hv : Tendsto (fun k => (A k).val q default) atTop (𝓝 ((a (σ q)).val q default)) := by
      simpa only [A, ha] using tendsto_paste_sum _ _ (σ q) hq
    have he (D : Idx ι n 1) : Tendsto (fun k => (A k).ext w q D) atTop
        (𝓝 ((a (σ q)).ext w q D)) := by
      simpa only [A, hd] using tendsto_paste_sum _ _ (σ q) hq
    exact (((tendsto_const_nhds (x := 2 * G q)).mul hv).sub (hv.pow 2)).sub
      (tendsto_finsetSum _ fun D _ => (he D).pow 2)
  have hdc := tendsto_integral_of_dominated_convergence C
    (fun k => (continuous_testIntegrand hG (A k)).aestronglyMeasurable) hC
    (fun k => Eventually.of_forall (hdom k)) hconv
  exact le_of_tendsto hdc (Eventually.of_forall fun k =>
    (fibreDual_integral ν w hG (A k)) ▸ hupper (A k))

end SigmaModel.ScreenFixing
