module

public import KPZ.Statements.Sec05.Gauss
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
The bounded-potential quadratic form on Gaussian jets extends from the smooth core
to its closure, as used in the proof of Lemma 5.5.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem gaussianForm_continuous_smul (W : Lp ℝ ⊤ μ) :
    Continuous (fun f : Lp ℝ 2 μ => (W • f : Lp ℝ 2 μ)) := by
  refine (LipschitzWith.of_dist_le_mul (K := ‖W‖₊) fun x y => ?_).continuous
  have he : (W • x : Lp ℝ 2 μ) - W • y = W • (x - y) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, Lp.add_smul, Lp.smul_neg]
  rw [dist_eq_norm, dist_eq_norm, he]
  exact Lp.norm_smul_le W (x - y)

private theorem gaussianForm_weightedSq {w : α → ℝ} (hw : MemLp w ⊤ μ)
    (u : Lp ℝ 2 μ) :
    Integrable (fun x => w x * u x ^ 2) μ ∧
      (∫ x, w x * u x ^ 2 ∂μ) = inner ℝ (hw.toLp w • u : Lp ℝ 2 μ) u := by
  let W := hw.toLp w
  have hS := Lp.coeFn_lpSMul W u (r := 2)
  have he : (fun x => inner ℝ ((W • u : Lp ℝ 2 μ) x) (u x)) =ᵐ[μ]
      fun x => w x * u x ^ 2 := by
    filter_upwards [hw.coeFn_toLp, hS] with x hx hSx
    rw [hSx, Pi.smul_apply', smul_eq_mul, hx]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  exact ⟨(L2.integrable_inner (W • u : Lp ℝ 2 μ) u).congr he,
    (integral_congr_ae (Filter.EventuallyEq.symm he)).trans (L2.inner_def _ _).symm⟩

private theorem gaussianForm_integralNormSq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (u : Lp F 2 μ) :
    Integrable (fun x => ‖u x‖ ^ 2) μ ∧ (∫ x, ‖u x‖ ^ 2 ∂μ) = ‖u‖ ^ 2 := by
  constructor
  · simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) u u
  · rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]

private noncomputable def gaussianJetCoord {n : ℕ} (i : Fin n) :
    Lp (Fin n → Plane) 2 μ →L[ℝ] Lp Plane 2 μ :=
  (ContinuousLinearMap.proj i).compLpL 2 μ

private theorem gaussianJetCoord_ae {n : ℕ} (i : Fin n)
    (p : Lp (Fin n → Plane) 2 μ) :
    (fun Y => gaussianJetCoord i p Y) =ᵐ[μ] fun Y => p Y i := by
  let L : (Fin n → Plane) →L[ℝ] Plane := ContinuousLinearMap.proj i
  exact L.coeFn_compLpL p

/-- A bounded real weight gives a continuous form on the Gaussian value and gradient jets. -/
public theorem gaussianJetForm_continuous {n : ℕ} {w : (Fin n → Plane) → ℝ}
    (hw : MemLp w ⊤ (stdGaussianConfig n)) :
    Continuous (fun q : GaussianJet n =>
      ∫ Y, (w Y * q.1 Y ^ 2 - ∑ i, ‖q.2 Y i‖ ^ 2) ∂stdGaussianConfig n) := by
  have hcoord (i : Fin n) (p : Lp (Fin n → Plane) 2 (stdGaussianConfig n)) :
      Integrable (fun Y => ‖p Y i‖ ^ 2) (stdGaussianConfig n) ∧
        (∫ Y, ‖p Y i‖ ^ 2 ∂stdGaussianConfig n) = ‖gaussianJetCoord i p‖ ^ 2 := by
    have H := gaussianForm_integralNormSq (gaussianJetCoord i p)
    have he := (gaussianJetCoord_ae i p).mono (fun _ hx => congrArg (fun z : Plane => ‖z‖ ^ 2) hx)
    exact ⟨H.1.congr he, (integral_congr_ae (Filter.EventuallyEq.symm he)).trans H.2⟩
  have he (q : GaussianJet n) :
      (∫ Y, (w Y * q.1 Y ^ 2 - ∑ i, ‖q.2 Y i‖ ^ 2) ∂stdGaussianConfig n) =
        inner ℝ (hw.toLp w • q.1 : Lp ℝ 2 (stdGaussianConfig n)) q.1 -
          ∑ i, ‖gaussianJetCoord i q.2‖ ^ 2 := by
    have hsum : Integrable (fun Y => ∑ i, ‖q.2 Y i‖ ^ 2) (stdGaussianConfig n) :=
      integrable_finsetSum _ (fun i _ => (hcoord i q.2).1)
    rw [integral_sub (gaussianForm_weightedSq hw q.1).1 hsum,
      (gaussianForm_weightedSq hw q.1).2,
      integral_finsetSum _ (fun i _ => (hcoord i q.2).1)]
    simp only [(hcoord _ _).2]
  simp only [he]
  exact (((gaussianForm_continuous_smul (hw.toLp w)).comp continuous_fst).inner
    continuous_fst).sub (continuous_finsetSum _ fun i _ =>
      ((gaussianJetCoord i).continuous.comp continuous_snd).norm.pow 2)

/-- The value term in the Gaussian form is continuous in the jet norm. -/
public theorem gaussianJetValueSq_continuous (n : ℕ) :
    Continuous (fun q : GaussianJet n => ∫ Y, q.1 Y ^ 2 ∂stdGaussianConfig n) := by
  have he (q : GaussianJet n) :
      (∫ Y, q.1 Y ^ 2 ∂stdGaussianConfig n) = ‖q.1‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (gaussianForm_integralNormSq q.1).2
  simp only [he]
  exact continuous_fst.norm.pow 2

end KPZ
