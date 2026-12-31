module

public import SigmaModel.Statements.Pin.Primitive
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Scalar coefficient moment estimates used for recentering (L4623 and L4705–L4707). -/

public section

namespace SigmaModel.PinInputs

open MeasureTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ}

/-- Hölder at two equal exponents. -/
theorem holder_two (hp : 0 < p) {f g : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal (2*p)) μ) (hg : MemLp g (ENNReal.ofReal (2*p)) μ) :
    eLpNorm (fun q => f q*g q) (ENNReal.ofReal p) μ ≤
      eLpNorm f (ENNReal.ofReal (2*p)) μ * eLpNorm g (ENNReal.ofReal (2*p)) μ := by
  let : ENNReal.HolderTriple (ENNReal.ofReal (2*p)) (ENNReal.ofReal (2*p))
      (ENNReal.ofReal p) := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2*p),
      ← ENNReal.ofReal_add (by positivity : 0 ≤ (2*p)⁻¹) (by positivity),
      ← ENNReal.ofReal_inv_of_pos hp]
    congr 1
    field_simp
    norm_num⟩
  exact eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable

theorem sum_moment_le {I E : Type*} [NormedAddCommGroup E] (F : Finset I)
    (f : I → Ω → E) (hp : 1 ≤ p) :
    eLpNorm (fun q => ∑ i ∈ F, f i q) (ENNReal.ofReal p) μ ≤
      ∑ i ∈ F, eLpNorm (f i) (ENNReal.ofReal p) μ := by
  have he : (fun q => ∑ i ∈ F, f i q) = ∑ i ∈ F, f i := by
    funext q
    simp only [Finset.sum_apply]
  rw [he]
  exact eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp)

theorem weighted_moment_le {I : Type*} (F : Finset I)
    (f g : I → Ω → ℝ) (W : I → ℝ) (hp : 1 ≤ p)
    (hW : ∀ i ∈ F, 0 ≤ W i) (hf : ∀ i ∈ F, ∀ q, |f i q| ≤ W i)
    (hmul : ∀ i ∈ F, AEStronglyMeasurable (fun q => f i q * g i q) μ) :
    eLpNorm (fun q => ∑ i ∈ F, f i q*g i q) (ENNReal.ofReal p) μ ≤
      ∑ i ∈ F, ENNReal.ofReal (W i) * eLpNorm (g i) (ENNReal.ofReal p) μ := by
  refine (sum_moment_le F (fun i q => f i q*g i q) hp).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  have he : ∀ q, ‖f i q * g i q‖ ≤ ‖W i * g i q‖ := by
    intro q
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW i hi)]
    exact mul_le_mul_of_nonneg_right (hf i hi q) (abs_nonneg _)
  have h := eLpNorm_mono (p := ENNReal.ofReal p) (hmul i hi) he
  have hw : eLpNorm (fun q => W i * g i q) (ENNReal.ofReal p) μ =
      ENNReal.ofReal (W i) * eLpNorm (g i) (ENNReal.ofReal p) μ := by
    change eLpNorm (W i • g i) (ENNReal.ofReal p) μ = _
    rw [eLpNorm_const_smul]
    simp [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hW i hi)]
  exact h.trans_eq hw

theorem site_moment_of_coord {I : Type*} {n : ℕ}
    (f : Ω → LiftLabel I n → ℝ) (x : I) (V : ℝ) (hp : 1 ≤ p) (_hV : 0 ≤ V)
    (hf : ∀ a, MemLp (fun q => f q (x,a)) (ENNReal.ofReal p) μ)
    (hbound : ∀ a, eLpNorm (fun q => f q (x,a)) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal V) :
    eLpNorm (fun q => liftAtSite (f q) x) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((Fintype.card (Bg.RotPlane n):ℝ)*V) := by
  classical
  have hm : MemLp (fun q => liftAtSite (f q) x) (ENNReal.ofReal p) μ := memLp_piLp_iff.mpr hf
  have hn (q : Ω) : ‖liftAtSite (f q) x‖ ≤ ∑ a, |f q (x,a)| := by
    have he : liftAtSite (f q) x =
        ∑ a : Bg.RotPlane n, f q (x,a) • EuclideanSpace.single a (1:ℝ) := by
      apply PiLp.ext
      intro a
      simp only [liftAtSite, WithLp.ofLp_toLp, WithLp.ofLp_sum, Finset.sum_apply,
        PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
      simp
    rw [he]
    refine (norm_sum_le _ _).trans ?_
    simp [norm_smul, Real.norm_eq_abs]
  refine (eLpNorm_mono (p := ENNReal.ofReal p) hm.aestronglyMeasurable
    (g := fun q => ∑ a, |f q (x,a)|) (fun q => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun a _ => abs_nonneg _)]
    exact hn q
  · refine (sum_moment_le Finset.univ (fun a q => |f q (x,a)|) hp).trans ?_
    have he (a : Bg.RotPlane n) :
        eLpNorm (fun q => |f q (x,a)|) (ENNReal.ofReal p) μ =
          eLpNorm (fun q => f q (x,a)) (ENNReal.ofReal p) μ := by
      simpa only [Real.norm_eq_abs] using (eLpNorm_norm (f := fun q => f q (x,a))
        (p := ENNReal.ofReal p) (μ := μ) (hf a).aestronglyMeasurable)
    simp_rw [he]
    calc
      _ ≤ ∑ _ : Bg.RotPlane n, ENNReal.ofReal V := Finset.sum_le_sum fun a _ => hbound a
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity : 0 ≤ (Fintype.card (Bg.RotPlane n):ℝ)),
          ENNReal.ofReal_natCast]

/-- A coordinate moment is bounded by the maximum of the moments. -/
theorem le_pinSup {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    (μ : Measure Ω) (p : ℝ) (f : I → Ω → E) (a : I) :
    eLpNorm (f a) (ENNReal.ofReal p) μ ≤ pinSup μ p f := by
  unfold pinSup
  exact Finset.le_sup (f := fun b => eLpNorm (f b) (ENNReal.ofReal p) μ)
    (Finset.mem_univ a)

end SigmaModel.PinInputs
