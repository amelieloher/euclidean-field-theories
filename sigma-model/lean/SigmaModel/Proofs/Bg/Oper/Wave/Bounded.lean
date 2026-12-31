module

public import SigmaModel.Statements.Bg.Oper.Spectrum
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# `SpectrumBoundedWave.Stmt`

The bounded exponential group for L7402–L7407. The difference estimate follows by
differentiating the product with one time running forwards and the other backwards.
-/

public section

namespace SigmaModel.Bg
namespace SpectrumBoundedWave

open NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private noncomputable def wave (t : ℝ) (A : V →L[ℂ] V) : V →L[ℂ] V :=
  exp ((Complex.I * (t : ℂ)) • A)

private theorem wave_isometry {A : V →L[ℂ] V} (hA : IsSelfAdjoint A) (t : ℝ) :
    Isometry (wave t A) := by
  let _ : NormedAlgebra ℚ (V →L[ℂ] V) := .restrictScalars ℚ ℂ _
  have ht : Complex.I * (t : ℂ) ∈ skewAdjoint ℂ := by
    change star (Complex.I * (t : ℂ)) = -(Complex.I * (t : ℂ))
    simp [star_mul, Complex.conj_I, mul_comm]
  apply (wave t A).isometry_iff_adjoint_comp_self.mpr
  exact Unitary.star_mul_self_of_mem (exp_mem_unitary_of_mem_skewAdjoint
    (hA.smul_mem_skewAdjoint ht))


private theorem wave_add (A : V →L[ℂ] V) (s t : ℝ) :
    wave (s + t) A = wave s A * wave t A := by
  let _ : NormedAlgebra ℚ (V →L[ℂ] V) := .restrictScalars ℚ ℂ _
  simp only [wave, Complex.ofReal_add, mul_add, add_smul]
  exact exp_add_of_commute (((Commute.refl A).smul_left _).smul_right _)

private theorem wave_deriv (A : V →L[ℂ] V) (t : ℝ) :
    HasDerivAt (fun s => wave s A) (Complex.I • (wave t A * A)) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • A) t
  have hs (s : ℝ) : wave s A = exp (s • (Complex.I • A)) := by
    unfold wave
    congr 1
    change (Complex.I * (s : ℂ)) • A = (s : ℂ) • (Complex.I • A)
    rw [smul_smul, mul_comm]
  simpa only [← hs, mul_smul_comm] using h

private theorem wave_real_deriv (A : V →L[ℂ] V) (t : ℝ) :
    HasDerivAt (fun s => (wave s A).restrictScalars ℝ)
      ((Complex.I • (wave t A * A)).restrictScalars ℝ) t :=
  (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    (wave_deriv A t)

private theorem wave_apply_deriv (A : V →L[ℂ] V) (t : ℝ) (f : V) :
    HasDerivAt (fun s => wave s A f) (Complex.I • wave t A (A f)) t := by
  simpa using (wave_real_deriv A t).clm_apply (hasDerivAt_const t f)


private theorem wave_product_deriv {A B : V →L[ℂ] V} (hAB : Commute A B) (t s : ℝ) (f : V) :
    HasDerivAt (fun r => wave r A (wave (t - r) B f))
      (Complex.I • wave s A (wave (t - s) B (A f - B f))) s := by
  have hd := (wave_apply_deriv B (t - s) f).scomp s
    ((hasDerivAt_const s t).sub (hasDerivAt_id s))
  have hd' : HasDerivAt (fun r => wave (t - r) B f)
      (-(Complex.I • wave (t - s) B (B f))) s := by
    simpa only [Function.comp_def, zero_sub, neg_smul, one_smul] using hd
  have hc := (hAB.smul_right (Complex.I * ((t - s : ℝ) : ℂ))).exp_right
  change Commute A (wave (t - s) B) at hc
  have he := DFunLike.congr_fun hc.eq f
  change A (wave (t - s) B f) = wave (t - s) B (A f) at he
  have hh := (wave_real_deriv A s).clm_apply hd'
  change HasDerivAt (fun r => wave r A (wave (t - r) B f))
    (Complex.I • wave s A (A (wave (t - s) B f)) +
      wave s A (-(Complex.I • wave (t - s) B (B f)))) s at hh
  rw [he] at hh
  simpa only [map_neg, map_smul, map_sub, smul_sub, sub_eq_add_neg, map_add, smul_add,
    smul_neg] using hh

private theorem wave_sub_le {A B : V →L[ℂ] V} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hAB : Commute A B) (t : ℝ) (f : V) :
    ‖wave t A f - wave t B f‖ ≤ |t| * ‖A f - B f‖ := by
  have hnorm (C : V →L[ℂ] V) (hC : IsSelfAdjoint C) (s : ℝ) (x : V) :
      ‖wave s C x‖ = ‖x‖ := (AddMonoidHomClass.isometry_iff_norm _).mp (wave_isometry hC s) x
  have hd := fun s => wave_product_deriv hAB t s f
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hd s).differentiableAt)
    (fun s _ => by rw [(hd s).deriv, norm_smul, Complex.norm_I, one_mul, hnorm A hA, hnorm B hB])
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ 0) (Set.mem_univ t)
  simpa [wave, exp_zero, Real.norm_eq_abs, mul_comm] using h

end SpectrumBoundedWave

open SpectrumBoundedWave in
/-- The bounded wave groups are isometric and obey the elapsed-time difference bound. -/
theorem SpectrumBoundedWave.proof : SpectrumBoundedWave.Stmt := by
  intro V _ _ _ A B hA hB hAB
  exact ⟨wave_isometry hA, wave_add A, wave_apply_deriv A, wave_sub_le hA hB hAB⟩

end SigmaModel.Bg

