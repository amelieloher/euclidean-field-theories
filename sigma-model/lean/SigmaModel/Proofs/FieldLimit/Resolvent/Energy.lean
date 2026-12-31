module

public import SigmaModel.Statements.FieldLimit.Strong
public import SigmaModel.Proofs.Bg.Oper.Heat.FormCalculus

/-! # FieldResolventEnergy (L8155–L8163) -/

public section

open scoped InnerProductSpace NNReal

namespace SigmaModel

open Bg Bg.Spectrum Bg.HeatCalculus

namespace FieldResolvent

theorem dual_isSymbol {T : ℝ} (hT : 0 ≤ T) : IsSymbol (fieldDualSymbol T) := by
  refine realSymbol (by fun_prop) 1 fun r => ?_
  have hr : 1 ≤ 1 + T * (r : ℝ) := le_add_of_nonneg_right (mul_nonneg hT r.2)
  have hh : 1 ≤ Real.sqrt (1 + T * (r : ℝ)) := by simpa using Real.sqrt_le_sqrt hr
  rw [abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ hh

theorem dual_mul_self {T : ℝ} (hT : 0 ≤ T) :
    (fun r => fieldDualSymbol T r * fieldDualSymbol T r) = resolventSymbol T := by
  funext r
  have hr : 0 ≤ 1 + T * (r : ℝ) := by positivity
  unfold fieldDualSymbol
  rw [← Complex.ofReal_mul, ← pow_two, inv_pow, Real.sq_sqrt hr]
  push_cast [resolventSymbol]
  rfl

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {G : Submodule ℂ (WithLp 2 (E × F))} {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}

theorem dual_norm_sq (hP : IsCalculus P) {T : ℝ} (hT : 0 ≤ T) (v : E) :
    ‖P (fieldDualSymbol T) v‖ ^ 2 = (inner ℂ v (P (resolventSymbol T) v)).re := by
  have hsymbol := dual_isSymbol hT
  have hadj : (P (fieldDualSymbol T)).adjoint = P (fieldDualSymbol T) :=
    realSymbolAdjoint hP hsymbol
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
    hadj, ← mul_apply_eq_comp, ← hP.mul _ _ hsymbol hsymbol,
    dual_mul_self hT]
  rfl

end FieldResolvent

theorem FieldResolventEnergy.proof : FieldResolventEnergy.Stmt := by
  intro E _ _ _ F _ _ _ G P hP T hT v
  obtain ⟨u, ⟨hu, he⟩, _⟩ := hP.resolvent T hT v
  refine ⟨u.snd, ?_, ?_⟩
  · rw [← he]
    exact hu.1
  · have h := congrArg Complex.re (hu.2 u hu.1)
    have hh : (inner ℂ u.fst u.fst + (T : ℂ) * inner ℂ u.snd u.snd).re =
        ‖u.fst‖ ^ 2 + T * ‖u.snd‖ ^ 2 := by
      simp [inner_self_eq_norm_sq_to_K, pow_two, Complex.mul_re, Complex.mul_im]
    rw [FieldResolvent.dual_norm_sq hP.calculus hT.le, ← he]
    exact hh.symm.trans h

end SigmaModel
