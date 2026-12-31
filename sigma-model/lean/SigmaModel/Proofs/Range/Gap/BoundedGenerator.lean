module

public import SigmaModel.Proofs.Bg.Oper.Heat.FormCalculus

/-!
# Bounded spectral multipliers in the generator domain

The cutoff argument for P2:L6351 and L6576 uses the weak generator equation
on bounded spectral intervals.
-/

public section

open scoped NNReal InnerProductSpace

namespace SigmaModel.Bg.HeatCalculus

open Spectrum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {G : Submodule ℂ (WithLp 2 (E × F))} {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}

/-- A bounded multiplier with bounded spectral first moment maps into the generator domain. -/
theorem generator_of_bounded_symbol (hP : IsFormCalculus G P)
    {m : ℝ≥0 → ℂ} (hm : IsSymbol m)
    (hrm : IsSymbol (fun r => (r : ℂ) * m r)) (f : E) :
    IsGenerator G (P m f) (P (fun r => (r : ℂ) * m r) f) := by
  let R := resolventSymbol 1
  let k : ℝ≥0 → ℂ := fun r => m r + (r : ℂ) * m r
  have hk : IsSymbol k := by
    obtain ⟨A, hA⟩ := hm.2
    obtain ⟨B, hB⟩ := hrm.2
    exact ⟨hm.1.add hrm.1, A + B, fun r => (norm_add_le _ _).trans
      (add_le_add (hA r) (hB r))⟩
  have hmul : (fun r => R r * k r) = m := by
    funext r
    have hr : (1 + (r : ℂ)) ≠ 0 := by
      have h : (0 : ℝ) < 1 + (r : ℝ) := by positivity
      exact_mod_cast h.ne'
    simp only [R, k, resolventSymbol, Complex.ofReal_one, one_mul]
    field_simp
  have hR : P R (P k f) = P m f := by
    rw [← mul_apply_eq_comp, ← hP.calculus.mul _ _ (resolvent_isSymbol zero_le_one) hk, hmul]
  obtain ⟨d, hd, hadj⟩ := resolvent_generator hP (P k f)
  change WithLp.toLp 2 (P R (P k f), d) ∈ G at hd
  change GraphAdjoint G d (P k f - P R (P k f)) at hadj
  rw [hR] at hd hadj
  have hsum : P k f = P m f + P (fun r => (r : ℂ) * m r) f := by
    rw [show P k = P m + P (fun r => (r : ℂ) * m r) from hP.calculus.add _ _ hm hrm]
    rfl
  rw [hsum, add_sub_cancel_left] at hadj
  exact ⟨d, hd, hadj⟩

end SigmaModel.Bg.HeatCalculus
