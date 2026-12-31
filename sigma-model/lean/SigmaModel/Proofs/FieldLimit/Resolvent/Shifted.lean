module

public import SigmaModel.Proofs.Bg.Oper.Spectrum.GraphResolvent

/-! # Positive-shift generator identities (L8157–L8158) -/

public section

open scoped InnerProductSpace NNReal

namespace SigmaModel.Bg.Spectrum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {G : Submodule ℂ (WithLp 2 (E × F))} {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}

/-- The resolvent inverts the shifted generator on its domain. -/
theorem generator_shifted_resolvent (hP : IsFormCalculus G P)
    {T : ℝ} (hT : 0 < T) {x a : E} (ha : IsGenerator G x a) :
    P (resolventSymbol T) (x + T • a) = x := by
  obtain ⟨d, hd, hadj⟩ := ha
  obtain ⟨u, ⟨hu, he⟩, _⟩ := hP.resolvent T hT (x + T • a)
  have hsol : SolvesGraphForm G T (x + T • a) (WithLp.toLp 2 (x, d)) := by
    refine ⟨hd, fun w hw => ?_⟩
    change inner ℂ x w.fst + (T : ℂ) * inner ℂ d w.snd =
      inner ℂ (x + T • a) w.fst
    rw [inner_add_left, RCLike.real_smul_eq_coe_smul (K := ℂ),
      inner_smul_real_left, RCLike.real_smul_eq_coe_mul, hadj w hw]
    rfl
  rw [← he, solvesGraphForm_unique hT hu hsol]
  rfl

/-- Each positive-shift resolvent value belongs to the generator domain. -/
theorem shifted_resolvent_generator (hP : IsFormCalculus G P)
    {T : ℝ} (hT : 0 < T) (v : E) :
    ∃ a : E, IsGenerator G (P (resolventSymbol T) v) a ∧
      T • a = v - P (resolventSymbol T) v := by
  obtain ⟨u, ⟨hu, he⟩, _⟩ := hP.resolvent T hT v
  refine ⟨T⁻¹ • (v - u.fst), ⟨u.snd, ?_, ?_⟩, ?_⟩
  · rw [← he]
    exact hu.1
  · intro w hw
    have h := hu.2 w hw
    change inner ℂ u.fst w.fst + (T : ℂ) * inner ℂ u.snd w.snd =
      inner ℂ v w.fst at h
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left,
      RCLike.real_smul_eq_coe_mul, inner_sub_left]
    rw [← h, add_sub_cancel_left]
    change (↑(T⁻¹) : ℂ) * ((T : ℂ) * inner ℂ u.snd w.snd) = inner ℂ u.snd w.snd
    rw [Complex.ofReal_inv, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hT.ne'), one_mul]
  · rw [smul_smul, mul_inv_cancel₀ hT.ne', one_smul, he]

end SigmaModel.Bg.Spectrum
