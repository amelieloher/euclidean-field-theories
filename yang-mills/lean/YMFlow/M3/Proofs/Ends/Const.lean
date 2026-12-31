module

public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Ward.PH1

/-!
# l.ends, helper: the order of the constants (R20)

In l.ends the constant `C` is chosen after the joint data `J` and before the unit vector `X`. The coarse families of `J`
determine `X` (`IsFundSol`, (ii)), so a constant that depends on `X` is enough. Two error terms of the form
`C R⁻¹(1 + log R)^C` add up to one of the same form.
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Ends

open YMFlow YMFlow.M3

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- **The constant may depend on `X`**: valid joint data determine `X`. -/
theorem const_before_X {c : ℝ} {Cj : ℕ → ℝ} {W0 : LocalAction N c Cj} {J : JointData N} {P : Lie N → ℝ → Prop}
    (h : ∀ X : Lie N, ‖X‖ = 1 → J.Valid K W0 X → ∃ C, P X C) :
    ∃ C : ℝ, ∀ X : Lie N, ‖X‖ = 1 → J.Valid K W0 X → P X C := by
  by_cases hex : ∃ X : Lie N, ‖X‖ = 1 ∧ J.Valid K W0 X
  · obtain ⟨X, hX, hV⟩ := hex
    obtain ⟨C, hC⟩ := h X hX hV
    refine ⟨C, fun X' _ hV' => ?_⟩
    rwa [← YMFlow.Lib.Ward.adMat_eq_of_fund hV.1 hV'.1]
  · exact ⟨0, fun X hX hV => (hex ⟨X, hX, hV⟩).elim⟩

/-- The error term of l.ends. -/
@[expose] def errR (C R : ℝ) : ℝ := C * R⁻¹ * (1 + Real.log R) ^ C

/-- The error term increases with its constant. -/
theorem errR_mono {C C' R : ℝ} (hR : 2 ≤ R) (h0 : 0 ≤ C') (h : C ≤ C') : errR C R ≤ errR C' R := by
  have h1 := Lib.Taylor.one_le_one_add_log hR
  have hi : (0 : ℝ) ≤ R⁻¹ := inv_nonneg.2 (by linarith)
  unfold errR
  exact mul_le_mul (mul_le_mul_of_nonneg_right h hi) (Real.rpow_le_rpow_of_exponent_le h1 h)
    (Real.rpow_nonneg (by linarith) _) (mul_nonneg h0 hi)

/-- **Two error terms add up.** -/
theorem errR_add {f g : ℝ → ℝ} (hf : ∃ C, ∀ R, 2 ≤ R → |f R| ≤ errR C R) (hg : ∃ C, ∀ R, 2 ≤ R → |g R| ≤ errR C R) :
    ∃ C, ∀ R, 2 ≤ R → |f R + g R| ≤ errR C R := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  refine ⟨2 * max 0 (max A B), fun R hR => ?_⟩
  set M := max 0 (max A B)
  have hM : 0 ≤ M := le_max_left _ _
  have h1 := (hA R hR).trans (errR_mono hR hM ((le_max_left A B).trans (le_max_right _ _)))
  have h2 := (hB R hR).trans (errR_mono hR hM ((le_max_right A B).trans (le_max_right _ _)))
  have h3 : M * R⁻¹ * (1 + Real.log R) ^ M ≤ M * R⁻¹ * (1 + Real.log R) ^ (2 * M) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (Lib.Taylor.one_le_one_add_log hR) (by linarith))
      (mul_nonneg hM (inv_nonneg.2 (by linarith)))
  unfold errR at h1 h2 ⊢
  calc |f R + g R| ≤ |f R| + |g R| := abs_add_le _ _
    _ ≤ 2 * M * R⁻¹ * (1 + Real.log R) ^ (2 * M) := by linarith

end YMFlow.M3.Proofs.Ends
