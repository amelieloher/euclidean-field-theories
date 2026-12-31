module

public import Phi44Eps.Defs.S10.Weights
public import Phi44Eps.Proofs.S10.Compare.Near
public import Phi44Eps.Proofs.S10.Compare.Pair
import Phi44Eps.Proofs.S10.Compare.Laws
import Phi44Eps.Proofs.S10.Compare.Rotate

/-!
# Two laws at late lengths

Paper `paper/phi44eps.tex`, lines 3448–3452 and 3694–3700. `Duo C` is the situation of Proposition 10.5: the first law is seen at the length `N₁R`, the second one at `N₂R` and is transformed by `O`, for `1 ≤ R < S`. The family over all situations and all
lengths of the window is a pair of families of late laws in the sense of the degree calculus, with `s = ε² R⁻²`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Compare

/-- The situation of Proposition 10.5. -/
structure Duo (C : ℝ≥0∞) where
  ε : ℝ
  g₁ : ℝ≥0∞
  g₂ : ℝ≥0∞
  lam₁ : ℝ
  lam₂ : ℝ
  N₁ : ℝ
  N₂ : ℝ
  S : ℝ≥0∞
  O : Space ≃ₗᵢ[ℝ] Space
  ε_pos : 0 < ε
  one_lt : 1 < S
  wait₁ : ε ^ (-2 : ℝ) ≤ N₁
  wait₂ : ε ^ (-2 : ℝ) ≤ N₂
  late₁ : ∀ R ∈ lengthWindow S, ∃ j : LateIndex C, j.ε = ε ∧ j.g = g₁ ∧ j.lam = lam₁ ∧ j.R = N₁ * R
  late₂ : ∀ R ∈ lengthWindow S, ∃ j : LateIndex C, j.ε = ε ∧ j.g = g₂ ∧ j.lam = lam₂ ∧ j.R = N₂ * R
  mass₁ : ∀ R ∈ lengthWindow S, |runningMass ε g₁ lam₁ (N₁ * R) - 1| ≤ 1 / 20
  mass₂ : ∀ R ∈ lengthWindow S, |runningMass ε g₂ lam₂ (N₂ * R) - 1| ≤ 1 / 20
  unscale : ‖cutMass ε 1‖ₑ ≤ C

namespace Duo

variable {C : ℝ≥0∞}

/-- The first law. -/
@[expose] noncomputable def fst (D : Duo C) (R : ℝ) : LateData := lateData D.ε D.g₁ D.lam₁ (D.N₁ * R)

/-- The second law before the rotation. -/
@[expose] noncomputable def pre (D : Duo C) (R : ℝ) : LateData := lateData D.ε D.g₂ D.lam₂ (D.N₂ * R)

/-- The second law. -/
@[expose] noncomputable def snd (D : Duo C) (R : ℝ) : LateData := (D.pre R).rotate D.O

/-- All lengths of all situations. -/
abbrev At (C : ℝ≥0∞) : Type := (D : Duo C) × lengthWindow D.S

/-- The size `ε`. -/
@[expose] noncomputable def size (j : At C) : ℝ≥0∞ := ENNReal.ofReal j.1.ε

/-- The error `ε² R⁻²`. -/
@[expose] noncomputable def slack (j : At C) : ℝ≥0∞ := ENNReal.ofReal j.1.ε ^ 2 * ENNReal.ofReal ((j.2 : ℝ) ^ (-2 : ℝ))

theorem pos₁ (D : Duo C) : 0 < D.N₁ := (Real.rpow_pos_of_pos D.ε_pos _).trans_le D.wait₁

theorem pos₂ (D : Duo C) : 0 < D.N₂ := (Real.rpow_pos_of_pos D.ε_pos _).trans_le D.wait₂

theorem ε_le (D : Duo C) : D.ε ≤ 1 / 10 := by
  obtain ⟨j, h, -⟩ := D.late₁ 1 (one_mem_lengthWindow D.one_lt)
  rw [← h]
  exact j.param.2.1

theorem size_le (j : At C) : size j ≤ 1 := ENNReal.ofReal_le_one.2 (j.1.ε_le.trans (by norm_num))

theorem size_ne_zero (j : At C) : size j ≠ 0 := by simpa only [size, ne_eq, ENNReal.ofReal_eq_zero, not_le] using j.1.ε_pos

theorem size_ne_top (j : At C) : size j ≠ ⊤ := ENNReal.ofReal_ne_top

theorem slack_le (j : At C) : slack j ≤ 1 :=
  mul_le_one' (pow_le_one₀ zero_le (size_le j)) (ENNReal.ofReal_le_one.2 (Real.rpow_le_one_of_one_le_of_nonpos j.2.2.1 (by norm_num)))

private theorem err_le {ε N R : ℝ} (hε : 0 < ε) (hN : ε ^ (-2 : ℝ) ≤ N) (hR : 1 ≤ R) :
    ENNReal.ofReal ((N * R) ^ (-2 : ℝ)) ≤ ENNReal.ofReal ε ^ 2 * (ENNReal.ofReal ε ^ 2 * ENNReal.ofReal (R ^ (-2 : ℝ))) := by
  have h0 : 0 < ε ^ (-2 : ℝ) := Real.rpow_pos_of_pos hε _
  have hR0 : 0 < R := one_pos.trans_le hR
  rw [← ENNReal.ofReal_pow hε.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.mul_rpow (h0.trans_le hN).le hR0.le, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_nonpos h0 hN (by norm_num)).trans_eq ?_) (Real.rpow_nonneg hR0.le _)
  rw [← Real.rpow_mul hε.le, ← pow_add]
  norm_num

theorem error₁ (j : At C) : ENNReal.ofReal ((j.1.N₁ * j.2) ^ (-2 : ℝ)) ≤ size j ^ 2 * slack j := err_le j.1.ε_pos j.1.wait₁ j.2.2.1

theorem error₂ (j : At C) : ENNReal.ofReal ((j.1.N₂ * j.2) ^ (-2 : ℝ)) ≤ size j ^ 2 * slack j := err_le j.1.ε_pos j.1.wait₂ j.2.2.1

theorem index₁ (j : At C) : ∃ i : LateIndex C, i.ε = j.1.ε ∧ i.R = j.1.N₁ * j.2 ∧ i.data = j.1.fst j.2 := by
  obtain ⟨i, h1, h2, h3, h4⟩ := j.1.late₁ j.2 j.2.2
  exact ⟨i, h1, h4, by rw [LateIndex.data, h1, h2, h3, h4, fst]⟩

theorem index₂ (j : At C) : ∃ i : LateIndex C, i.ε = j.1.ε ∧ i.R = j.1.N₂ * j.2 ∧ i.data = j.1.pre j.2 := by
  obtain ⟨i, h1, h2, h3, h4⟩ := j.1.late₂ j.2 j.2.2
  exact ⟨i, h1, h4, by rw [LateIndex.data, h1, h2, h3, h4, pre]⟩

/-- **The two laws are a pair of late laws.** -/
theorem exists_isPair (hC : C ≠ ⊤) : ∃ A : ℝ≥0∞, IsPair A (size (C := C)) slack (fun j => alphaExp j.1.ε) (fun j => (cutMass j.1.ε 1)⁻¹) (fun j => j.1.ε) (fun j => j.1.fst j.2) fun j => j.1.snd j.2 := by
  obtain ⟨A, hA, h⟩ := LateIndex.exists_isLate hC
  obtain ⟨T, hT, hr⟩ := exists_rotate
  have h1 (j : At C) : IsLate A (size j) (slack j) (alphaExp j.1.ε) (cutMass j.1.ε 1)⁻¹ j.1.ε (j.1.fst j.2) := by
    obtain ⟨i, e1, e2, e3⟩ := index₁ j
    have := h i (slack j) (by rw [LateIndex.err, e1, e2]; exact error₁ j)
    rwa [e1, e3] at this
  have h2 (j : At C) : IsLate A (size j) (slack j) (alphaExp j.1.ε) (cutMass j.1.ε 1)⁻¹ j.1.ε (j.1.pre j.2) := by
    obtain ⟨i, e1, e2, e3⟩ := index₂ j
    have := h i (slack j) (by rw [LateIndex.err, e1, e2]; exact error₂ j)
    rwa [e1, e3] at this
  exact ⟨T * A, by finiteness, size_le, slack_le, fun j => (hr (h1 j)).2 (LinearIsometryEquiv.refl ℝ Space) |> fun h3 => by
    have e : ((j.1.fst j.2).rotate (LinearIsometryEquiv.refl ℝ Space)) = j.1.fst j.2 := rotate_refl _
    rwa [e] at h3, fun j => (hr (h2 j)).2 j.1.O⟩

end Duo

end Phi44Eps.Proofs.Compare
