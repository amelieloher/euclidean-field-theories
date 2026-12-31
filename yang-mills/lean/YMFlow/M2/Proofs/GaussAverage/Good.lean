module

public import YMFlow.M2.Proofs.GaussAverage.Abstract
public import YMFlow.M2.Proofs.GaussAverage.Rem
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Misc.Misc05

/-!
# l.gaussaverage, helper: the bound at the fields of the norm and the threshold

A bound for the norm `normDOf` bounds every single derivative at the fields `|A| ≤ (log β)^D` (the weight
is at least `1`); the threshold `Λ = (log β)^{D+k}` exceeds `K₀ (log β)^D + (log β)/2` for one `k`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GaussAverage

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- **A bound of the norm bounds each derivative** at the fields of the norm. -/
theorem le_of_normDOf {dsup : (j : ℕ) → Field ℤ (Lie N) → (Fin j → Link ℤ) → ℝ≥0∞}
    {β D : ℝ} (hD : 0 ≤ D) {X : ℝ≥0∞} (h : normDOf dsup β D ≤ X) {j : ℕ} (hj : j < 3)
    {A : Field ℤ (Lie N)} (hA : ∀ e, ‖A e‖ ≤ Real.log β ^ D) (e₁ : Link ℤ) (es : Fin j → Link ℤ) :
    dsup (j + 1) A (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) ≤ X := by
  refine le_trans ?_ h
  unfold normDOf
  refine le_trans ?_ (le_iSup₂ (f := fun j (_ : j ∈ Finset.range 3) => ⨆ (A : Field ℤ (Lie N))
    (_ : ∀ e, ‖A e‖ ≤ Real.log β ^ D), ⨆ e₁ : Link ℤ, ∑' es : Fin j → Link ℤ,
      ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) : ℝ)) ^ D) *
        dsup (j + 1) A (Fin.cons e₁ es : Fin (j + 1) → Link ℤ)) j (Finset.mem_range.2 hj))
  refine le_trans ?_ (le_iSup₂ (f := fun (A : Field ℤ (Lie N)) (_ : ∀ e, ‖A e‖ ≤ Real.log β ^ D) =>
    ⨆ e₁ : Link ℤ, ∑' es : Fin j → Link ℤ,
      ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) : ℝ)) ^ D) *
        dsup (j + 1) A (Fin.cons e₁ es : Fin (j + 1) → Link ℤ)) A hA)
  refine le_trans ?_ (le_iSup _ e₁)
  refine le_trans ?_ (ENNReal.le_tsum es)
  have h1 : 1 ≤ ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) : ℝ)) ^ D) := by
    rw [← ENNReal.ofReal_one]
    have h0 := Nat.cast_nonneg (α := ℝ) (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ))
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by linarith) hD)
  calc dsup (j + 1) A (Fin.cons e₁ es) = 1 * dsup (j + 1) A (Fin.cons e₁ es) := (one_mul _).symm
    _ ≤ _ := mul_le_mul_left h1 _

/-- **The threshold**: one `k` with `K₀ ℓ^D + ℓ/2 ≤ ℓ^{D+k}` for every `ℓ = log β`, `β ≥ 3`, `D ≥ 1`. -/
theorem exists_threshold (K₀ : ℝ) : ∃ k : ℕ, ∀ β : ℝ, 3 ≤ β → ∀ D : ℝ, 1 ≤ D →
    K₀ * Real.log β ^ D + Real.log β / 2 ≤ Real.log β ^ (D + k) := by
  have h3 : 1 < Real.log 3 := by have := Lib.Misc.log_three_gt; linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (K₀ + 1) h3
  refine ⟨k, fun β hβ D hD => ?_⟩
  have hl := Lib.Gaussian.one_le_log hβ
  have hl3 := Lib.Misc.log3_le_log hβ
  have hl0 : 0 < Real.log β := by linarith
  have hLD : Real.log β ≤ Real.log β ^ D := by
    calc Real.log β = Real.log β ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl hD
  have hk' : K₀ + 1 ≤ Real.log β ^ k :=
    hk.le.trans (pow_le_pow_left₀ (by linarith) hl3 k)
  rw [Real.rpow_add hl0, Real.rpow_natCast]
  have hpos : 0 ≤ Real.log β ^ D := by positivity
  nlinarith

end YMFlow.M2.Proofs.GaussAverage
