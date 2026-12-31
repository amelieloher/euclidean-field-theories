module

public import SigmaModel.Proofs.Reflection.Rayleigh.SpinLower
public import SigmaModel.Proofs.Reflection.Form.Plane

/-!
# Sector Rayleigh bounds for the local slab estimate (L6618–L6623)

Extend the spin Rayleigh argument of Reflection/Rayleigh/SpinLower.lean
to any shift-stable sector of centred local tests.
-/

public section

open MeasureTheory
namespace SigmaModel

open ReflectionRayleigh
namespace MassPlaneRayleigh

local notation "Ω" => Config (Site 0 0)

variable {n : ℕ} {hn : 0 < n} {β : ℝ}
  {μ : ProbabilityMeasure (Ω n)} {b : ℝ}

/-- A Rayleigh upper bound also holds on null vectors of the reflection form. -/
private theorem diagonal (hβ : 0 ≤ β) (hμ : IsDyadicPlaneLimit hn β μ)
    {S : (Ω n → ℝ) → Prop} (hb : b ∈ upperBounds (transferRatios μ.1 S))
    {F : Ω n → ℝ} (hF : IsHalfLocal F) (hS : S F)
    (hmean : (∫ q, F q ∂μ.1) = 0) :
    reflForm μ.1 F (F ∘ shiftOne) ≤ b * reflForm μ.1 F F := by
  let : IsProbabilityMeasure μ.1 := μ.2
  have hpos := PlaneCutPositivity.proof n hn β hβ μ hμ
  rcases (hpos F hF).1.eq_or_lt with hzero | hpositive
  · have hcs := cut_cauchySchwarz (μ := μ.1) id (fun _ h => h)
      (fun H K hH hK => (PlaneReflectionTransfer.proof n hn β hβ μ hμ H K hH hK).1)
      (fun H hH => (hpos H hH).1) hF (halfLocal_shift hF)
    simp only [Function.comp_id, ← hzero, Real.sqrt_zero, zero_mul, mul_zero] at hcs ⊢
    exact (le_abs_self _).trans hcs
  · exact (div_le_iff₀ hpositive).mp (hb ⟨F, hF, hS, hmean, hpositive, rfl⟩)

private theorem shift_norm_bound (hβ : 0 ≤ β) (hμ : IsDyadicPlaneLimit hn β μ)
    (hb₀ : 0 ≤ b) {S : (Ω n → ℝ) → Prop}
    (hb : b ∈ upperBounds (transferRatios μ.1 S))
    (hshift : ∀ F, S F → S (F ∘ shiftOne))
    {F : Ω n → ℝ} (hF : IsHalfLocal F) (hS : S F)
    (hmean : (∫ q, F q ∂μ.1) = 0) :
    reflForm μ.1 (F ∘ shiftOne) (F ∘ shiftOne) ≤ b ^ 2 * reflForm μ.1 F F := by
  let : IsProbabilityMeasure μ.1 := μ.2
  let G := F ∘ shiftOne
  have hG := halfLocal_shift hF
  have hGmean : (∫ q, G q ∂μ.1) = 0 :=
    (integral_preserving (shift_preserving hμ) hF.1).trans hmean
  have hpos := PlaneCutPositivity.proof n hn β hβ μ hμ
  have hcs := cut_cauchySchwarz shiftOne (fun _ => halfLocal_shift)
    (fun _ _ => bond_symm hβ hμ) (fun H hH => (hpos H hH).2) hF hG
  rw [(PlaneReflectionTransfer.proof n hn β hβ μ hμ F G hF hG).2.1] at hcs
  change |reflForm μ.1 G G| ≤ _ at hcs
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (hpos F hF).2, Real.sq_sqrt (hpos G hG).2] at hsq
  have hmul := mul_le_mul (diagonal hβ hμ hb hF hS hmean)
    (diagonal hβ hμ hb hG (hshift F hS) hGmean) (hpos G hG).2
    (mul_nonneg hb₀ (hpos F hF).1)
  change reflForm μ.1 G G ≤ _
  rcases (hpos G hG).1.eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg (sq_nonneg b) (hpos F hF).1
  · apply le_of_mul_le_mul_right _ hp
    calc
      reflForm μ.1 G G * reflForm μ.1 G G ≤ _ := by rw [← pow_two]; exact hsq
      _ ≤ _ := hmul
      _ = _ := by ring

private theorem iterate_norm_bound (hβ : 0 ≤ β) (hμ : IsDyadicPlaneLimit hn β μ)
    (hb₀ : 0 ≤ b) {S : (Ω n → ℝ) → Prop}
    (hb : b ∈ upperBounds (transferRatios μ.1 S))
    (hshift : ∀ F, S F → S (F ∘ shiftOne))
    {F : Ω n → ℝ} (hF : IsHalfLocal F) (hS : S F)
    (hmean : (∫ q, F q ∂μ.1) = 0) (k : ℕ) :
    reflForm μ.1 (F ∘ shiftOne^[k]) (F ∘ shiftOne^[k]) ≤
      b ^ (k + k) * reflForm μ.1 F F := by
  have hS' (j : ℕ) : S (F ∘ shiftOne^[j]) := by
    induction j with
    | zero => simpa
    | succ j ih =>
      rw [Function.iterate_succ, ← Function.comp_assoc]
      exact hshift _ ih
  induction k with
  | zero => simp
  | succ k ih =>
    have hmean' : (∫ q, (F ∘ shiftOne^[k]) q ∂μ.1) = 0 :=
      (integral_preserving ((shift_preserving hμ).iterate k) hF.1).trans hmean
    rw [Function.iterate_succ, ← Function.comp_assoc]
    calc
      _ ≤ b ^ 2 * reflForm μ.1 (F ∘ shiftOne^[k]) (F ∘ shiftOne^[k]) :=
        shift_norm_bound hβ hμ hb₀ hb hshift (halfLocal_iterate hF k) (hS' k) hmean'
      _ ≤ b ^ 2 * (b ^ (k + k) * reflForm μ.1 F F) :=
        mul_le_mul_of_nonneg_left ih (sq_nonneg b)
      _ = _ := by
        rw [← mul_assoc, ← pow_add, show 2 + (k + k) = k + 1 + (k + 1) by omega]

/-- A nonnegative Rayleigh upper bound on a shift-stable sector controls every
mixed moment of centred local tests in that sector. -/
theorem mixed_iterate_bound (hβ : 0 ≤ β) (hμ : IsDyadicPlaneLimit hn β μ)
    (hb₀ : 0 ≤ b) {S : (Ω n → ℝ) → Prop}
    (hb : b ∈ upperBounds (transferRatios μ.1 S))
    (hshift : ∀ F, S F → S (F ∘ shiftOne))
    {F G : Ω n → ℝ} (hF : IsHalfLocal F) (hG : IsHalfLocal G) (hS : S G)
    (hmean : (∫ q, G q ∂μ.1) = 0) (k : ℕ) :
    |reflForm μ.1 F (G ∘ shiftOne^[k])| ≤
      b ^ k * (Real.sqrt (reflForm μ.1 F F) * Real.sqrt (reflForm μ.1 G G)) := by
  let : IsProbabilityMeasure μ.1 := μ.2
  have hpos := PlaneCutPositivity.proof n hn β hβ μ hμ
  have hcs := cut_cauchySchwarz (μ := μ.1) id (fun _ h => h)
    (fun H K hH hK => (PlaneReflectionTransfer.proof n hn β hβ μ hμ H K hH hK).1)
    (fun H hH => (hpos H hH).1) hF (halfLocal_iterate hG k)
  simp only [Function.comp_id] at hcs
  refine hcs.trans ?_
  have hnorm := Real.sqrt_le_sqrt (iterate_norm_bound hβ hμ hb₀ hb hshift hG hS hmean k)
  rw [pow_add, ← pow_two, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (pow_nonneg hb₀ _)] at hnorm
  calc
    _ ≤ Real.sqrt (reflForm μ.1 F F) * (b ^ k * Real.sqrt (reflForm μ.1 G G)) :=
      mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)
    _ = _ := by ring

end MassPlaneRayleigh
end SigmaModel
