module

public import SigmaModel.Statements.Loc.Differences
import SigmaModel.Proofs.Loc.SiteSums.KineticOscillation
import SigmaModel.Proofs.Loc.SiteSums.PolyOscillation
import SigmaModel.Proofs.Loc.SiteSums.SmoothOscillation
import SigmaModel.Proofs.Loc.SiteSums.Scales

/-! # LocExponentOscillation (L2886–L2892)

The pointwise bound uses a cubic power of the strength, fixed before all grid data.
-/

public section

namespace SigmaModel

open LocSiteSums

open Classical in
private theorem exponent_parts {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (K : StepRules) (i : ℕ) (b u : ℝ) (F : TermFamily ℝ n G)
    (q : Config G n) :
    locExponent T K i b u F false 0 q q = -b * T.energy K.geom i u q -
      (∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) *
        ∑ o, ∑' r, K.poly i p.1 p.2 r * maskedPoly T K.sym u o r q) -
      (∑ o, ∑ P, ∑ Y, if T.Short u Y q then F o P Y q else 0) := by
  unfold locExponent Periods.energy surrogate maskedPoly
  simp only [Bool.false_or, decide_eq_true_eq, Bool.false_eq_true, false_implies, and_true,
    ite_false, mul_ite, mul_zero]

theorem LocExponentOscillation.proof : LocExponentOscillation.Stmt := by
  classical
  refine ⟨3, by decide, ?_⟩
  intro n L _ _ _ K φ C σ hv hc hcoeff P D hP
  obtain ⟨Cₛ, hCₛ, hsmooth⟩ := smooth_oscillation
  obtain ⟨b₀, hb₀, hscale⟩ := oscillation_scales P D (by linarith)
  let Cₖ := 2 * (2 * (4 * K.geom.rStar + 2) + 3) ^ 2 * (8 + (2 * C) ^ 2 / 2) + 32 * C ^ 2
  have hCₖ : 0 ≤ Cₖ := by dsimp [Cₖ]; positivity
  have hC : 0 ≤ C := by simpa using hv.bound 0 0 ∅
  refine ⟨1 + Cₖ + 500 * C + 4 * Cₛ, b₀, by positivity, hb₀, ?_⟩
  intro s i b _ hsP hsD _ _ hr hb G _ _ T F hF x q q' hq
  obtain ⟨hb1, hu, hu', _, hMδ⟩ := hscale s i b hsP hsD hr hb
  let u := s.u i
  let E (p : Config G n) := T.energy K.geom i u p
  let A (q : Config G n) :=
    ∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) *
      ∑ o, ∑' r, K.poly i p.1 p.2 r * maskedPoly T K.sym u o r q
  let B (p : Config G n) :=
    ∑ o, ∑ P, ∑ Y, if T.Short u Y p then F o P Y p else 0
  have hK : |E q - E q'| ≤ Cₖ * b ^ 2 := kinetic_oscillation T hv hc hb1 hu' i hq
  have hA : |A q - A q'| ≤ 500 * C * b := poly_oscillation T K.sym hb1 (hcoeff i) hq
  have hB : |B q - B q'| ≤ Cₛ * (s.M i : ℝ) ^ 2 * s.δ i := hsmooth T hF hu hq
  have h₁ : 1 ≤ b ^ 3 := one_le_pow₀ hb1
  have h₃ : b ≤ b ^ 3 := by simpa using pow_le_pow_right₀ hb1 (show 1 ≤ 3 by decide)
  rw [exponent_parts, exponent_parts]
  change |(-b * E q - A q - B q) - (-b * E q' - A q' - B q')| ≤ _
  rw [show (-b * E q - A q - B q) - (-b * E q' - A q' - B q') =
      ((-b) * (E q - E q') - (A q - A q')) - (B q - B q') by ring]
  calc
    _ ≤ b * |E q - E q'| + |A q - A q'| + |B q - B q'| := by
      refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans_eq ?_)
      rw [abs_mul, abs_neg, abs_of_nonneg (zero_le_one.trans hb1)]
    _ ≤ b * (Cₖ * b ^ 2) + 500 * C * b + 4 * Cₛ := by
      have hs := mul_le_mul_of_nonneg_left hMδ hCₛ
      rw [← mul_assoc, mul_comm Cₛ 4] at hs
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hK (by positivity)) hA) (hB.trans hs)
    _ ≤ (1 + Cₖ + 500 * C + 4 * Cₛ) * b ^ 3 := by
      have hA' := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 500 * C)
      have hB' := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4 * Cₛ)
      nlinarith

end SigmaModel
