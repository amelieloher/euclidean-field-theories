module

public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S12.ResponseIdentities
import Mathlib.Tactic.Ring

/-!
# Size and cancellation of the response increments

The estimates use (e.entry) and (e.increment) at paper lines 4125–4129,
as in Step 1 of Proposition 12.7 (lines 4234–4239).
-/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Average

private theorem scale_sub_bound {b r : ℝ} (hb : 1 ≤ b) (hr : 0 < r)
    {s t : ℝ} (ht : t ≤ (s * r) ^ 2) :
    (b ^ 2 - 1) * t / r ^ 2 ≤ (b * s) ^ 2 := by
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  have hbs : 1 ≤ b ^ 2 := by nlinarith
  calc
    _ ≤ (b ^ 2 - 1) * (s * r) ^ 2 / r ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hbs)) (sq_nonneg _)
    _ = (b ^ 2 - 1) * s ^ 2 := by field_simp [hr.ne']
    _ ≤ (b * s) ^ 2 := by nlinarith only [sq_nonneg s]

/-- At every positive scale, the gradient increment is bounded by the
previous response size times the block factor. -/
public theorem increment_sq_le {D : TunedSetup} {g : ℝ} (T : TunedFlow D g) (M : ℕ)
    (k : TorusSite (D.side M)) (Z : ℝ → TorusField (D.side M) → ℂ)
    (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ)
    (m : ℕ) (δ : ℕ → ℝ)
    (hδ : ResponseHypothesis (depthChain D.b D.Q M (T.lam M) g) k Z D.kap m δ)
    (j : ℕ) (hj : j < m)
    (hbound : let μ := T.gibbs M
      let α := fun r => responseCoeff μ (wave k) (Z r)
      sqNormField μ (fun φ x => G (D.ell (j + 1)) φ x - G (D.ell j) φ x) ≤
          ENNReal.ofReal (α (D.ell (j + 1)) - α (D.ell j)) ∧
        α (D.ell (j + 1)) - α (D.ell j) ≤
          ((D.ell (j + 1) / D.ell j) ^ 2 - 1) *
            (sqNorm μ (nonlinearResponse μ (wave k) (Z (D.ell j)))).toReal / D.ell j ^ 2) :
    sqNormField (T.gibbs M) (fun φ x => G (D.ell (j + 1)) φ x - G (D.ell j) φ x) ≤
      ENNReal.ofReal (((D.b : ℝ) * (D.b : ℝ) ^ D.kap * δ (j + 1)) ^ 2) := by
  have hb : (0 : ℝ) < D.b := Nat.cast_pos.mpr D.b_pos
  have hb₁ : (1 : ℝ) ≤ D.b := by exact_mod_cast D.b_pos
  have hr : 0 < D.ell j := pow_pos hb j
  have hratio : D.ell (j + 1) / D.ell j = D.b := by
    change (D.b : ℝ) ^ (j + 1) / (D.b : ℝ) ^ j = D.b
    rw [pow_succ, mul_comm, mul_div_cancel_right₀ _ (pow_pos hb j).ne']
  have hW := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hδ.2.2.2 j hj).2
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hW
  obtain ⟨hgrad, hα⟩ := hbound
  rw [hratio] at hα
  have hreal := hα.trans (scale_sub_bound hb₁ hr hW)
  refine hgrad.trans (ENNReal.ofReal_le_ofReal (hreal.trans ?_))
  apply pow_le_pow_left₀ (mul_nonneg hb.le (hδ.2.1 j hj.le).1.le) _ 2
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hδ.2.2.2 j hj).1 hb.le

/-- Each row of each gradient increment has mean zero, using the
normalization of the response. -/
public theorem increment_mean_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
    {X : (ι → ℝ) → ℂ} {c : ι → ℂ} {A : ℝ → ℝ}
    {Z : ℝ → (ι → ℝ) → ℂ} {G : ℝ → (ι → ℝ) → ι → ℂ}
    (hF : IsResponseFamily μ X c A Z G) {R : ℝ} (hR : 0 < R) (x : ι) :
    (∫ φ, G R φ x - c x ∂μ) = 0 ∧
      ∀ r : ℝ, 0 < r → (∫ φ, G R φ x - G r φ x ∂μ) = 0 := by
  have hmean (r : ℝ) (hr : 0 < r) : (∫ φ, G r φ x ∂μ) = c x :=
    congrFun (hF r hr).2.2.1 x
  have hi (r : ℝ) (hr : 0 < r) : Integrable (fun φ => G r φ x) μ :=
    ((hF r hr).2.1.2.1 x).integrable (by norm_num)
  constructor
  · rw [integral_sub (hi R hR) (integrable_const _), hmean R hR, integral_const, probReal_univ,
      one_smul, sub_self]
  · intro r hr
    rw [integral_sub (hi R hR) (hi r hr), hmean R hR, hmean r hr, sub_self]

end Phi44.Proofs.Average
