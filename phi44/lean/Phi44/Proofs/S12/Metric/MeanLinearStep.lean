module

public import Phi44.Proofs.S12.Metric.MeanBilinear
public import Phi44.Defs.S7.Torus

/-!
# Bilinear bounds for the mean link and mean form

The mean link equation at paper line 3984 is a sum of two
products. Its bilinear bound estimates the two terms in the first
line of the mean form expansion at line 3977.
-/

open Matrix Real Finset
open scoped Matrix

namespace Phi44.Proofs

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A Euclidean bilinear bound for a finite rectangular matrix. -/
@[expose] public def MetricBilinearBound (M : Matrix X Y ℝ) (C : ℝ) : Prop :=
  ∀ u v, |u ⬝ᵥ (M *ᵥ v)| ≤ C * √(∑ x, u x ^ 2) * √(∑ y, v y ^ 2)

private theorem metric_bilinear_transpose {M : Matrix X Y ℝ} {C : ℝ}
    (h : MetricBilinearBound M C) : MetricBilinearBound Mᵀ C := by
  intro u v
  rw [dotProduct_transpose_mulVec]
  simpa only [mul_right_comm C] using h v u

private theorem metric_bilinear_add {M Q : Matrix X Y ℝ} {C D : ℝ}
    (hM : MetricBilinearBound M C) (hQ : MetricBilinearBound Q D) :
    MetricBilinearBound (M + Q) (C + D) := by
  intro v w
  rw [add_mulVec, dotProduct_add]
  exact (abs_add_le ..).trans ((add_le_add (hM v w) (hQ v w)).trans_eq (by ring))

private theorem metric_bilinear_neg {M : Matrix X Y ℝ} {C : ℝ}
    (h : MetricBilinearBound M C) : MetricBilinearBound (-M) C := by
  intro u v
  rw [neg_mulVec, dotProduct_neg, abs_neg]
  exact h u v

/-- The two terms in the mean-link equation are bounded using the
Schur bound for the reference covariance and the two mean errors. -/
public theorem metric_mean_link_bound
    {Γ D : Matrix X X ℝ} {E J R : Matrix X Y ℝ}
    {kΓ kD kJ kR : ℝ} (hΓ₀ : 0 ≤ kΓ) (hD₀ : 0 ≤ kD) (hJ₀ : 0 ≤ kJ) (hR₀ : 0 ≤ kR)
    (hΓ : MetricBilinearBound Γ kΓ) (hD : MetricBilinearBound D kD)
    (hJ : MetricBilinearBound J kJ) (hR : MetricBilinearBound R kR)
    (h : E = -Γ * D * J - Γ * R) :
    MetricBilinearBound E (kΓ * (kD * kJ + kR)) := by
  have hd : MetricBilinearBound (D * J) (kD * kJ) := metric_bilinear_mul D J hD₀ hJ₀ hD hJ
  have he : MetricBilinearBound (Γ * R) (kΓ * kR) := metric_bilinear_mul Γ R hΓ₀ hR₀ hΓ hR
  have hlinear : MetricBilinearBound (Γ * (D * J)) (kΓ * (kD * kJ)) :=
    metric_bilinear_mul Γ _ hΓ₀ (mul_nonneg hD₀ hJ₀) hΓ hd
  rw [h, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg, mul_add]
  exact metric_bilinear_add (metric_bilinear_neg hlinear) (metric_bilinear_neg he)

/-- With the mean-link and mean-remainder bounds, the mean form
recursion has the additive form estimate used in Step 5. -/
public theorem metric_mean_recursion_bound [DecidableEq Y]
    (J E : Matrix X Y ℝ) (Q : Matrix X X ℝ) (R S : Matrix Y Y ℝ)
    {kJ kE kQ kR d : ℝ} (hJ₀ : 0 ≤ kJ) (hE₀ : 0 ≤ kE) (hQ₀ : 0 ≤ kQ) (hd : 0 ≤ d)
    (hJ : MetricBilinearBound J kJ) (hE : MetricBilinearBound E kE)
    (hQ : MetricBilinearBound Q kQ) (hR : MetricBilinearBound R kR)
    (h : S - d • (Jᵀ * Q * J) = d • (Jᵀ * Q * E + Eᵀ * Q * J + R)) :
    FormLE (S - d • (Jᵀ * Q * J)) ((d * (2 * kJ * kQ * kE + kR)) • 1) := by
  have h₁ : MetricBilinearBound (Jᵀ * Q * E) (kJ * kQ * kE) := by
    have hh : MetricBilinearBound (Jᵀ * Q) (kJ * kQ) :=
      metric_bilinear_mul Jᵀ Q hJ₀ hQ₀ (metric_bilinear_transpose hJ) hQ
    exact metric_bilinear_mul (Jᵀ * Q) E (mul_nonneg hJ₀ hQ₀) hE₀ hh hE
  have h₂ : MetricBilinearBound (Eᵀ * Q * J) (kE * kQ * kJ) := by
    have hh : MetricBilinearBound (Eᵀ * Q) (kE * kQ) :=
      metric_bilinear_mul Eᵀ Q hE₀ hQ₀ (metric_bilinear_transpose hE) hQ
    exact metric_bilinear_mul (Eᵀ * Q) J (mul_nonneg hE₀ hQ₀) hJ₀ hh hJ
  have hsum := metric_bilinear_add (metric_bilinear_add h₁ h₂) hR
  intro v
  rw [h]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.one_mulVec]
  have hv := hsum v v
  rw [mul_assoc, mul_self_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at hv
  have hv' := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hv) hd
  have he : v ⬝ᵥ v = ∑ i, v i ^ 2 := by simp only [dotProduct, sq]
  rw [he]
  exact hv'.trans_eq (by ring)

end Phi44.Proofs
