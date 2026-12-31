module

public import Phi44.Proofs.S7b.Fresh.Transfer
public import Phi44.Proofs.S7b.Fresh.Moment
import Phi44.Proofs.S7b.Fresh.Resolvent

/-!
# The norm of the transfer response on an affine segment

For the two endpoint columns the right-hand side from line 1599 is
obtained by subtraction. Apply the one-index inverse for the final law.
-/

open MeasureTheory Finset
open scoped ENNReal Matrix ContDiff

namespace Phi44.Proofs.Fresh

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- Apply the inverse to the difference equation, with real bounds
for each factor in its datum. -/
public theorem transfer_response_lp {V₀ V₁ G : TorusField (b * n) → ℝ} {p : TorusField n}
    (hG : ContDiff ℝ ∞ G)
    (hPV : ContDiff ℝ ∞ (conditionalPotential b V₀ p))
    (hV : V₁ = fun φ => V₀ φ + G φ)
    {J₀ J₁ : TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite n) ℝ}
    (hJ₀ : IsTransfer b V₀ p J₀) (hJ₁ : IsTransfer b V₁ p J₁)
    (hp : IsProbabilityMeasure (conditionalLaw b V₁ p))
    {C c₀ : ℝ} (hC : 0 ≤ C) (hInv : OneLinkInv V₁ p C c₀)
    (y : TorusSite n)
    (B : TorusSite (b * n) → ℝ) (D : TorusSite (b * n) → TorusSite (b * n) → ℝ)
    (A : TorusSite (b * n) → ℝ) (H : TorusSite (b * n) → TorusSite (b * n) → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hD : ∀ j i, 0 ≤ D j i) (hA : ∀ j, 0 ≤ A j) (hH : ∀ i j, 0 ≤ H i j)
    (hJbd : ∀ φ i, |J₀ φ i y| ≤ B i)
    (hdJbd : ∀ φ j i, |sitePartial j (fun ψ => J₀ ψ i y) φ| ≤ D j i)
    (hGrad : ∀ j, eLpNorm (sitePartial j G) 2 (conditionalLaw b V₁ p) ≤ ENNReal.ofReal (A j))
    (hHess : ∀ i j, eLpNorm (sitePartial i (sitePartial j G)) 2 (conditionalLaw b V₁ p) ≤
      ENNReal.ofReal (H i j)) (x : TorusSite (b * n)) :
    MemLp (fun φ => J₁ φ x y - J₀ φ x y) 2 (conditionalLaw b V₁ p) ∧
    eLpNorm (fun φ => J₁ φ x y - J₀ φ x y) 2 (conditionalLaw b V₁ p) ≤
      ENNReal.ofReal (C * (b : ℝ) ^ 2 * ∑ i, kernel (c₀ / b) x i *
        ∑ j, (D j i * A j + B j * H i j)) := by
  let : IsProbabilityMeasure (conditionalLaw b V₁ p) := hp
  let : IsProbabilityMeasure (gibbsLaw (conditionalPotential b V₁ p)) := hp
  let μ := conditionalLaw b V₁ p
  let R (φ : TorusField (b * n)) (i : TorusSite (b * n)) :=
    -(∑ j, sitePartial j G φ * sitePartial j (fun ψ => J₀ ψ i y) φ) -
      ∑ j, sitePartial i (sitePartial j G) φ * J₀ φ j y
  let F (φ : TorusField (b * n)) (I : Fin 1 → TorusSite (b * n)) := R φ (I 0)
  let U (φ : TorusField (b * n)) (I : Fin 1 → TorusSite (b * n)) := J₁ φ (I 0) y - J₀ φ (I 0) y
  let f (i : TorusSite (b * n)) := ∑ j, (D j i * A j + B j * H i j)
  have f₀ (i : TorusSite (b * n)) : 0 ≤ f i :=
    sum_nonneg fun j _ => add_nonneg (mul_nonneg (hD j i) (hA j)) (mul_nonneg (hB j) (hH i j))
  have hs {P : TorusField (b * n) → ℝ} (hP : ContDiff ℝ ∞ P) (i : TorusSite (b * n)) :
      ContDiff ℝ ∞ (sitePartial i P) := oneLinkDir_contDiff hP _
  have hfn (i : TorusSite (b * n)) : eLpNorm (fun φ => R φ i) 2 μ ≤ ENNReal.ofReal (f i) := by
    have hg₁ (j : TorusSite (b * n)) := lp_mul_bound (μ := μ)
      (hs (hJ₀.contDiff i y) j).continuous.aestronglyMeasurable
      (hs hG j).continuous.aestronglyMeasurable (hD j i) (fun φ => hdJbd φ j i) (hGrad j)
    have hg₂ (j : TorusSite (b * n)) := lp_mul_bound (μ := μ)
      (hJ₀.contDiff j y).continuous.aestronglyMeasurable
      (hs (hs hG j) i).continuous.aestronglyMeasurable (hB j) (fun φ => hJbd φ j) (hHess i j)
    have he : (fun φ => R φ i) = fun φ =>
        ∑ j, (- (sitePartial j (fun ψ => J₀ ψ i y) φ * sitePartial j G φ) -
          (J₀ φ j y * sitePartial i (sitePartial j G) φ)) := by
      funext φ
      unfold R
      rw [← sum_neg_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [he]
    apply lp_sum (by norm_num : (1 : ℝ≥0∞) ≤ 2) _
      (fun j => D j i * A j + B j * H i j)
      (fun j => add_nonneg (mul_nonneg (hD j i) (hA j)) (mul_nonneg (hB j) (hH i j)))
    intro j
    rw [ENNReal.ofReal_add (mul_nonneg (hD j i) (hA j)) (mul_nonneg (hB j) (hH i j))]
    have hr := eLpNorm_sub_le (p := (2 : ℝ≥0∞)) (μ := μ)
      (f := fun φ => -(sitePartial j (fun ψ => J₀ ψ i y) φ * sitePartial j G φ))
      (g := fun φ => J₀ φ j y * sitePartial i (sitePartial j G) φ) (by norm_num)
    refine hr.trans ?_
    change eLpNorm (-(fun φ => sitePartial j (fun ψ => J₀ ψ i y) φ * sitePartial j G φ)) 2 μ + _ ≤ _
    rw [eLpNorm_neg]
    exact add_le_add (hg₁ j) (hg₂ j)
  have hF (I : Fin 1 → TorusSite (b * n)) : MemLp (fun φ => F φ I) 2 μ :=
    memLp_iff.mpr ((hfn (I 0)).trans_lt ENNReal.ofReal_lt_top)
  have hUp (I : Fin 1 → TorusSite (b * n)) : ContDiff ℝ ∞ (fun φ => U φ I) :=
    (hJ₁.contDiff (I 0) y).sub (hJ₀.contDiff (I 0) y)
  have hU (I : Fin 1 → TorusSite (b * n)) : MemLp (fun φ => U φ I) 2 μ :=
    (hJ₁.memLp (I 0) y).sub
      ((memLp_top_of_bound (hJ₀.contDiff (I 0) y).continuous.aestronglyMeasurable (B (I 0))
        (Filter.Eventually.of_forall fun φ => by simpa only [Real.norm_eq_abs] using hJbd φ (I 0))).mono_exponent le_top)
  have hpot : conditionalPotential b V₁ p = fun φ => conditionalPotential b V₀ p φ + G φ := by
    funext φ
    rw [hV]
    simp only [conditionalPotential]
    ring
  have heq (φ : TorusField (b * n)) (I : Fin 1 → TorusSite (b * n)) :
      hsOperator (conditionalPotential b V₁ p) U φ I = F φ I := by
    rw [hpot]
    exact transfer_difference_equation hPV hG hJ₀ (hpot ▸ hJ₁) y φ I
  exact ⟨hU fun _ => x,
    oneLink_inv1_real hC hInv 2 (by norm_num) F U (fun I => (hUp I).of_le (by decide)) hU hF hF heq
      f f₀ (fun I => hfn (I 0)) x⟩

end Phi44.Proofs.Fresh
