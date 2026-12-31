module

public import Phi44.Defs.S7b.ConditionalLaw
public import Phi44.Proofs.S7b.Fresh.Moment
import Phi44.Proofs.S7b.Fresh.Observable
import Phi44.Proofs.S7b.Fresh.Covariance
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Moments of the transported observable

A pointwise bound on a transfer column allows the other factors to use
the same conditional (L^2) norm. For the response terms the two
(L^2) factors are paired by Cauchy–Schwarz.
-/

open MeasureTheory Finset
open scoped ENNReal Matrix ContDiff

namespace Phi44.Proofs.Fresh

variable {X Y : Type} [Fintype X] [DecidableEq X] {μ : Measure (X → ℝ)}

omit [Fintype X] [DecidableEq X] in
private theorem lp_mul_right {f g : (X → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    {A B : ℝ} (hA : 0 ≤ A) (ha : ∀ x, |g x| ≤ A) (hb : eLpNorm f 2 μ ≤ ENNReal.ofReal B) :
    eLpNorm (fun x => f x * g x) 2 μ ≤ ENNReal.ofReal (B * A) := by
  simp_rw [mul_comm (f _)]
  rw [mul_comm B A]
  exact lp_mul_bound hg hf hA ha hb

/-- (L^2) bound for each derivative of the observable using the
three terms of the entrywise product rule. -/
public theorem transported_partial_lp {Q : (X → ℝ) → Matrix X X ℝ} {J : (X → ℝ) → Matrix X Y ℝ}
    (hQ : ∀ x u, ContDiff ℝ 1 fun φ => Q φ x u)
    (hJ : ∀ x y, ContDiff ℝ ∞ fun φ => J φ x y)
    (A : X → X → ℝ) (A' : X → X → X → ℝ) (B : X → Y → ℝ) (B' : X → X → Y → ℝ)
    (hA : ∀ x u, 0 ≤ A x u) (hA' : ∀ i x u, 0 ≤ A' i x u)
    (hB : ∀ x y, 0 ≤ B x y) (hB' : ∀ i x y, 0 ≤ B' i x y)
    (hQa : ∀ x u, eLpNorm (fun φ => Q φ x u) 2 μ ≤ ENNReal.ofReal (A x u))
    (hQa' : ∀ i x u, eLpNorm (sitePartial i fun φ => Q φ x u) 2 μ ≤ ENNReal.ofReal (A' i x u))
    (hJb : ∀ φ x y, |J φ x y| ≤ B x y)
    (hJb' : ∀ φ i x y, |sitePartial i (fun ψ => J ψ x y) φ| ≤ B' i x y)
    (i : X) (y z : Y) :
    eLpNorm (sitePartial i fun φ => ((J φ)ᵀ * Q φ * J φ) y z) 2 μ ≤
      ENNReal.ofReal (∑ x, ∑ u, (B' i x y * A x u * B u z +
        B x y * A' i x u * B u z + B x y * A x u * B' i u z)) := by
  have dQ (x u : X) := (hQ x u).differentiable (by decide)
  have dJ (x : X) (y : Y) := (hJ x y).differentiable (by decide)
  have hQc (x u : X) := (hQ x u).continuous.aestronglyMeasurable (μ := μ)
  have hQc' (x u : X) : AEStronglyMeasurable (sitePartial i fun φ => Q φ x u) μ :=
    (((hQ x u).fderiv_right (m := 0) (by decide)).continuous.clm_apply continuous_const).aestronglyMeasurable
  have hJc (x : X) (y : Y) := (hJ x y).continuous.aestronglyMeasurable (μ := μ)
  have hJc' (x : X) (y : Y) : AEStronglyMeasurable (sitePartial i fun φ => J φ x y) μ :=
    (((hJ x y).fderiv_right (m := 0) (by decide)).continuous.clm_apply continuous_const).aestronglyMeasurable
  let T (x u : X) := B' i x y * A x u * B u z +
    B x y * A' i x u * B u z + B x y * A x u * B' i u z
  have hT (x u : X) : 0 ≤ T x u := add_nonneg
    (add_nonneg (mul_nonneg (mul_nonneg (hB' i x y) (hA x u)) (hB u z))
      (mul_nonneg (mul_nonneg (hB x y) (hA' i x u)) (hB u z)))
    (mul_nonneg (mul_nonneg (hB x y) (hA x u)) (hB' i u z))
  simp_rw [show (sitePartial i fun φ => ((J φ)ᵀ * Q φ * J φ) y z) = _ from
    funext fun φ => transported_partial dQ dJ i y z φ]
  apply lp_sum (by norm_num : (1 : ℝ≥0∞) ≤ 2) _ (fun x => ∑ u, T x u)
    (fun x => sum_nonneg fun u _ => hT x u)
  intro x
  apply lp_sum (by norm_num : (1 : ℝ≥0∞) ≤ 2) _ (fun u => T x u) (hT x)
  intro u
  let f (φ : X → ℝ) := sitePartial i (fun ψ => J ψ x y) φ * Q φ x u * J φ u z
  let g (φ : X → ℝ) := J φ x y * sitePartial i (fun ψ => Q ψ x u) φ * J φ u z
  let h (φ : X → ℝ) := J φ x y * Q φ x u * sitePartial i (fun ψ => J ψ u z) φ
  have hf := lp_mul_right ((hJc' x y).mul (hQc x u)) (hJc u z) (hB u z) (fun φ => hJb φ u z)
    (lp_mul_bound (hJc' x y) (hQc x u) (hB' i x y) (fun φ => hJb' φ i x y) (hQa x u))
  have hg := lp_mul_right ((hJc x y).mul (hQc' x u)) (hJc u z) (hB u z) (fun φ => hJb φ u z)
    (lp_mul_bound (hJc x y) (hQc' x u) (hB x y) (fun φ => hJb φ x y) (hQa' i x u))
  have hh := lp_mul_right ((hJc x y).mul (hQc x u)) (hJc' u z) (hB' i u z) (fun φ => hJb' φ i u z)
    (lp_mul_bound (hJc x y) (hQc x u) (hB x y) (fun φ => hJb φ x y) (hQa x u))
  change eLpNorm ((f + g) + h) 2 μ ≤ ENNReal.ofReal (T x u)
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  refine (eLpNorm_add_le (f := f + g) (g := h) hp).trans ?_
  unfold T
  have hn₁ := mul_nonneg (mul_nonneg (hB' i x y) (hA x u)) (hB u z)
  have hn₂ := mul_nonneg (mul_nonneg (hB x y) (hA' i x u)) (hB u z)
  have hn₃ := mul_nonneg (mul_nonneg (hB x y) (hA x u)) (hB' i u z)
  rw [ENNReal.ofReal_add (add_nonneg hn₁ hn₂) hn₃, ENNReal.ofReal_add hn₁ hn₂]
  exact add_le_add ((eLpNorm_add_le (f := f) (g := g) hp).trans (add_le_add hf hg)) hh

end Phi44.Proofs.Fresh
