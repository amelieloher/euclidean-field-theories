module

public import KPZ.Statements.Sec11.LimitSpace

/-! # Deterministic optimal paths and exchange -/

@[expose] public section

open Set

namespace KPZ

/-- **Lemma 11.7.** Almost surely every pair of ordered
points in a strong limit is joined by an optimal path.

Pathwise form of the paper's proof. The two-ended composition law and the linear gain bound
on bounded time intervals hold on the common full-measure event of the all-times statement
of the strong limit and of Lemma 11.5 read in the units of integer durations (Section 11.2;
the proof of Lemma 11.7).
Only the weaker linear bound, with no small-time decay, enters the proof. -/
def exists_optimal_path_of_max_composition.Stmt : Prop :=
  ∀ L : Landscape,
    (∀ (s u t : ℝ) (hsu : s < u) (hut : u < t), HasMaxCompositionAt L s u t hsu hut) →
    (∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (s t : ℝ) (hst : s < t), -(j : ℝ) ≤ s → t ≤ j →
      ∀ x y, |landscapeGain L s t hst x y| ≤ C * (1 + ‖x‖ + ‖y‖)) →
    HasOptimalPaths L

/-- **Lemma 11.13.** At a good scale at `τ`, the difference
of the values to two allowed ends is the same from every allowed start. If both height maxima
from `(-T,f)` are attained at allowed starts, the difference of those maxima is this common
difference.

Pathwise form, with `r = 8^i r₀` and `q = q(r)` represented by their values. We use the composition
and existence of optimal paths supplied by Theorem 11.1 (all times) and Lemma 11.7.
The conclusion about maxima applies to any continuous `f` for which the stated maximisers exist. -/
def eq_landscape_sub_of_good_scale.Stmt : Prop :=
  ∀ (L : Landscape) (τ r q : ℝ), 0 < r →
    (∀ (s u t : ℝ) (hsu : s < u) (hut : u < t), HasMaxCompositionAt L s u t hsu hut) →
    HasOptimalPaths L → IsGoodScaleAt L τ r q →
    ∀ (s₁ t₁ t₂ : ℝ) (y₁ x₁ x₂ : Plane) (h₁₁ : s₁ < t₁) (h₁₂ : s₁ < t₂),
      IsAllowedStart τ r q s₁ y₁ → IsAllowedEnd τ r q t₁ x₁ →
      IsAllowedEnd τ r q t₂ x₂ →
      (∀ (s₂ : ℝ) (y₂ : Plane) (h₂₁ : s₂ < t₁) (h₂₂ : s₂ < t₂),
        IsAllowedStart τ r q s₂ y₂ →
        landscapeValue L s₁ t₁ h₁₁ y₁ x₁ - landscapeValue L s₁ t₂ h₁₂ y₁ x₂ =
          landscapeValue L s₂ t₁ h₂₁ y₂ x₁ - landscapeValue L s₂ t₂ h₂₂ y₂ x₂) ∧
      ∀ (f : C(Plane, ℝ)) (T a₁ a₂ : ℝ) (hT₁ : -T < t₁) (hT₂ : -T < t₂), 0 < T →
        (∀ y, f y + landscapeValue L (-T) t₁ hT₁ y x₁ ≤ a₁) →
        (∀ y, f y + landscapeValue L (-T) t₂ hT₂ y x₂ ≤ a₂) →
        (∃ y, IsAllowedStart τ r q (-T) y ∧
          f y + landscapeValue L (-T) t₁ hT₁ y x₁ = a₁) →
        (∃ y, IsAllowedStart τ r q (-T) y ∧
          f y + landscapeValue L (-T) t₂ hT₂ y x₂ = a₂) →
        a₁ - a₂ =
          landscapeValue L s₁ t₁ h₁₁ y₁ x₁ - landscapeValue L s₁ t₂ h₁₂ y₁ x₂

/-- **Lemma 11.11.** Under (11.17) and the three
meeting conditions on `[-2,-1]`, all optimal paths from allowed starts to allowed ends meet
in that interval, for sufficiently small `ζ` and large `z`.

The proof is pathwise from the two-ended composition law.
The block bounds use the exact three kinds of intervals in (11.17)
(Section 11.4); the good scale has `r = q = 1` and `τ = 0`. -/
def isGoodScaleAt_of_meeting_interval_of_block_bounds.Stmt : Prop :=
  ∀ (δ cStar U : ℝ), 0 < δ → δ ≤ cStar → cStar < 1 / 2 → 1 ≤ U →
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (L : Landscape) (k₀ : ℕ) (ζ z : ℝ), 0 < ζ → ζ ≤ 1 / (200 * C) → C ≤ z →
    (∀ (s u t : ℝ) (hsu : s < u) (hut : u < t), HasMaxCompositionAt L s u t hsu hut) →
    IsMeetingInterval L (-2) (δ / (4 + 4 * cStar)) ζ z →
    (∀ k : ℤ, -(k₀ : ℤ) - 1 ≤ k →
      let a : ℝ := if k = 0 then -8 else
        if k = -(k₀ : ℤ) - 1 then -(8 : ℝ) ^ (-(k₀ : ℤ)) else -(8 : ℝ) ^ (k + 1)
      let b : ℝ := if k = 0 then -2 else
        if k = -(k₀ : ℤ) - 1 then 0 else -(8 : ℝ) ^ k
      ∀ (s t : ℝ) (hst : s < t), a ≤ s → t ≤ b → ∀ x y,
        |landscapeGain L s t hst x y| ≤
          U * (8 : ℝ) ^ max (3 * (k : ℝ) / 4) (δ * k / 2) *
            (1 + ‖x‖ + ‖y‖) ^ (δ / (4 + 4 * cStar))) →
    IsGoodScaleAt L 0 1 1

end KPZ
