module

public import SigmaModel.Defs.Moves.Match

/-! u.cpt.local-drop-test (P2:L1726–1738, L1769). Local increment carriers. -/

@[expose] public section

open MeasureTheory SigmaModel.Compact

namespace SigmaModel.Compact

noncomputable section

/-- Pairs of fields that agree off A and have short chords on the r-neighbourhood of A. -/
def IncrementPairs {R n : ℕ} [NeZero R] (τ : ℝ) (A : Finset (Site R R)) (r : ℕ) :
    Set (Config (Site R R) n × Config (Site R R) n) :=
  {z | (∀ x ∉ A, z.1 x = z.2 x) ∧
    ∀ e : Bond R, e.1 ∈ neighbourhood A r → e.tip ∈ neighbourhood A r →
      chord z.1 e < τ ∧ chord z.2 e < τ}

/-- The pair of the first field of `w` and that field with its values on `A` replaced by the
values of the second field of `w`. P2:L1724. -/
def replaceOn {R n : ℕ} (A : Finset (Site R R))
    (w : Config (Site R R ⊕ Site R R) n) : Config (Site R R) n × Config (Site R R) n :=
  (w ∘ Sum.inl, fun x => if x ∈ A then w (.inr x) else w (.inl x))

open scoped ContDiff in
/-- A computed increment of U that reads the fields near the changed set only. -/
def LocalIncrement {R n : ℕ} [NeZero R] (τ C agr : ℝ) (s l r : ℕ)
    (U : Config (Site R R) n → ℝ)
    (Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ) : Prop :=
  ∀ (A : Finset (Site R R)) (y : Site R R), A ⊆ ball y l →
    (∀ z ∈ IncrementPairs (n := n) τ A r, ∀ z' ∈ IncrementPairs (n := n) τ A r,
      (∀ x ∈ neighbourhood A r, z.1 x = z'.1 x ∧ z.2 x = z'.2 x) →
      Δ A z.1 z.2 = Δ A z'.1 z'.2) ∧
    (∀ z ∈ IncrementPairs (n := n) τ A r, ∀ a : Amb n ≃ₗᵢ[ℝ] Amb n,
      Δ A (rotConfig a z.1) (rotConfig a z.2) = Δ A z.1 z.2) ∧
    ContDiffOn ℝ ∞ (normalizedExtension fun w => Δ A (replaceOn (n := n) A w).1 (replaceOn A w).2)
      (ambientChart {w | replaceOn A w ∈ IncrementPairs τ A r}) ∧
    ∀ q ∈ chart τ, ∀ q' ∈ chart τ, (∀ x ∉ A, q x = q' x) →
      |Δ A q q' - (U q' - U q)| ≤ C * A.card * Real.exp (-agr * s)

/-- Exact equality of computed increments on matches. -/
def IncrementsAgree {R R' n : ℕ} [NeZero R] [NeZero R'] (τ : ℝ) (l r : ℕ) (same : Bool)
    (Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ)
    (Δ' : Finset (Site R' R') → Config (Site R' R') n → Config (Site R' R') n → ℝ) : Prop :=
  ∀ (A : Finset (Site R R)) (A' : Finset (Site R' R')) (y : Site R R) (S : ℕ),
    A ⊆ ball y l → r ≤ S → ∀ m : Match A A' S, m.sameGrid = same →
    ∀ z ∈ IncrementPairs (n := n) τ A r, ∀ z' ∈ IncrementPairs (n := n) τ A' r,
      m.agree z.1 z'.1 → m.agree z.2 z'.2 → Δ A z.1 z.2 = Δ' A' z'.1 z'.2

end
end SigmaModel.Compact
