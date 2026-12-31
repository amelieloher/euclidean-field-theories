module

public import Phi44.Proofs.S7b.Ord5.Weighted

/-!
# Two and three scalar factors in the weighted cumulant bound

These specializations of Corollary 7.12 are used for the terms
at paper lines 1511 and 1513.
-/

open Finset
open scoped Matrix

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]
variable {r C : ℝ} {w : TorusField (b * N)} {wbar : TorusField N}
variable {V : TorusField (b * N) → ℝ} {z' : TorusField N} {ys : Fin 5 → TorusSite N}

/-- The weighted cumulant estimate at one law and a fixed observation tuple. -/
public abbrev OrdFiveScalarBound {b N : ℕ} [NeZero b] [NeZero N] (r C : ℝ)
    (w : TorusField (b * N)) (wbar : TorusField N) (V : TorusField (b * N) → ℝ)
    (z' : TorusField N) (ys : Fin 5 → TorusSite N) : Prop :=
  ∀ l : ℕ, l = 2 ∨ l = 3 →
    ∀ (σ s : Fin l → ℝ), (∀ j, σ j = 0 ∨ σ j = 1 / 2 ∨ σ j = 1) → ∑ j, σ j ≤ 1 →
    ∀ (F : Fin l → TorusField (b * N) → ℝ),
    (∀ j, IsLocalFactor (r / 16) 5 (s j) (fun x => w x ^ σ j)
      (fun z (_ : Fin 0 → TorusSite (b * N)) => F j z)) →
    |ordFiveCumulant V z' ys F| ≤ C * (∏ j, s j) *
      envGrowth r (fun x => wbar x ^ ∑ j, σ j) ys z'

/-- The factor estimate for a pair of scalar factors. -/
public theorem ordFive_bound_pair (h : OrdFiveScalarBound r C w wbar V z' ys)
    {A B : TorusField (b * N) → ℝ} {s t σ η : ℝ}
    (hσ : σ = 0 ∨ σ = 1 / 2 ∨ σ = 1) (hη : η = 0 ∨ η = 1 / 2 ∨ η = 1)
    (hsum : σ + η ≤ 1)
    (hA : IsLocalFactor (r / 16) 5 s (fun x => w x ^ σ) (fun z (_ : Fin 0 → TorusSite (b * N)) => A z))
    (hB : IsLocalFactor (r / 16) 5 t (fun x => w x ^ η) (fun z (_ : Fin 0 → TorusSite (b * N)) => B z)) :
    |ordFiveCumulant V z' ys ![A, B]| ≤ C * (s * t) * envGrowth r (fun x => wbar x ^ (σ + η)) ys z' := by
  have ha (j : Fin 2) : ![σ, η] j = 0 ∨ ![σ, η] j = 1 / 2 ∨ ![σ, η] j = 1 := by
    fin_cases j
    · exact hσ
    · exact hη
  have hf (j : Fin 2) : IsLocalFactor (r / 16) 5 (![s, t] j) (fun x => w x ^ ![σ, η] j)
      (fun z (_ : Fin 0 → TorusSite (b * N)) => ![A, B] j z) := by
    fin_cases j
    · exact hA
    · exact hB
  have he : ∑ j, ![σ, η] j = σ + η := Fin.sum_univ_two _
  have hp : ∏ j, ![s, t] j = s * t := Fin.prod_univ_two _
  simpa only [he, hp] using h 2 (Or.inl rfl) ![σ, η] ![s, t] ha (he.symm ▸ hsum) ![A, B] hf

/-- The factor estimate for three scalar factors. -/
public theorem ordFive_bound_triple (h : OrdFiveScalarBound r C w wbar V z' ys)
    {A B D : TorusField (b * N) → ℝ} {s t u σ η ζ : ℝ}
    (hσ : σ = 0 ∨ σ = 1 / 2 ∨ σ = 1) (hη : η = 0 ∨ η = 1 / 2 ∨ η = 1)
    (hζ : ζ = 0 ∨ ζ = 1 / 2 ∨ ζ = 1) (hsum : σ + η + ζ ≤ 1)
    (hA : IsLocalFactor (r / 16) 5 s (fun x => w x ^ σ) (fun z (_ : Fin 0 → TorusSite (b * N)) => A z))
    (hB : IsLocalFactor (r / 16) 5 t (fun x => w x ^ η) (fun z (_ : Fin 0 → TorusSite (b * N)) => B z))
    (hD : IsLocalFactor (r / 16) 5 u (fun x => w x ^ ζ) (fun z (_ : Fin 0 → TorusSite (b * N)) => D z)) :
    |ordFiveCumulant V z' ys ![A, B, D]| ≤ C * (s * t * u) *
      envGrowth r (fun x => wbar x ^ (σ + η + ζ)) ys z' := by
  have ha (j : Fin 3) : ![σ, η, ζ] j = 0 ∨ ![σ, η, ζ] j = 1 / 2 ∨ ![σ, η, ζ] j = 1 := by
    fin_cases j
    · exact hσ
    · exact hη
    · exact hζ
  have hf (j : Fin 3) : IsLocalFactor (r / 16) 5 (![s, t, u] j) (fun x => w x ^ ![σ, η, ζ] j)
      (fun z (_ : Fin 0 → TorusSite (b * N)) => ![A, B, D] j z) := by
    fin_cases j
    · exact hA
    · exact hB
    · exact hD
  have he : ∑ j, ![σ, η, ζ] j = σ + η + ζ := Fin.sum_univ_three _
  have hp : ∏ j, ![s, t, u] j = s * t * u := Fin.prod_univ_three _
  simpa only [he, hp] using h 3 (Or.inr rfl) ![σ, η, ζ] ![s, t, u] ha (he.symm ▸ hsum) ![A, B, D] hf

end Phi44.Proofs
