module

public import Phi44.Statements.S7b.WeightedCumulants

/-!
# One, two and three scalar factors in the weighted cumulant bound

These specializations of Corollary 7.12 are used for the terms
in Steps 4, 5 and 7 (paper lines 1469–1518).
-/

open Finset
open scoped Matrix

namespace Phi44.Proofs.Ord24

variable {b N k : ℕ} [NeZero b] [NeZero N]
variable {r q C : ℝ} {w : TorusField (b * N)} {wbar : TorusField N}
variable {V : TorusField (b * N) → ℝ} {z' : TorusField N} {ys : Fin k → TorusSite N}

/-- The scalar factors followed by the block observations. -/
@[expose] public noncomputable def observedCumulant {b N k l : ℕ} [NeZero b] [NeZero N]
    (V : TorusField (b * N) → ℝ) (z' : TorusField N) (ys : Fin k → TorusSite N)
    (F : Fin l → TorusField (b * N) → ℝ) : ℝ :=
  jointCumulant (conditionalLaw b V z')
    (Fin.append F (fun i z => (blockAvg b N *ᵥ z) (ys i)))

/-- The weighted cumulant estimate at one law and a fixed observation tuple. -/
public abbrev ScalarBound {b N k : ℕ} [NeZero b] [NeZero N] (r q C : ℝ)
    (w : TorusField (b * N)) (wbar : TorusField N) (V : TorusField (b * N) → ℝ)
    (z' : TorusField N) (ys : Fin k → TorusSite N) : Prop :=
  ∀ l : ℕ, l = 1 ∨ l = 2 ∨ l = 3 →
    ∀ (σ s : Fin l → ℝ), (∀ j, σ j = 0 ∨ σ j = 1 / 2 ∨ σ j = 1) → ∑ j, σ j ≤ 1 →
    ∀ (F : Fin l → TorusField (b * N) → ℝ),
    (∀ j, IsLocalFactor (r / 16) 5 (s j) (fun x => w x ^ σ j)
      (fun z (_ : Fin 0 → TorusSite (b * N)) => F j z)) →
    |observedCumulant V z' ys F| ≤ C * (∏ j, s j) *
      envGrowth q (fun x => wbar x ^ ∑ j, σ j) ys z'

/-- The factor estimate for one scalar factor. -/
public theorem bound_single (h : ScalarBound r q C w wbar V z' ys)
    {A : TorusField (b * N) → ℝ} {s σ : ℝ}
    (hσ : σ = 0 ∨ σ = 1 / 2 ∨ σ = 1) (hsum : σ ≤ 1)
    (hA : IsLocalFactor (r / 16) 5 s (fun x => w x ^ σ) (fun z (_ : Fin 0 → TorusSite (b * N)) => A z)) :
    |observedCumulant V z' ys ![A]| ≤ C * s * envGrowth q (fun x => wbar x ^ σ) ys z' := by
  have ha (j : Fin 1) : ![σ] j = 0 ∨ ![σ] j = 1 / 2 ∨ ![σ] j = 1 := by
    fin_cases j
    exact hσ
  have hf (j : Fin 1) : IsLocalFactor (r / 16) 5 (![s] j) (fun x => w x ^ ![σ] j)
      (fun z (_ : Fin 0 → TorusSite (b * N)) => ![A] j z) := by
    fin_cases j
    exact hA
  simpa only [Fin.sum_univ_one, Fin.prod_univ_one, Matrix.cons_val_zero] using
    h 1 (Or.inl rfl) ![σ] ![s] ha (by simpa only [Fin.sum_univ_one, Matrix.cons_val_zero] using hsum) ![A] hf

/-- The factor estimate for a pair of scalar factors. -/
public theorem bound_pair (h : ScalarBound r q C w wbar V z' ys)
    {A B : TorusField (b * N) → ℝ} {s t σ η : ℝ}
    (hσ : σ = 0 ∨ σ = 1 / 2 ∨ σ = 1) (hη : η = 0 ∨ η = 1 / 2 ∨ η = 1)
    (hsum : σ + η ≤ 1)
    (hA : IsLocalFactor (r / 16) 5 s (fun x => w x ^ σ) (fun z (_ : Fin 0 → TorusSite (b * N)) => A z))
    (hB : IsLocalFactor (r / 16) 5 t (fun x => w x ^ η) (fun z (_ : Fin 0 → TorusSite (b * N)) => B z)) :
    |observedCumulant V z' ys ![A, B]| ≤ C * (s * t) * envGrowth q (fun x => wbar x ^ (σ + η)) ys z' := by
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
  simpa only [he, hp] using h 2 (Or.inr (Or.inl rfl)) ![σ, η] ![s, t] ha (he.symm ▸ hsum) ![A, B] hf

/-- The factor estimate for three scalar factors. -/
public theorem bound_triple (h : ScalarBound r q C w wbar V z' ys)
    {A B D : TorusField (b * N) → ℝ} {s t u σ η ζ : ℝ}
    (hσ : σ = 0 ∨ σ = 1 / 2 ∨ σ = 1) (hη : η = 0 ∨ η = 1 / 2 ∨ η = 1)
    (hζ : ζ = 0 ∨ ζ = 1 / 2 ∨ ζ = 1) (hsum : σ + η + ζ ≤ 1)
    (hA : IsLocalFactor (r / 16) 5 s (fun x => w x ^ σ) (fun z (_ : Fin 0 → TorusSite (b * N)) => A z))
    (hB : IsLocalFactor (r / 16) 5 t (fun x => w x ^ η) (fun z (_ : Fin 0 → TorusSite (b * N)) => B z))
    (hD : IsLocalFactor (r / 16) 5 u (fun x => w x ^ ζ) (fun z (_ : Fin 0 → TorusSite (b * N)) => D z)) :
    |observedCumulant V z' ys ![A, B, D]| ≤ C * (s * t * u) *
      envGrowth q (fun x => wbar x ^ (σ + η + ζ)) ys z' := by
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
  simpa only [he, hp] using h 3 (Or.inr (Or.inr rfl)) ![σ, η, ζ] ![s, t, u] ha (he.symm ▸ hsum) ![A, B, D] hf

end Phi44.Proofs.Ord24
