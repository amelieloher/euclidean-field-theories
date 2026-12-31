module

public import SigmaModel.Statements.Stable.Limit
import Mathlib.Tactic.FunProp

/-! Signed monomials and their factorial weights for both limits at L6493–L6497. -/

@[expose] public section

open Finset MeasureTheory

namespace SigmaModel.RotorFree

noncomputable section

/-- The product of coordinate factorials of a multi-index. -/
def factorialWeight {σ : Type*} (a : σ →₀ ℕ) : ℝ :=
  a.prod fun _ m => (m.factorial : ℝ)

theorem factorialWeight_eq_prod {σ : Type*} [Fintype σ] (a : σ →₀ ℕ) :
    factorialWeight a = ∏ j, ((a j).factorial : ℝ) :=
  a.prod_fintype _ (by simp)

theorem factorialWeight_pos {σ : Type*} (a : σ →₀ ℕ) : 0 < factorialWeight a :=
  Finset.prod_pos fun _ _ => by positivity

/-- The signed spin coordinate that multiplies a field coordinate. -/
def signedCoordinate {n : ℕ} (q : Sph n) (j : Fin n) : ℂ :=
  (if j.val = 0 then Complex.I else 1) * ((q : Amb n) j : ℂ)

theorem continuous_signedCoordinate {n : ℕ} (j : Fin n) :
    Continuous (fun q : Sph n => signedCoordinate q j) := by
  unfold signedCoordinate
  have h : Continuous (fun q : Sph n => (q : Amb n) j) :=
    (PiLp.continuous_apply 2 _ j).comp continuous_subtype_val
  exact continuous_const.mul (Complex.continuous_ofReal.comp h)

theorem norm_signedCoordinate_le {n : ℕ} (q : Sph n) (j : Fin n) :
    ‖signedCoordinate q j‖ ≤ 1 := by
  have hq : ‖(q : Amb n) j‖ ≤ 1 := (PiLp.norm_apply_le q.1 j).trans (by simp)
  by_cases hj : j.val = 0 <;> simpa [signedCoordinate, hj, norm_mul] using hq

/-- The monomial in signed spin coordinates corresponding to an exponent array. -/
def signedMonomial {V : Type*} {n : ℕ} (a : V × Fin n →₀ ℕ) (q : Config V n) : ℂ :=
  a.prod fun j m => signedCoordinate (q j.1) j.2 ^ m

theorem continuous_signedMonomial {V : Type*} {n : ℕ} (a : V × Fin n →₀ ℕ) :
    Continuous (signedMonomial a) := by
  unfold signedMonomial Finsupp.prod
  exact continuous_finsetProd _ fun j _ =>
    ((continuous_signedCoordinate j.2).comp (continuous_apply j.1)).pow _

theorem norm_signedMonomial_le {V : Type*} {n : ℕ} (a : V × Fin n →₀ ℕ)
    (q : Config V n) : ‖signedMonomial a q‖ ≤ 1 := by
  unfold signedMonomial Finsupp.prod
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_signedCoordinate_le (q j.1) j.2))

theorem probability_productUnif (V : Type*) [Fintype V] (d : ℕ) :
    IsProbabilityMeasure (productUnif V (d + 1)) := by
  have := isProbabilityMeasure_sphUnif (Nat.zero_lt_succ d)
  unfold productUnif
  infer_instance

theorem norm_integral_signedMonomial_le {V : Type*} [Fintype V] {d : ℕ}
    (a : V × Fin (d + 1) →₀ ℕ) :
    ‖∫ q, signedMonomial a q ∂productUnif V (d + 1)‖ ≤ 1 := by
  have := probability_productUnif V d
  calc
    _ ≤ ∫ q, (1 : ℝ) ∂productUnif V (d + 1) :=
      norm_integral_le_of_norm_le (integrable_const _) (ae_of_all _ (norm_signedMonomial_le a))
    _ = 1 := by simp

end

end SigmaModel.RotorFree
