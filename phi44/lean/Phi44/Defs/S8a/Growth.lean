module

public import Phi44.Defs.S7.Admissible

/-!
# Growth bounds on functions of the field (paper lines 1880–1881, 1934)

* `DerivBound ϱ k F K`: `|∂^k F(φ)| ≤ K ⟦1⟧_ϱ(·; φ)` for all fields `φ`, entry by entry (the form of the hypotheses and
  conclusions of Lemmas 8.5 and 8.8, `e.error`, `e.higher`).
* `HasExpGrowthDerivsThrough k F`: `F` is `C^k` and for every order `j ≤ k`, order `0` included, there are `C, a` with
  `‖∂^j F(φ)‖ ≤ C e^{a‖φ‖}` (sup norm of the field; all norms are equivalent on the finite-dimensional space of fields). This
  is the class on which Lemma 8.6 (ii) and (iii) are stated: (ii) with `k = 0`, (iii) at the order `k` (line 1881). Lemma 8.21
  applies them to an odd observable `F` (lines 2539, 2545) of which only the derivatives up to the third are bounded, and the
  proof of (iii) at the order `k` reads the derivatives of `F` up to the order `k` only.
* `HasExpGrowthDerivs F`: "smooth `F` with derivatives of at most exponential growth" (Lemma 8.6 (ii), line 1880): all orders.
  It implies `HasExpGrowthDerivsThrough k F` for every `k` (`HasExpGrowthDerivs.through`).
-/

@[expose] public section

namespace Phi44

variable {N : ℕ} [NeZero N]

/-- `|∂^k F(φ)| ≤ K ⟦1⟧_ϱ(·; φ)` for every field `φ` and all sites, entry by entry. -/
def DerivBound (ϱ : ℝ) (k : ℕ) (F : TorusField N → ℝ) (K : ℝ) : Prop :=
  ∀ (φ : TorusField N) (xs : Fin k → TorusSite N), |derivEntry k F φ xs| ≤ K * envGrowth ϱ 1 xs φ

open scoped ContDiff in
/-- "Smooth `F` with derivatives of at most exponential growth" (paper line 1880). -/
def HasExpGrowthDerivs (F : TorusField N → ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ ∀ k : ℕ, ∃ C a : ℝ, ∀ φ, ‖iteratedFDeriv ℝ k F φ‖ ≤ C * Real.exp (a * ‖φ‖)

/-- `F` is `C^k` and its derivatives of the orders `0, …, k` have at most exponential growth (paper lines 1880–1881, at a
finite order). -/
def HasExpGrowthDerivsThrough (k : ℕ) (F : TorusField N → ℝ) : Prop :=
  ContDiff ℝ k F ∧ ∀ j ≤ k, ∃ C a : ℝ, ∀ φ, ‖iteratedFDeriv ℝ j F φ‖ ≤ C * Real.exp (a * ‖φ‖)

/-- The class of line 1880 is contained in the class of every finite order. -/
theorem HasExpGrowthDerivs.through {F : TorusField N → ℝ} (h : HasExpGrowthDerivs F) (k : ℕ) :
    HasExpGrowthDerivsThrough k F :=
  ⟨contDiff_infty.1 h.1 k, fun j _ => h.2 j⟩

end Phi44
