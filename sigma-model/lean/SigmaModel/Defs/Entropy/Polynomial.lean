module

public import SigmaModel.Defs.Stable.Law

/-!
# Profile polynomials
Nodes x.tilt.profile (admissibility only), u.tilt.harmoniccone,
P2:L5225–5229, L5381–5385. The coefficient norm is `rotorCoeffNorm`.
-/

@[expose] public section

open MvPolynomial

namespace SigmaModel

/-- A common open half-space for a finite array of real vectors. -/
def AdmissibleProfile {A : Type*} {n : ℕ} (u : A × Fin n → ℝ) : Prop :=
  ∃ e : Sph n, ∀ a : A, 0 < ∑ i : Fin n, u (a, i) * (e : Amb n) i

/-- Trace of the Hessian with respect to one vector argument. -/
noncomputable def profileLaplacian {A : Type*} {n : ℕ}
    (a : A) (P : MvPolynomial (A × Fin n) ℝ) :
    MvPolynomial (A × Fin n) ℝ :=
  ∑ i : Fin n, pderiv (a, i) (pderiv (a, i) P)

end SigmaModel
