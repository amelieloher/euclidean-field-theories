module

public import Phi44Eps.Proofs.S18A.HeatBath.KernelForm
import Phi44Eps.Proofs.Foundations.HeatBath.Exp
import Mathlib.Algebra.BigOperators.Pi

/-!
# The heat-bath dynamics does not depend on the names of the sites

Paper `paper/phi44eps.tex`, lines 9394–9396 ("a nonnegative kernel that is invariant under translations") and 9405. A bijection `e` of the sites intertwines the generators of the two
dynamics, hence the semigroups; it maps the law to the law. So the kernel `I_t` is transported by `e`.
-/

public section

open scoped Matrix

namespace Phi44Eps.Proofs.IsingResponse

open HeatBath

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (e : Y ≃ X) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ)

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- The configurations with the new names. -/
private theorem spinField_relabel (σ : X → Bool) (y : Y) : spinField b (σ ∘ e) y = spinField b σ (e y) := rfl

private theorem gibbs_relabel (σ : X → Bool) : gibbs b (J.submatrix e e) (h ∘ e) (σ ∘ e) = gibbs b J h σ := by
  have hE (τ : X → Bool) : ferroExponent (J.submatrix e e) (h ∘ e) (spinField b (τ ∘ e)) = ferroExponent J h (spinField b τ) := by
    unfold ferroExponent
    rw [← e.sum_comp fun x => ∑ y, J x y * spinField b τ x * spinField b τ y, ← e.sum_comp fun x => h x * spinField b τ x]
    congr 2
    exact Finset.sum_congr rfl fun x _ => e.sum_comp fun y => J (e x) y * spinField b τ (e x) * spinField b τ y
  have hS : ∑ τ : Y → Bool, Real.exp (ferroExponent (J.submatrix e e) (h ∘ e) (spinField b τ)) = ∑ τ : X → Bool, Real.exp (ferroExponent J h (spinField b τ)) := by
    rw [← (Equiv.arrowCongr e.symm (Equiv.refl Bool)).sum_comp]
    exact Finset.sum_congr rfl fun τ _ => congrArg Real.exp (hE τ)
  rw [gibbs, gibbs, hE, hS]

private theorem plusProb_relabel (y : Y) (σ : X → Bool) : plusProb b (J.submatrix e e) (h ∘ e) y (σ ∘ e) = plusProb b J h (e y) σ := by
  have h1 : (bondMatrix (J.submatrix e e) *ᵥ spinField b (σ ∘ e)) y = (bondMatrix J *ᵥ spinField b σ) (e y) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [bondMatrix, Matrix.of_apply, Matrix.submatrix_apply, e.injective.eq_iff, spinField_relabel]
  rw [plusProb, plusProb, h1]
  rfl

/-- The renaming, as a matrix that acts on functions of the configuration. -/
private def relabelMatrix : Matrix (X → Bool) (Y → Bool) ℝ := Matrix.of fun σ τ => if τ = σ ∘ e then 1 else 0

omit [Fintype X] [DecidableEq X] in
private theorem relabelMatrix_mulVec (f : (Y → Bool) → ℝ) (σ : X → Bool) : (relabelMatrix e *ᵥ f) σ = f (σ ∘ e) := by
  simp [relabelMatrix, Matrix.mulVec, dotProduct]

private theorem rate_relabel (f : (Y → Bool) → ℝ) :
    isingRate b J h *ᵥ (relabelMatrix e *ᵥ f) = relabelMatrix e *ᵥ (isingRate b (J.submatrix e e) (h ∘ e) *ᵥ f) := by
  funext σ
  rw [relabelMatrix_mulVec, isingRate_mulVec, isingRate_mulVec, ← e.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hu (s : Bool) : Function.update σ (e y) s ∘ e = Function.update (σ ∘ e) y s := Function.update_comp_eq_of_injective σ e.injective y s
  simp only [resample, relabelMatrix_mulVec, plusProb_relabel, hu]

/-- The semigroup, applied to one spin, with the new names. -/
theorem isingMean_relabel (t : ℝ) (y : Y) (σ : X → Bool) :
    isingMean b (J.submatrix e e) (h ∘ e) t (fun φ => φ y) (σ ∘ e) = isingMean b J h t (fun φ => φ (e y)) σ := by
  have h1 := exp_mulVec_intertwine (A := t • isingRate b J h) (B := t • isingRate b (J.submatrix e e) (h ∘ e)) (relabelMatrix e)
    (fun v => by rw [Matrix.smul_mulVec, Matrix.smul_mulVec, rate_relabel, Matrix.mulVec_smul]) fun τ => spinField b τ y
  have h2 : (relabelMatrix e *ᵥ fun τ => spinField b τ y) = fun σ : X → Bool => spinField b σ (e y) := funext fun σ => relabelMatrix_mulVec e _ σ
  rw [h2] at h1
  rw [isingMean_eq, isingMean_eq, isingHeatBath, isingHeatBath, h1, relabelMatrix_mulVec]

/-- The kernel `I_t` with the new names. -/
theorem delay_relabel (t : ℝ) (x y : Y) : delay b (J.submatrix e e) (h ∘ e) t x y = delay b J h t (e x) (e y) := by
  unfold delay
  rw [← (Equiv.arrowCongr e.symm (Equiv.refl Bool)).sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change gibbs b (J.submatrix e e) (h ∘ e) (σ ∘ e) *
    (spinField b (σ ∘ e) x * (spinField b (σ ∘ e) y - isingMean b (J.submatrix e e) (h ∘ e) t (fun φ => φ y) (σ ∘ e))) = _
  rw [gibbs_relabel, isingMean_relabel, spinField_relabel, spinField_relabel]

end Phi44Eps.Proofs.IsingResponse
