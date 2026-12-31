module

public import Phi44Eps.Statements.S5.FieldStatements
import Phi44Eps.Proofs.Foundations.CumulantDerivative.Derivative
import Phi44Eps.Proofs.Foundations.CumulantDerivative.Map
import Phi44Eps.Proofs.Foundations.FerroLaw.Derivative
import Phi44Eps.Proofs.S5.Field.Monotone
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The mean and the covariance are differentiable in the field

Paper `paper/phi44eps.tex`, lines 201, 929 and 950. The target is `fieldDerivatives`. The derivative of `E_{h+tf}[F]` is `cov_h(F, ⟨f,φ⟩)`. For `F = φ(x)` this is
`∑_y G(h)(x,y) f(y)`. The covariance is the cumulant of two spins, and the derivative of a cumulant along the family is the cumulant with the entry `⟨f,φ⟩` added.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

variable {X : Type*} [Fintype X]

private theorem expBounded_apply (x : X) : ExpBounded fun φ : X → ℝ => φ x := by
  refine ⟨1, fun φ => ?_⟩
  have h1 : |φ x| ≤ ∑ y, |φ y| := Finset.single_le_sum (f := fun y => |φ y|) (fun y _ => abs_nonneg _) (Finset.mem_univ x)
  linarith [Real.add_one_le_exp (1 * ∑ y, |φ y|)]

private theorem expBounded_prod {ι : Type*} (Q : Finset ι) (x : ι → X) : ExpBounded fun φ : X → ℝ => ∏ i ∈ Q, φ (x i) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simpa using expBounded_const (X := X) 1
  | insert i Q hi ih =>
    simp only [Finset.prod_insert hi]
    exact expBounded_mul (expBounded_apply _) ih

private theorem ferroExponent_zero_left (f : X → ℝ) : ferroExponent 0 f = linearSum Finset.univ f := by
  funext φ
  simp [ferroExponent, linearSum]

/-- A joint cumulant does not depend on the names of its entries. -/
private theorem jointCumulant_comp_equiv {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (μ : Measure Ω) (e : κ ≃ ι) (F : ι → Ω → ℝ) : jointCumulant μ (fun k => F (e k)) = jointCumulant μ F := by
  have h := CumulantDerivative.partitionSum_map (s := (Finset.univ : Finset κ)) e.toEmbedding fun B => ∫ ω, ∏ i ∈ B, F i ω ∂μ
  rw [Finset.map_univ_equiv] at h
  simp only [Finset.prod_map, Equiv.coe_toEmbedding] at h
  exact h.symm

/-- The derivative of a mean in the field: `d/dt E_{h+tf}[F] = cov_h(F, ⟨f,φ⟩)` at `t = 0`. -/
theorem hasDerivAt_integral_field {X : Type} [Fintype X] {g : ℝ≥0∞} {b : ℝ} (hgb : IsFerroParam g b) (J : Matrix X X ℝ) (h f : X → ℝ)
    {F : (X → ℝ) → ℝ} (hF : Continuous F) (hb : ExpBounded F) :
    HasDerivAt (fun t : ℝ => ∫ φ, F φ ∂ferroLaw g b J (h + t • f)) (cov[F, linearSum Finset.univ f; ferroLaw g b J h]) 0 := by
  have key := ferroLawDerivative X g b (fun _ => J) (fun t => h + t • f) 0 f 0 hgb (fun x y => hasDerivAt_const _ _)
    (fun x => by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (f x)).const_add (h x)) F hF hb
  simpa only [ferroExponent_zero_left, zero_smul, add_zero] using key

/-- **The mean and the covariance as derivatives in the field.** -/
theorem fieldDerivatives : Phi44Eps.FieldDerivatives.Stmt := by
  intro X _ g b J h f hgb _
  have hg := hgb.1
  have hP := isProbabilityMeasure_ferroLaw hg b J h
  have hW : Continuous (linearSum Finset.univ f) := ferroExponent_zero_left f ▸ continuous_ferroExponent 0 f
  have hWb : ExpBounded (linearSum Finset.univ f) := ferroExponent_zero_left f ▸ expBounded_ferroExponent 0 f
  refine ⟨hasExpMoments_ferroLaw hg b J h, fun x => ?_, fun x y => ?_⟩
  · refine (hasDerivAt_integral_field hgb J h f (continuous_apply x) (expBounded_apply x)).congr_deriv ?_
    rw [covariance_ferroLaw hg b J h (continuous_apply x) (expBounded_apply x) hW hWb]
    have h1 : ∀ y, Integrable (fun φ : X → ℝ => f y * φ y) (ferroLaw g b J h) := fun y =>
      (integrable_ferroLaw hg b J h (continuous_apply y) (expBounded_apply y)).const_mul _
    have h2 : ∀ y, Integrable (fun φ : X → ℝ => f y * (φ x * φ y)) (ferroLaw g b J h) := fun y =>
      (integrable_ferroLaw hg b J h ((continuous_apply x).mul (continuous_apply y))
        (expBounded_mul (expBounded_apply x) (expBounded_apply y))).const_mul _
    simp only [linearSum, Finset.mul_sum, mul_left_comm _ (f _)]
    rw [integral_finsetSum _ fun y _ => h1 y, integral_finsetSum _ fun y _ => h2 y, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [fieldCov, covariance_ferroLaw hg b J h (continuous_apply x) (expBounded_apply x) (continuous_apply y) (expBounded_apply y),
      integral_const_mul, integral_const_mul]
    ring
  · let z : Fin 2 → X := ![x, y]
    have key := jointCumulantFamilyDerivative (X → ℝ) (fun t => ferroLaw g b J (h + t • f)) (Fin 2) (fun i φ => φ (z i))
      (linearSum Finset.univ f) Set.univ 0 fun Q _ => by
        have hc : Continuous fun φ : X → ℝ => ∏ i ∈ Q, φ (z i) := by fun_prop
        have h1 := hasDerivAt_integral_field hgb J h f hc (expBounded_prod Q z)
        rw [covariance_ferroLaw hg b J h hc (expBounded_prod Q z) hW hWb] at h1
        simpa only [zero_smul, add_zero] using h1.hasDerivWithinAt
    rw [hasDerivWithinAt_univ] at key
    simp only [zero_smul, add_zero] at key
    have hcov : ∀ t : ℝ, fieldCov (ferroLaw g b J (h + t • f)) x y =
        jointCumulant (ferroLaw g b J (h + t • f)) fun (i : Fin 2) (φ : X → ℝ) => φ (z i) := fun t => by
      rw [jointCumulant_fin_two, fieldCov, covariance_ferroLaw hg b J _ (continuous_apply x) (expBounded_apply x) (continuous_apply y)
        (expBounded_apply y)]
      rfl
    have hthree : jointCumulant (ferroLaw g b J h) ![fun φ => φ x, fun φ => φ y, linearSum Finset.univ f] =
        jointCumulant (ferroLaw g b J h) fun o : Option (Fin 2) => o.elim (linearSum Finset.univ f) fun i φ => φ (z i) := by
      rw [← jointCumulant_comp_equiv _ (finSuccEquivLast (n := 2))]
      congr 1
      funext i
      fin_cases i <;> rfl
    simp only [hcov, hthree]
    exact key

end Phi44Eps.Proofs
