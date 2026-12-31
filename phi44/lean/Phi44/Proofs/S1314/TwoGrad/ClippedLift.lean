module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S12.ChainRule
public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.LiftedProfiles
import Phi44.Proofs.S1314.TwoGrad.WeakDomain

/-!
# Weak gradient of the lifted clipped test

The pointwise score bound also holds for the weak gradient,
as needed in the weighted transfer estimate at line 5317.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

private theorem partial_cast {X : Type*} [DecidableEq X] [Fintype X] {θ : (X → ℝ) → ℝ}
    (hθ : Differentiable ℝ θ) (x : X) (φ : X → ℝ) :
    partialAt (fun ψ => (θ ψ : ℂ)) x φ = ((partialAt θ x φ : ℝ) : ℂ) :=
  congrArg (fun D : (X → ℝ) →L[ℝ] ℂ => D (Pi.single x 1))
    (Complex.ofRealCLM.hasFDerivAt.comp φ (hθ φ).hasFDerivAt).fderiv

/-- A real lifted coefficient, viewed as complex, has the same
pointwise weak-gradient bound. -/
public theorem real_lift_weak_gradient {X : Type*} [Fintype X] [DecidableEq X]
    {μ : Measure (X → ℝ)} [IsFiniteMeasure μ] {a : ℝ} (ha : 0 ≤ a)
    (θ : (X → ℝ) → ℝ) (Θ : (X → ℝ) → ℂ) (hθ : Differentiable ℝ θ)
    (hΘ : MemLp Θ 2 μ) (hc : ∀ φ, (θ φ : ℂ) = Θ φ)
    (hB : ∀ φ, ∑ x, partialAt θ x φ ^ 2 ≤ a ^ 2) :
    IsWeakGrad μ Θ (classicalGrad Θ) ∧ ∀ φ, ∑ x, ‖classicalGrad Θ φ x‖ ^ 2 ≤ a ^ 2 := by
  have he : Θ = fun φ => (θ φ : ℂ) := (funext hc).symm
  have hP (x : X) (φ : X → ℝ) : ‖partialAt Θ x φ‖ = |partialAt θ x φ| := by
    rw [he, partial_cast hθ, Complex.norm_real, Real.norm_eq_abs]
  have hBd (x : X) (φ : X → ℝ) : ‖partialAt Θ x φ‖ ≤ a := by
    have hh := Finset.single_le_sum (f := fun x => partialAt θ x φ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ x)
    rw [hP]
    exact le_of_sq_le_sq ((sq_abs _).trans_le (hh.trans (hB φ))) ha
  have hDiff : Differentiable ℝ Θ := he.symm ▸ (Complex.ofRealCLM.differentiable.comp hθ)
  refine ⟨weakGrad_of_bounded_partials hDiff hΘ (fun x => ⟨a,hBd x⟩), fun φ => ?_⟩
  calc
    _ = ∑ x, partialAt θ x φ ^ 2 := Finset.sum_congr rfl fun x _ => by
      rw [show classicalGrad Θ φ x = partialAt Θ x φ from rfl, hP, sq_abs]
    _ ≤ _ := hB φ

/-- Multiplication by a sum of finitely many bounded lifted
coefficients preserves square integrability of each column. -/
public theorem bounded_profile_multiple_memLp {X Y I : Type*} [Fintype I] [MeasurableSpace X]
    {μ : Measure X} (N : X → Y → ℂ) (p : I → Y → ℝ) (θ : X → I → ℂ)
    (hN : ∀ x, MemLp (fun φ => N φ x) 2 μ) (hθ : ∀ y, MemLp (fun φ => θ φ y) 2 μ)
    {a : ℝ} (ha : 0 ≤ a) (hB : ∀ φ y, ‖θ φ y‖ ≤ a) (x : Y) :
    MemLp (fun φ => N φ x * ∑ y, (p y x : ℂ) * θ φ y) 2 μ := by
  let V (φ : X) := ∑ y, (p y x : ℂ) * θ φ y
  let A := ∑ y, |p y x| * a
  have hA : 0 ≤ A := Finset.sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) ha
  have hV : MemLp V 2 μ := memLp_finsetSum _ fun y _ => (hθ y).const_mul _
  refine ((hN x).const_mul (A : ℂ)).mono ((hN x).aestronglyMeasurable.mul hV.aestronglyMeasurable)
    (ae_of_all _ fun φ => ?_)
  have hB' : ‖V φ‖ ≤ A := (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB φ y) (abs_nonneg _))
  change ‖N φ x * V φ‖ ≤ ‖(A : ℂ) * N φ x‖
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hA,mul_comm A]
  exact mul_le_mul_of_nonneg_left hB' (norm_nonneg _)

end Phi44.Proofs.TwoGrad
