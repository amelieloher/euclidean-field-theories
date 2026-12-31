module

public import Phi44.Proofs.S7b.Ord24.ScalarBounds
import Phi44.Proofs.S7b.Ord24.ConditionalPath
public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S7b.Ord5.Algebra
import Phi44.Proofs.S7b.Ord5.ConditionalPath
import Mathlib.Tactic.Ring
import Phi44.Proofs.Foundations.Fnd.Cumul.Basic
import Phi44.Proofs.S7b.Calc.Parameter

/-!
# Linearity in the two scalar factors of a quartic cumulant

The interpolation error in paper line 1485 is separated from the
leading cubic–cubic Gaussian cumulant.
-/

open Filter MeasureTheory
open scoped Matrix NNReal

namespace Phi44.Proofs.Ord24

variable {b N : ℕ} [NeZero b] [NeZero N]
variable {V : TorusField (b * N) → ℝ} {z' : TorusField N} {ys : Fin 4 → TorusSite N}

/-- Linearity in the first scalar factor. -/
public theorem cumulantAffine (hlin : JointCumulant.multilinear.Stmt)
    (hprob : IsProbabilityMeasure (conditionalLaw b V z'))
    (hMom : ∀ a : ℝ, Integrable (fun z : TorusField (b * N) => Real.exp (a * ‖z‖))
      (conditionalLaw b V z'))
    {l : ℕ} (F : Fin l → TorusField (b * N) → ℝ) (hF : ∀ i, HasExpGrowth (F i))
    {A B : TorusField (b * N) → ℝ} (hA : HasExpGrowth A) (hB : HasExpGrowth B)
    (a : ℝ) :
    observedCumulant V z' ys (Fin.cons (fun x => a * A x + B x) F) =
      a * observedCumulant V z' ys (Fin.cons A F) + observedCumulant V z' ys (Fin.cons B F) := by
  let Ω := fun (i : Fin 4) z => (blockAvg b N *ᵥ z) (ys i)
  have he (i : Fin (l + 4)) : HasExpGrowth (Fin.append F Ω i) :=
    Fin.addCases (motive := fun i => HasExpGrowth (Fin.append F Ω i))
      (fun j => (Fin.append_left F Ω j).symm ▸ hF j)
      (fun j => (Fin.append_right F Ω j).symm ▸ ordFive_observation_growth (b := b) (ys j)) i
  simp only [observedCumulant, cumulantAppendCons]
  exact ordFive_cumulant_cons_add hlin (Fin.append F Ω) A B a
    (fun i => ordFive_memLp hMom (he i)) (ordFive_memLp hMom hA) (ordFive_memLp hMom hB)

/-- Two scalar factors can be exchanged without changing the observation
tuple. -/
public theorem cumulantPairComm (A B : TorusField (b * N) → ℝ)
    (hprob : IsProbabilityMeasure (conditionalLaw b V z'))
    (hMom : ∀ a : ℝ, Integrable (fun z : TorusField (b * N) => Real.exp (a * ‖z‖))
      (conditionalLaw b V z')) (hA : HasExpGrowth A) (hB : HasExpGrowth B) :
    observedCumulant V z' ys ![A, B] = observedCumulant V z' ys ![B, A] := by
  let Ω := fun (i : Fin 4) z => (blockAvg b N *ᵥ z) (ys i)
  let F : Fin 6 → TorusField (b * N) → ℝ := Fin.append ![B, A] Ω
  let e := Equiv.swap (0 : Fin 6) 1
  have he : F ∘ e = Fin.append ![A, B] Ω := by
    funext j
    fin_cases j <;> rfl
  change jointCumulant (conditionalLaw b V z') (Fin.append ![A, B] Ω) =
    jointCumulant (conditionalLaw b V z') F
  rw [← he]
  have hg (i : Fin 6) : HasExpGrowth (F i) := by
    refine Fin.addCases (motive := fun i : Fin (2 + 4) => HasExpGrowth (F i)) (fun k => ?_) (fun k => ?_) i
    · fin_cases k
      · exact hB
      · exact hA
    · simpa only [F, Fin.append_right, Ω] using ordFive_observation_growth (b := b) (ys k)
  exact jointCumulantReindex _ _ _ _ F e (by infer_instance) fun Q =>
    calcExpGrowth_integrable hMom (calcExpGrowth_prod F hg Q)

/-- Linear combinations of functions of exponential growth retain
exponential growth. -/
private theorem growthAffine {X : Type} [Fintype X] {A B : (X → ℝ) → ℝ}
    (hA : HasExpGrowth A) (hB : HasExpGrowth B) (a : ℝ) :
    HasExpGrowth (fun z => a * A z + B z) := by
  obtain ⟨hAc, C, c, hC⟩ := hA
  obtain ⟨hBc, D, d, hD⟩ := hB
  have hC₀ : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  have hD₀ : 0 ≤ D := by simpa using (abs_nonneg _).trans (hD 0)
  refine ⟨(continuous_const.mul hAc).add hBc, |a| * C + D, max c d, fun z => ?_⟩
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, add_mul, mul_assoc]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (hC z).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) hC₀)
  · exact (hD z).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) hD₀)

/-- Expand the second factor of a pair about its polynomial part. -/
public theorem pairExpandRight (hlin : JointCumulant.multilinear.Stmt)
    (hprob : IsProbabilityMeasure (conditionalLaw b V z'))
    (hMom : ∀ a : ℝ, Integrable (fun z : TorusField (b * N) => Real.exp (a * ‖z‖))
      (conditionalLaw b V z'))
    (A B₀ R : TorusField (b * N) → ℝ)
    (hA : HasExpGrowth A) (hB₀ : HasExpGrowth B₀) (hR : HasExpGrowth R) :
    observedCumulant V z' ys ![A, fun z => B₀ z + R z] =
      observedCumulant V z' ys ![A, B₀] + observedCumulant V z' ys ![A, R] := by
  have hB := growthAffine hB₀ hR 1
  have ha : ∀ i : Fin 1, HasExpGrowth (![A] i) := fun i =>
    (Fin.fin_one_eq_zero i).symm ▸ hA
  have h := cumulantAffine (ys := ys) hlin hprob hMom ![A] ha hB₀ hR 1
  have he (F : TorusField (b * N) → ℝ) : Fin.cons F ![A] = ![F, A] := by
    funext j
    fin_cases j <;> rfl
  simp only [he, one_mul] at h
  rw [cumulantPairComm A (fun z => B₀ z + R z) hprob hMom hA
      (by simpa only [one_mul] using hB), h,
    cumulantPairComm B₀ A hprob hMom hB₀ hA,
    cumulantPairComm R A hprob hMom hR hA]

/-- After subtracting the polynomial pair, only the terms with a
remainder factor survive. -/
public theorem pairPolynomialRemainders (hlin : JointCumulant.multilinear.Stmt)
    (hprob : IsProbabilityMeasure (conditionalLaw b V z'))
    (hMom : ∀ a : ℝ, Integrable (fun z : TorusField (b * N) => Real.exp (a * ‖z‖))
      (conditionalLaw b V z'))
    (A B A₀ B₀ R S : TorusField (b * N) → ℝ)
    (hA : ∀ z, A z = A₀ z + R z) (hB : ∀ z, B z = B₀ z + S z)
    (ha₀ : HasExpGrowth A₀) (hb₀ : HasExpGrowth B₀)
    (hr : HasExpGrowth R) (hs : HasExpGrowth S) (hb : HasExpGrowth B) :
    observedCumulant V z' ys ![A, B] - observedCumulant V z' ys ![A₀, B₀] =
      observedCumulant V z' ys ![R, B] + observedCumulant V z' ys ![A₀, S] := by
  have hb' : ∀ i : Fin 1, HasExpGrowth (![B] i) := fun i =>
    (Fin.fin_one_eq_zero i).symm ▸ hb
  have h := cumulantAffine (ys := ys) hlin hprob hMom ![B] hb' ha₀ hr 1
  have he (F : TorusField (b * N) → ℝ) : Fin.cons F ![B] = ![F, B] := by
    funext j
    fin_cases j <;> rfl
  simp only [he, one_mul, ← funext hA] at h
  rw [h]
  nth_rw 1 [funext hB]
  rw [pairExpandRight hlin hprob hMom A₀ B₀ S ha₀ hb₀ hs]
  ring

end Phi44.Proofs.Ord24
