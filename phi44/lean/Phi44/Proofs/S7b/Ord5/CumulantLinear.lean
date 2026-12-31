module

public import Phi44.Proofs.S7b.Ord5.Weighted
public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S7b.Ord5.Algebra
import Phi44.Proofs.S7b.Ord5.ConditionalPath
import Phi44.Proofs.Foundations.Fnd.Cumul.Basic
import Phi44.Proofs.S7b.Calc.Parameter

/-!
# Scalar-factor algebra for the Gaussian remainder terms

The polynomial cancellation at paper line 1513 leaves the remainder
in either of two slots.
-/

open Filter MeasureTheory
open scoped Matrix NNReal

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]
variable {V : TorusField (b * N) → ℝ} {z' : TorusField N} {ys : Fin 5 → TorusSite N}

/-- Linearity in the first scalar factor. -/
public theorem ordFive_cumulant_affine (hlin : JointCumulant.multilinear.Stmt)
    (hprob : IsProbabilityMeasure (conditionalLaw b V z'))
    (hMom : ∀ a : ℝ, Integrable (fun z : TorusField (b * N) => Real.exp (a * ‖z‖))
      (conditionalLaw b V z'))
    {l : ℕ} (F : Fin l → TorusField (b * N) → ℝ) (hF : ∀ i, HasExpGrowth (F i))
    {A B : TorusField (b * N) → ℝ} (hA : HasExpGrowth A) (hB : HasExpGrowth B)
    (a : ℝ) :
    ordFiveCumulant V z' ys (Fin.cons (fun x => a * A x + B x) F) =
      a * ordFiveCumulant V z' ys (Fin.cons A F) + ordFiveCumulant V z' ys (Fin.cons B F) := by
  let Ω := fun (i : Fin 5) z => (blockAvg b N *ᵥ z) (ys i)
  have he (i : Fin (l + 5)) : HasExpGrowth (Fin.append F Ω i) :=
    Fin.addCases (motive := fun i => HasExpGrowth (Fin.append F Ω i))
      (fun j => (Fin.append_left F Ω j).symm ▸ hF j)
      (fun j => (Fin.append_right F Ω j).symm ▸ ordFive_observation_growth (b := b) (ys j)) i
  simp only [ordFiveCumulant, ordFive_append_cons]
  exact ordFive_cumulant_cons_add hlin (Fin.append F Ω) A B a
    (fun i => ordFive_memLp hMom (he i)) (ordFive_memLp hMom hA) (ordFive_memLp hMom hB)

/-- Two scalar factors can be exchanged without changing the observation
tuple. -/
public theorem ordFive_cumulant_pair_comm (A B : TorusField (b * N) → ℝ)
    (hprob : IsProbabilityMeasure (conditionalLaw b V z'))
    (hMom : ∀ a : ℝ, Integrable (fun z : TorusField (b * N) => Real.exp (a * ‖z‖))
      (conditionalLaw b V z')) (hA : HasExpGrowth A) (hB : HasExpGrowth B) :
    ordFiveCumulant V z' ys ![A, B] = ordFiveCumulant V z' ys ![B, A] := by
  let Ω := fun (i : Fin 5) z => (blockAvg b N *ᵥ z) (ys i)
  let F : Fin 7 → TorusField (b * N) → ℝ := Fin.append ![B, A] Ω
  let e := Equiv.swap (0 : Fin 7) 1
  have he : F ∘ e = Fin.append ![A, B] Ω := by
    funext j
    fin_cases j <;> rfl
  change jointCumulant (conditionalLaw b V z') (Fin.append ![A, B] Ω) =
    jointCumulant (conditionalLaw b V z') F
  rw [← he]
  have hg (i : Fin 7) : HasExpGrowth (F i) := by
    refine Fin.addCases (motive := fun i : Fin (2 + 5) => HasExpGrowth (F i)) (fun k => ?_) (fun k => ?_) i
    · fin_cases k
      · exact hB
      · exact hA
    · simpa only [F, Fin.append_right, Ω] using ordFive_observation_growth (b := b) (ys k)
  exact jointCumulantReindex _ _ _ _ F e (by infer_instance) fun Q =>
    calcExpGrowth_integrable hMom (calcExpGrowth_prod F hg Q)

/-- Linear combinations of functions of exponential growth retain
exponential growth. -/
public theorem ordFive_growth_affine {X : Type} [Fintype X] {A B : (X → ℝ) → ℝ}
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
public theorem ordFive_pair_expand_right (hlin : JointCumulant.multilinear.Stmt)
    (hprob : IsProbabilityMeasure (conditionalLaw b V z'))
    (hMom : ∀ a : ℝ, Integrable (fun z : TorusField (b * N) => Real.exp (a * ‖z‖))
      (conditionalLaw b V z'))
    (A B₀ R : TorusField (b * N) → ℝ)
    (hA : HasExpGrowth A) (hB₀ : HasExpGrowth B₀) (hR : HasExpGrowth R) :
    ordFiveCumulant V z' ys ![A, fun z => B₀ z + R z] =
      ordFiveCumulant V z' ys ![A, B₀] + ordFiveCumulant V z' ys ![A, R] := by
  have hB := ordFive_growth_affine hB₀ hR 1
  have ha : ∀ i : Fin 1, HasExpGrowth (![A] i) := fun i =>
    (Fin.fin_one_eq_zero i).symm ▸ hA
  have h := ordFive_cumulant_affine (ys := ys) hlin hprob hMom ![A] ha hB₀ hR 1
  have he (F : TorusField (b * N) → ℝ) : Fin.cons F ![A] = ![F, A] := by
    funext j
    fin_cases j <;> rfl
  simp only [he, one_mul] at h
  rw [ordFive_cumulant_pair_comm A (fun z => B₀ z + R z) hprob hMom hA
      (by simpa only [one_mul] using hB), h,
    ordFive_cumulant_pair_comm B₀ A hprob hMom hB₀ hA,
    ordFive_cumulant_pair_comm R A hprob hMom hR hA]

/-- Expanding both factors leaves only the two remainder terms when
the polynomial pair vanishes. -/
public theorem ordFive_pair_polynomial_remainders (hlin : JointCumulant.multilinear.Stmt)
    (hprob : IsProbabilityMeasure (conditionalLaw b V z'))
    (hMom : ∀ a : ℝ, Integrable (fun z : TorusField (b * N) => Real.exp (a * ‖z‖))
      (conditionalLaw b V z'))
    (A B A₀ B₀ R S : TorusField (b * N) → ℝ)
    (hA : ∀ z, A z = A₀ z + R z) (hB : ∀ z, B z = B₀ z + S z)
    (ha₀ : HasExpGrowth A₀) (hb₀ : HasExpGrowth B₀)
    (hr : HasExpGrowth R) (hs : HasExpGrowth S) (hb : HasExpGrowth B)
    (hz : ordFiveCumulant V z' ys ![A₀, B₀] = 0) :
    ordFiveCumulant V z' ys ![A, B] =
      ordFiveCumulant V z' ys ![R, B] + ordFiveCumulant V z' ys ![A₀, S] := by
  have hb' : ∀ i : Fin 1, HasExpGrowth (![B] i) := fun i =>
    (Fin.fin_one_eq_zero i).symm ▸ hb
  have h := ordFive_cumulant_affine (ys := ys) hlin hprob hMom ![B] hb' ha₀ hr 1
  have he (F : TorusField (b * N) → ℝ) : Fin.cons F ![B] = ![F, B] := by
    funext j
    fin_cases j <;> rfl
  simp only [he, one_mul, ← funext hA] at h
  rw [h]
  nth_rw 1 [funext hB]
  rw [ordFive_pair_expand_right hlin hprob hMom A₀ B₀ S ha₀ hb₀ hs, hz, zero_add, add_comm]

end Phi44.Proofs
