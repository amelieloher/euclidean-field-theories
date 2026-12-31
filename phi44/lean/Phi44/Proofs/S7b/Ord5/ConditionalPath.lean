module

public import Phi44.Proofs.S7b.Ord5.Weighted
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S7b.Ord5.Convolution
import Phi44.Proofs.S7b.Ord5.Geometry
import Phi44.Proofs.S7b.Ord5.Parameter
import Phi44.Proofs.S7b.Ord5.Interpolation
public import Phi44.Proofs.S7b.Ord5.Polynomials

/-!
# Differentiating a conditional cumulant with five observations

The observation tuple is fixed along parameter paths, as in paper
lines 1421–1425 and 1453–1458.
-/

open Filter MeasureTheory
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- Every block observation grows at most exponentially in the fine field. -/
public theorem ordFive_observation_growth (y : TorusSite N) :
    HasExpGrowth (fun z : TorusField (b * N) => (blockAvg b N *ᵥ z) y) := by
  let L : TorusField (b * N) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj y).comp (blockAvg b N).mulVecLin.toContinuousLinearMap
  refine ⟨L.continuous, ‖L‖, 1, fun z => ?_⟩
  change |L z| ≤ ‖L‖ * Real.exp (1 * ‖z‖)
  rw [← Real.norm_eq_abs, one_mul]
  exact (L.le_opNorm z).trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (norm_nonneg _))

/-- The extra scalar factor precedes the observation tuple. -/
public theorem ordFive_append_cons {α : Type} {l : ℕ} (a : α) (F : Fin l → α) (Ω : Fin 5 → α) :
    Fin.append (Fin.cons a F) Ω = Fin.cons a (Fin.append F Ω) := by
  rw [Fin.append_cons]
  congr 1

/-- The parameter derivative for any affine path of fine energies. -/
public theorem ordFive_conditional_parameter (hparam : JointCumulant.DerivParameter.Stmt)
    {V : ℝ → TorusField (b * N) → ℝ} {G : TorusField (b * N) → ℝ}
    (hV : ∀ t, V t = fun x => V 0 x + t * G x)
    (hV₀ : ContDiff ℝ ∞ (V 0)) (hG : HasBoundedHigherDerivs G) {c t : ℝ} (hc : 0 < c)
    (z' : TorusField N) (ys : Fin 5 → TorusSite N)
    (hco : HessianGE c (conditionalPotential b (V t) z'))
    {l : ℕ} (F : Fin l → TorusField (b * N) → ℝ) (hF : ∀ i, HasExpGrowth (F i)) :
    HasDerivAt (fun s => ordFiveCumulant (V s) z' ys F)
      (-ordFiveCumulant (V t) z' ys (Fin.cons G F)) t := by
  let Ω := fun (i : Fin 5) z => (blockAvg b N *ᵥ z) (ys i)
  have he (s : ℝ) : conditionalPotential b (V s) z' =
      fun x => conditionalPotential b (V 0) z' x + s * G x := by
    funext x
    rw [hV s]
    simp only [conditionalPotential]
    ring
  have H := ordFive_cumulant_parameter hparam (ordFive_potential_hessian hV₀ z').1
    hG (ordFive_hasExpGrowth hG) hc (he t ▸ hco) (by omega : 1 ≤ l + 5)
    (Fin.append F Ω) (Fin.addCases
      (motive := fun i => HasExpGrowth (Fin.append F Ω i))
      (fun i => (Fin.append_left F Ω i).symm ▸ hF i)
      (fun i => (Fin.append_right F Ω i).symm ▸ ordFive_observation_growth (b := b) (ys i)))
  simp_rw [← he] at H
  simpa only [ordFiveCumulant, ordFive_append_cons, conditionalLaw, Ω] using H

/-- Uniform control of the inserted factor controls the change of a
conditional cumulant between the endpoints of the affine path. -/
public theorem ordFive_conditional_change (hparam : JointCumulant.DerivParameter.Stmt)
    {V : ℝ → TorusField (b * N) → ℝ} {G : TorusField (b * N) → ℝ}
    (hV : ∀ t, V t = fun x => V 0 x + t * G x)
    (hV₀ : ContDiff ℝ ∞ (V 0)) (hG : HasBoundedHigherDerivs G) {c : ℝ} (hc : 0 < c)
    (z' : TorusField N) (ys : Fin 5 → TorusSite N)
    (hco : ∀ t ∈ Set.Icc (0 : ℝ) 1, HessianGE c (conditionalPotential b (V t) z'))
    {l : ℕ} (F : Fin l → TorusField (b * N) → ℝ) (hF : ∀ i, HasExpGrowth (F i))
    {C : ℝ} (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |ordFiveCumulant (V t) z' ys (Fin.cons G F)| ≤ C) :
    |ordFiveCumulant (V 1) z' ys F - ordFiveCumulant (V 0) z' ys F| ≤ C := by
  let f (t : ℝ) := ordFiveCumulant (V t) z' ys F
  let g (t : ℝ) := -ordFiveCumulant (V t) z' ys (Fin.cons G F)
  change |f 1 - f 0| ≤ C
  refine ordFive_interpolation (f := f) (g := g) ?_ ?_
  · intro t ht
    exact ordFive_conditional_parameter hparam hV hV₀ hG hc z' ys (hco t ht) F hF
  · intro t ht
    exact (abs_neg _).trans_le (hbound t ht)

/-- Taylor monomials have at most exponential growth. -/
public theorem ordFive_taylor_growth (F : TorusField N → ℝ) (n : ℕ) :
    HasExpGrowth (ordFiveTaylorTerm F n) := by
  let A := iteratedFDeriv ℝ n F 0
  let a := (↑n.factorial : ℝ)⁻¹
  refine ⟨(ordFive_taylor_smooth F n).continuous, |a| * ‖A‖, (n : ℝ), fun z => ?_⟩
  change |a * A (fun _ => z)| ≤ _
  rw [abs_mul, ← Real.norm_eq_abs (A _), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (A.le_opNorm _).trans
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) n)
    (norm_nonneg _)

end Phi44.Proofs
