module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.OneSite.ByParts
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Lebowitz.Moments
import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# The mass and the susceptibility on a torus

Paper `paper/phi44eps.tex`, lines 1902–1911. On the torus of side `N` the sum `χ_N = ∑_x G_N(x)` is finite. Integration by parts in `φ(0)` against `∑_x φ(x)` gives
`1 = (λ + d_R) χ_N + g ∑_x E[φ(0)³φ(x)]`, and by Lemma 5.1 every term of the last sum is between `G_N(0)G_N(x)` and `3G_N(0)G_N(x)`.

* `quartic_ge`, `quartic_le`: the bounds of the terms.
* `torus_identity`: the identity.
* `torus_massComparison`: `(λ + d_R + g G_N(0)) χ_N ≤ 1 ≤ (λ + d_R + 3g G_N(0)) χ_N`.
-/

public section

open Finset MeasureTheory Phi44Eps.Proofs.OneSite
open scoped ENNReal

namespace Phi44Eps.Proofs.Mass

section Moments

variable {X : Type} [Fintype X] {g : ℝ≥0∞} {b : ℝ} {J : Matrix X X ℝ}

/-- `E[φ(z)²] E[φ(z)φ(x)] ≤ E[φ(x)φ(z)³]`: the covariance of `φ(z)²` and `φ(z)φ(x)` is nonnegative. -/
theorem quartic_ge (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (z x : X) :
    pairMoment (ferroLaw g b J 0) z z * pairMoment (ferroLaw g b J 0) z x ≤ ∫ φ, φ x * φ z ^ 3 ∂ferroLaw g b J 0 := by
  have := isProbabilityMeasure_ferroLaw hgb.1 b J 0
  have h := (((correlationInequalitiesGriffiths X g).1 b J hgb hJ).2 2 2 ![z, z] ![z, x]).2
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hL (u v : X) : MemLp (fun φ : X → ℝ => φ u * φ v) 2 (ferroLaw g b J 0) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop : Measurable _).aestronglyMeasurable).2 ?_
    exact integrable_ferroLaw hgb.1 b J 0 (by fun_prop) (expBounded_pow (expBounded_mul (expBounded_apply u) (expBounded_apply v)) 2)
  rw [ProbabilityTheory.covariance_eq_sub (hL z z) (hL z x)] at h
  refine (sub_nonneg.1 h).trans_eq (integral_congr_ae (.of_forall fun φ => ?_))
  simp only [Pi.mul_apply]
  ring

/-- `E[φ(x)φ(z)³] ≤ 3 E[φ(z)²] E[φ(z)φ(x)]`, from (e.ferro.newman). -/
theorem quartic_le (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (z x : X) :
    ∫ φ, φ x * φ z ^ 3 ∂ferroLaw g b J 0 ≤ 3 * (pairMoment (ferroLaw g b J 0) z z * pairMoment (ferroLaw g b J 0) z x) := by
  have h := (correlationInequalitiesMoments X g b J hgb hJ).2.1 3 (fun _ => z) x
  have h1 (i : Fin 3) : spinMoment (ferroLaw g b J 0) (univ.erase i) (fun _ => z) = pairMoment (ferroLaw g b J 0) z z := by
    simp only [spinMoment, pairMoment, prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    exact integral_congr_ae (.of_forall fun φ => pow_two _)
  have h2 : pairMoment (ferroLaw g b J 0) x z = pairMoment (ferroLaw g b J 0) z x :=
    integral_congr_ae (.of_forall fun φ => mul_comm _ _)
  simp only [prod_const, h1, h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  refine h.trans_eq ?_
  push_cast
  ring

/-- Integration by parts in `φ(z)` against `∑_x φ(x)`. -/
theorem parts_sum [DecidableEq X] (hg : 0 < g) (ht : g < ⊤) (b : ℝ) (hJ : J.IsSymm) (z : X) :
    1 = g.toReal * ∑ x, ∫ φ, φ x * φ z ^ 3 ∂ferroLaw g b J 0 - ∑ y, J z y * ∑ x, pairMoment (ferroLaw g b J 0) x y := by
  have := isProbabilityMeasure_ferroLaw hg b J 0
  have ibp := (siteIntegrationByParts X g b J 0 hg ht hJ z (fun φ => ∑ x, φ x) (fun _ => 1) (by fun_prop) (by fun_prop)
    (expBounded_sum _ fun x => expBounded_apply x) (expBounded_const 1) fun φ => ?_).2.2
  · have i4 (x : X) : Integrable (fun φ : X → ℝ => φ x * φ z ^ 3) (ferroLaw g b J 0) :=
      integrable_ferroLaw hg b J 0 (by fun_prop) (expBounded_mul (expBounded_apply x) (expBounded_pow (expBounded_apply z) 3))
    have i2 (x y : X) : Integrable (fun φ : X → ℝ => φ x * φ y) (ferroLaw g b J 0) :=
      integrable_ferroLaw hg b J 0 (by fun_prop) (expBounded_mul (expBounded_apply x) (expBounded_apply y))
    have e (φ : X → ℝ) : (∑ x, φ x) * (g.toReal * φ z ^ 3 - ∑ y, J z y * φ y - (0 : X → ℝ) z) =
        g.toReal * ∑ x, φ x * φ z ^ 3 - ∑ y, J z y * ∑ x, φ x * φ y := by
      simp only [← sum_mul, Pi.zero_apply, sub_zero, mul_sub]
      rw [mul_sum univ _ (∑ x, φ x)]
      congr 1
      · ring
      · exact sum_congr rfl fun y _ => by ring
    simp only [e] at ibp
    rw [integral_sub ((integrable_finsetSum _ fun x _ => i4 x).const_mul _)
      (integrable_finsetSum _ fun y _ => (integrable_finsetSum _ fun x _ => i2 x y).const_mul _),
      integral_const_mul, integral_finsetSum _ fun x _ => i4 x,
      integral_finsetSum _ fun y _ => (integrable_finsetSum _ fun x _ => i2 x y).const_mul _] at ibp
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul, integral_finsetSum _ fun x _ => i2 x _] at ibp
    exact ibp
  · have h := HasDerivAt.fun_sum (u := univ) fun x _ => (hasDerivAt_pi.1 (hasDerivAt_update φ z (φ z))) x
    simpa using h

end Moments

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- `1 = (λ + d_R) χ_N + g ∑_x E[φ(0)³φ(x)]` (line 1905). -/
theorem torus_identity (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (ht : g < ⊤) (hR : 0 < R) :
    1 = (lam + cutMass ε R) * ∑ x, twoPoint (torusCutLawTop N ε g lam (ENNReal.ofReal R) 0) x +
      g.toReal * ∑ x, ∫ φ, φ x * φ 0 ^ 3 ∂torusCutLawTop N ε g lam (ENNReal.ofReal R) 0 := by
  have hJ : IsFerromagnetic (torusCutInteraction N ε lam (ENNReal.ofReal R)) := ((interactionIncreases ε hε lam).2.2 N).1 _ (ENNReal.ofReal_pos.2 hR)
  have h := parts_sum hgb.1 ht (-lam) hJ.1 (0 : TorusSite N)
  change 1 = g.toReal * ∑ x, ∫ φ, φ x * φ 0 ^ 3 ∂torusCutLawTop N ε g lam (ENNReal.ofReal R) 0 -
    ∑ y, _ * ∑ x, pairMoment (torusCutLawTop N ε g lam (ENNReal.ofReal R) 0) x y at h
  have h1 (y : TorusSite N) : ∑ x, pairMoment (torusCutLawTop N ε g lam (ENNReal.ofReal R) 0) x y =
      ∑ x, twoPoint (torusCutLawTop N ε g lam (ENNReal.ofReal R) 0) x := by
    simp only [FiniteSet.torus_pairMoment_eq]
    exact (Equiv.subLeft y).sum_comp fun v => twoPoint (torusCutLawTop N ε g lam (ENNReal.ofReal R) 0) v
  obtain ⟨hA, hD⟩ := (kernelRowSums ε hε).2.2.2 N
  have h2 : ∑ y, torusCutInteraction N ε lam (ENNReal.ofReal R) 0 y = -(lam + cutMass ε R) := by
    simp only [torusCutInteraction, torusMatrix, torusCutKernelTop, ENNReal.ofReal_ne_top, ite_false, ENNReal.toReal_ofReal hR.le,
      sum_neg_distrib, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
    have e1 := (Equiv.subLeft (0 : TorusSite N)).sum_comp (torusKineticKernel N ε)
    have e2 := (Equiv.subLeft (0 : TorusSite N)).sum_comp (torusCutKernel N ε R)
    simp only [Equiv.subLeft_apply] at e1 e2
    rw [e1, e2, hA, (hD R hR).2, zero_add]
  simp only [h1, ← sum_mul, h2] at h
  linarith only [h]

/-- **The mass and the susceptibility on a torus** (e.flow.mass, line 1909, multiplied by `χ_N`). -/
theorem torus_massComparison (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (ht : g < ⊤) (hR : 0 < R) :
    let μ := torusCutLawTop N ε g lam (ENNReal.ofReal R) 0
    (lam + cutMass ε R + g.toReal * twoPoint μ 0) * ∑ x, twoPoint μ x ≤ 1 ∧
      1 ≤ (lam + cutMass ε R + 3 * g.toReal * twoPoint μ 0) * ∑ x, twoPoint μ x := by
  intro μ
  have hJ : IsFerromagnetic (torusCutInteraction N ε lam (ENNReal.ofReal R)) := ((interactionIncreases ε hε lam).2.2 N).1 _ (ENNReal.ofReal_pos.2 hR)
  have h := torus_identity (N := N) hε hgb ht hR
  have h1 : twoPoint μ 0 * ∑ x, twoPoint μ x ≤ ∑ x, ∫ φ, φ x * φ 0 ^ 3 ∂μ := by
    rw [mul_sum]
    exact sum_le_sum fun x _ => quartic_ge hgb hJ 0 x
  have h2 : ∑ x, ∫ φ, φ x * φ 0 ^ 3 ∂μ ≤ 3 * (twoPoint μ 0 * ∑ x, twoPoint μ x) := by
    rw [mul_sum, mul_sum]
    exact sum_le_sum fun x _ => quartic_le hgb hJ 0 x
  have hg : 0 ≤ g.toReal := ENNReal.toReal_nonneg
  constructor
  · linarith only [h, mul_le_mul_of_nonneg_left h1 hg]
  · linarith only [h, mul_le_mul_of_nonneg_left h2 hg]

end Phi44Eps.Proofs.Mass
