module

public import Phi44.Statements.S12.Integration
public import Phi44.Defs.S1314.Corrector
import Phi44.Proofs.S1314.TwoGrad.DisjointEnergy
public import Phi44.Proofs.S1314.TwoGrad.DivergenceBound
import Phi44.Proofs.S1314.TwoGrad.BochnerBound
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# Summing the localized corrector energies

The separation of the block supports makes the squared norm
and the one-form energy additive. The divergence estimate
then gives the two terms in equation (5219).
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.TwoGrad

variable {L : ℕ} [NeZero L]

/-- The sum of fields with disjoint supports has squared norm
equal to the sum of their squared norms. -/
public theorem separated_field_sq {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]
    {μ : Measure (X → ℝ)} (u : I → (X → ℝ) → Y → ℂ)
    (hu : ∀ i y, MemLp (fun φ => u i φ y) 2 μ)
    (hs : ∀ φ y i j, i ≠ j → u i φ y = 0 ∨ u j φ y = 0) :
    (sqNormField μ (fun φ y => ∑ i, u i φ y)).toReal =
      ∑ i, (sqNormField μ (u i)).toReal := by
  have hS (y : Y) : MemLp (fun φ => ∑ i, u i φ y) 2 μ :=
    memLp_finsetSum _ fun i _ => hu i y
  have hP (φ : X → ℝ) : ∑ y, ‖∑ i, u i φ y‖ ^ 2 = ∑ i, ∑ y, ‖u i φ y‖ ^ 2 := by
    refine (Finset.sum_congr rfl fun y _ => norm_sq_sum_separated (fun i => u i φ y) (hs φ y)).trans ?_
    exact Finset.sum_comm
  rw [← integral_normsq_field hS]
  simp_rw [hP, ← integral_normsq_field (hu _)]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun y _ => OneForm.integrableNormSq (hu i y))]

/-- The divergence and change of the global corrector multiple
are controlled by the sum of the local three-scale bounds. -/
public theorem global_cut_energy_le (hOne : OneFormIdentity.Stmt) (mass g : ℝ) (hg : 0 < g)
    (hD : HasGibbsDensity (gibbsEnergy L mass g)) {I : Type*} [Fintype I]
    (S : I → Set (TorusSite L))
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ S i, x ∉ S j ∧ ∀ k : Fin 4, x + unitSite k ∉ S j)
    (u w : I → TorusField L → TorusSite L → ℂ)
    (U : I → TorusSite L → TorusField L → TorusSite L → ℂ)
    (hs : ∀ i x, x ∉ S i → ∀ φ, u i φ x = 0 ∧ w i φ x = 0)
    (hu : ∀ i, HVecDomain (torusGibbs L mass g) (u i) (U i))
    (hw : ∀ i x, MemLp (fun φ => w i φ x) 2 (torusGibbs L mass g))
    (r : ℝ) (E : I → ℝ)
    (hE : ∀ i, r ^ 2 * (hForm (torusGibbs L mass g) mass g (u i) (U i) (u i) (U i)).re +
      (sqNormField (torusGibbs L mass g) (w i - u i)).toReal ≤ E i) :
    let μ := torusGibbs L mass g
    let u' (φ : TorusField L) (x : TorusSite L) := ∑ i, u i φ x
    let w' (φ : TorusField L) (x : TorusSite L) := ∑ i, w i φ x
    let U' (x : TorusSite L) (φ : TorusField L) (y : TorusSite L) := ∑ i, U i x φ y
    HVecDomain μ u' U' ∧
      r ^ 2 * (sqNorm μ (spinDivergence mass g u' U')).toReal + (sqNormField μ (w' - u')).toReal ≤ ∑ i, E i := by
  intro μ u' w' U'
  obtain ⟨hud, hsum⟩ := separated_form_sum hOne mass g hg hD S hsep u U
    (fun i x hx φ => (hs i x hx φ).1) hu
  refine ⟨hud, ?_⟩
  have hdiv := spinDivergence_sqNorm_le hOne mass g hg u' U' hud
  have hEq : w' - u' = fun φ x => ∑ i, (w i - u i) φ x := by
    funext φ x
    exact (Finset.sum_sub_distrib (fun i => w i φ x) (fun i => u i φ x)).symm
  have hnorm := separated_field_sq (μ := μ) (fun i => w i - u i)
    (fun i x => (hw i x).sub (hu i x).1.1) (fun φ x i j hij => ?_)
  · change r ^ 2 * (sqNorm μ (spinDivergence mass g u' U')).toReal + (sqNormField μ (w' - u')).toReal ≤ _
    rw [hEq, hnorm]
    refine (add_le_add (mul_le_mul_of_nonneg_left hdiv (sq_nonneg r)) le_rfl).trans ?_
    change r ^ 2 * (hForm μ mass g u' U' u' U').re + _ ≤ _
    rw [hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hE i
  · by_cases hi : x ∈ S i
    · obtain ⟨h₁, h₂⟩ := hs j x (hsep i j hij x hi).1 φ
      right
      change w j φ x - u j φ x = 0
      rw [h₂, h₁, sub_self]
    · obtain ⟨h₁, h₂⟩ := hs i x hi φ
      left
      change w i φ x - u i φ x = 0
      rw [h₂, h₁, sub_self]

end Phi44.Proofs.TwoGrad
