module

public import Phi44.Statements.Foundations.Fnd.Inequalities
public import Phi44.Defs.S7.Capacity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The minimum energy used in capacity localization

Paper lines 1054–1056. The minimum exists for every comparison field.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs

/-- Objective for the minimum of line 1054, with (Q=-Delta+b^{-2})
and (P=D-deltaDelta_w). -/
@[expose] public def capacityTrialEnergy {X : Type*} [Fintype X] (Q P : Matrix X X ℝ)
    (f u : X → ℝ) : ℝ :=
  u ⬝ᵥ (P *ᵥ u) + (u - f) ⬝ᵥ (Q *ᵥ (u - f))

/-- The infimum of the trial energy with comparison field (f). -/
@[expose] public noncomputable def capacityMinEnergy {X : Type*} [Fintype X]
    (Q P : Matrix X X ℝ) (f : X → ℝ) : ℝ :=
  ⨅ u : X → ℝ, capacityTrialEnergy Q P f u

private theorem capacity_symm_posDef_add {X : Type*} [Fintype X] [DecidableEq X]
    {Q P : Matrix X X ℝ} (hQ : Q.PosDef) (hP : P.IsSymm) (hP₀ : FormLE 0 P) :
    (Q + P).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (hQ.isHermitian.add (isHermitian_iff_isSymm.mpr hP)) fun f hf => ?_
  have hs := hP₀ f
  simp only [zero_mulVec, dotProduct_zero] at hs
  simpa only [star_trivial, add_mulVec, dotProduct_add] using
    add_pos_of_pos_of_nonneg (by simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hf) hs

/-- The comparison field need not be a block cutoff to have a minimizing
trial field. -/
public theorem capacity_minEnergy_attains_of (hSq : CompletingSquare.Stmt)
    {X : Type} [Fintype X] [DecidableEq X] (Q P : Matrix X X ℝ) (hQ : Q.PosDef)
    (hP : P.IsSymm) (hP₀ : FormLE 0 P) (f : X → ℝ) :
    ∃ u, capacityMinEnergy Q P f = capacityTrialEnergy Q P f u ∧
      ∀ v, capacityTrialEnergy Q P f u ≤ capacityTrialEnergy Q P f v := by
  have hQP : (Q + P).PosDef := capacity_symm_posDef_add hQ hP hP₀
  let g := Q *ᵥ f
  have hdet := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hg : Q⁻¹ *ᵥ g = f := by
    change Q⁻¹ *ᵥ (Q *ᵥ f) = f
    rw [mulVec_mulVec, nonsing_inv_mul Q hdet, one_mulVec]
  let u := (Q + P)⁻¹ *ᵥ g
  have hu : ∀ v, capacityTrialEnergy Q P f u ≤ capacityTrialEnergy Q P f v := by
    have h := (hSq X Q P g hQ hQP).1
    rw [hg] at h
    exact h
  refine ⟨u, ?_, hu⟩
  have hb : BddBelow (Set.range (capacityTrialEnergy Q P f)) :=
    ⟨capacityTrialEnergy Q P f u, Set.forall_mem_range.mpr hu⟩
  apply le_antisymm (ciInf_le hb u) (le_ciInf hu)

private theorem capacity_quadratic_add_le {X : Type*} [Fintype X]
    (P : Matrix X X ℝ) (hP : FormLE 0 P) (u v : X → ℝ) :
    (u + v) ⬝ᵥ (P *ᵥ (u + v)) ≤ 2 * (u ⬝ᵥ (P *ᵥ u)) + 2 * (v ⬝ᵥ (P *ᵥ v)) := by
  have h := hP (u - v)
  simp only [zero_mulVec, dotProduct_zero, mulVec_sub, sub_dotProduct, dotProduct_sub] at h
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  linarith only [h]

/-- Subadditivity up to the factor two in line 1056. -/
public theorem capacity_minEnergy_add_le_of (hSq : CompletingSquare.Stmt)
    {X : Type} [Fintype X] [DecidableEq X] (Q P : Matrix X X ℝ) (hQ : Q.PosDef)
    (hP : P.IsSymm) (hP₀ : FormLE 0 P) (f g : X → ℝ) :
    capacityMinEnergy Q P (f + g) ≤ 2 * capacityMinEnergy Q P f + 2 * capacityMinEnergy Q P g := by
  obtain ⟨u, hu, _⟩ := capacity_minEnergy_attains_of hSq Q P hQ hP hP₀ f
  obtain ⟨v, hv, _⟩ := capacity_minEnergy_attains_of hSq Q P hQ hP hP₀ g
  obtain ⟨a, ha, hmin⟩ := capacity_minEnergy_attains_of hSq Q P hQ hP hP₀ (f + g)
  rw [ha, hu, hv]
  refine (hmin (u + v)).trans ?_
  have hQ₀ : FormLE 0 Q := by
    intro w
    simpa only [zero_mulVec, dotProduct_zero, star_trivial] using
      hQ.posSemidef.dotProduct_mulVec_nonneg w
  unfold capacityTrialEnergy
  have he : u + v - (f + g) = (u - f) + (v - g) := by abel
  rw [he]
  have h₁ := capacity_quadratic_add_le P hP₀ u v
  have h₂ := capacity_quadratic_add_le Q hQ₀ (u - f) (v - g)
  linarith only [h₁, h₂]

end Phi44.Proofs
