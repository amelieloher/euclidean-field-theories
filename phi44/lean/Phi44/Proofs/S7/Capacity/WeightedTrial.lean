module

public import Phi44.Proofs.S7.Capacity.AssemblyForms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing a weighted column with a trial field

Paper lines 1167–1179. Test the equation for the difference between
the column and the trial with the square of the multiplier.
Coercivity and the two bilinear estimates control its energy.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

/-- Bilinear form with reciprocal exponential multipliers in the two slots. -/
@[expose] public noncomputable def capacityConjugated {X : Type*} [Fintype X] (ψ : X → ℝ)
    (M : Matrix X X ℝ) (u v : X → ℝ) : ℝ :=
  (fun x => Real.exp (ψ x) * u x) ⬝ᵥ (M *ᵥ fun x => Real.exp (-ψ x) * v x)

private theorem capacity_qform_add_bound {X : Type*} [Fintype X] (P : Matrix X X ℝ)
    (hP : FormLE 0 P) (u v : X → ℝ) :
    (u + v) ⬝ᵥ (P *ᵥ (u + v)) ≤ 2 * (u ⬝ᵥ (P *ᵥ u)) + 2 * (v ⬝ᵥ (P *ᵥ v)) := by
  have hh := hP (u - v)
  simp only [zero_mulVec, dotProduct_zero, mulVec_sub, sub_dotProduct, dotProduct_sub] at hh
  simp only [mulVec_add, add_dotProduct, dotProduct_add]
  linarith only [hh]

private theorem capacity_R_add_bound {N : ℕ} [NeZero N] (r : ℝ) (w u v : TorusField N)
    (hw : ∀ x, 0 ≤ w x) :
    capacityR r w (u + v) ≤ 2 * capacityR r w u + 2 * capacityR r w v := by
  simp only [capacityR, Pi.add_apply, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have h := mul_le_mul_of_nonneg_left (show (u y + v y) ^ 2 ≤ 2 * u y ^ 2 + 2 * v y ^ 2 by
    nlinarith only [sq_nonneg (u y - v y)]) (mul_nonneg (hw x) (Real.exp_pos (-r * torusDist x y)).le)
  linarith only [h]

private theorem capacity_scalar_energy_bound {c K E T : ℝ} (hc : 0 < c) (_hK : 0 ≤ K)
    (hE : 0 ≤ E) (hT : 0 ≤ T) (h : c * E ≤ K * Real.sqrt E * Real.sqrt T) :
    E ≤ (K / c) ^ 2 * T := by
  by_cases h₀ : E = 0
  · rw [h₀]
    positivity
  have hpos : 0 < Real.sqrt E := Real.sqrt_pos.mpr (lt_of_le_of_ne hE (Ne.symm h₀))
  have hs : Real.sqrt E ≤ (K / c) * Real.sqrt T := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀' hc).mpr
    apply le_of_mul_le_mul_right _ hpos
    rw [mul_assoc, ← pow_two, Real.sq_sqrt hE]
    linarith only [h, show K * Real.sqrt T * Real.sqrt E = K * Real.sqrt E * Real.sqrt T by ring]
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  rwa [Real.sq_sqrt hE, mul_pow, Real.sq_sqrt hT] at hsq

/-- The exponentially weighted energy of a column is controlled by
the exponentially weighted energy of any assembled trial. -/
public theorem capacity_weighted_trial {c B R₀ : ℝ} (hc : 0 < c) (hB : 0 < B) (hR₀ : 0 < R₀) :
    ∃ C > (0 : ℝ), ∀ (N b : ℕ) [NeZero N] (r : ℝ)
      (Θ D P : Matrix (TorusSite N) (TorusSite N) ℝ) (w ψ f v u : TorusField N),
      (∀ x, 0 ≤ w x) → FormLE 0 P →
      (Θ + D) *ᵥ v = Θ *ᵥ f →
      (∀ z, c * coerciveEnergy b z + (1 / 2) * (z ⬝ᵥ (P *ᵥ z)) ≤ capacityConjugated ψ (Θ + D) z z) →
      (∀ z z', |capacityConjugated ψ Θ z z'| ≤
        B * (Real.sqrt (coerciveEnergy b z) * Real.sqrt (coerciveEnergy b z'))) →
      (∀ z z', |capacityConjugated ψ D z z'| ≤
        Real.sqrt (z ⬝ᵥ (P *ᵥ z)) * Real.sqrt (z' ⬝ᵥ (P *ᵥ z')) +
        B * (Real.sqrt (capacityR r w z) * Real.sqrt (capacityR r w z'))) →
      (∀ z, capacityR r w z ≤ R₀ * (coerciveEnergy b z + (z ⬝ᵥ (P *ᵥ z)))) →
      let ρ (z : TorusField N) := fun x => Real.exp (ψ x) * z x
      (ρ v ⬝ᵥ (P *ᵥ ρ v)) + coerciveEnergy b (ρ (v - f)) + capacityR r w (ρ v) ≤
        C * ((ρ u ⬝ᵥ (P *ᵥ ρ u)) + coerciveEnergy b (ρ (u - f)) + capacityR r w (ρ u)) := by
  let c₀ := min c (1 / 2)
  let K := B + 1 + B * Real.sqrt R₀
  let M := (K / c₀) ^ 2
  let C := 2 * (1 + R₀) * M + 2
  have hc₀ : 0 < c₀ := lt_min hc (by norm_num)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨C, by dsimp [C, M]; positivity, ?_⟩
  intro N b _ r Θ D P w ψ f v u hw hP hEq hCo hΘ hD hR ρ
  let z := ρ (v - u)
  let t := ρ u
  let g := ρ (u - f)
  let E := coerciveEnergy b z + z ⬝ᵥ (P *ᵥ z)
  let T := t ⬝ᵥ (P *ᵥ t) + coerciveEnergy b g + capacityR r w t
  have pq (z : TorusField N) : 0 ≤ z ⬝ᵥ (P *ᵥ z) := by
    simpa only [zero_mulVec, dotProduct_zero] using hP z
  have rn (z : TorusField N) : 0 ≤ capacityR r w z :=
    sum_nonneg fun x _ => sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hw x) (Real.exp_pos _).le) (sq_nonneg _)
  have hE : 0 ≤ E := add_nonneg (coercive_energy_nonneg _ _) (pq _)
  have hT : 0 ≤ T := add_nonneg (add_nonneg (pq _) (coercive_energy_nonneg _ _)) (rn _)
  have hInv (a : TorusField N) : (fun x => Real.exp (-ψ x) * ρ a x) = a := by
    funext x
    change Real.exp (-ψ x) * (Real.exp (ψ x) * a x) = a x
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have htest :
      capacityConjugated ψ (Θ + D) z z =
        -capacityConjugated ψ D z t - capacityConjugated ψ Θ z g := by
    have hKern : (Θ + D) *ᵥ (v - u) = -(D *ᵥ u) - Θ *ᵥ (u - f) := by
      simp only [mulVec_sub, add_mulVec, hEq]
      abel
    simp only [capacityConjugated, z, t, g, hInv, hKern, dotProduct_sub, dotProduct_neg]
  have hcE : c₀ * E ≤ capacityConjugated ψ (Θ + D) z z := by
    refine le_trans ?_ (hCo z)
    dsimp only [E]
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (coercive_energy_nonneg _ _))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (pq _))
  have hΘ' : |capacityConjugated ψ Θ z g| ≤ B * (Real.sqrt E * Real.sqrt T) := by
    refine (hΘ z g).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
    exact mul_le_mul (Real.sqrt_le_sqrt (le_add_of_nonneg_right (pq z)))
      (Real.sqrt_le_sqrt ((le_add_of_nonneg_left (pq t)).trans (le_add_of_nonneg_right (rn t))))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hP' : Real.sqrt (z ⬝ᵥ (P *ᵥ z)) * Real.sqrt (t ⬝ᵥ (P *ᵥ t)) ≤
      Real.sqrt E * Real.sqrt T :=
    mul_le_mul (Real.sqrt_le_sqrt (le_add_of_nonneg_left (coercive_energy_nonneg _ _)))
      (Real.sqrt_le_sqrt ((le_add_of_nonneg_right (coercive_energy_nonneg b g)).trans (le_add_of_nonneg_right (rn t))))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hR' : Real.sqrt (capacityR r w z) * Real.sqrt (capacityR r w t) ≤
      Real.sqrt R₀ * Real.sqrt E * Real.sqrt T := by
    have h₁ := Real.sqrt_le_sqrt (hR z)
    rw [Real.sqrt_mul hR₀.le] at h₁
    exact mul_le_mul h₁ (Real.sqrt_le_sqrt (le_add_of_nonneg_left
      (add_nonneg (pq t) (coercive_energy_nonneg _ _)))) (Real.sqrt_nonneg _) (by positivity)
  have hcE' : c₀ * E ≤ K * Real.sqrt E * Real.sqrt T := by
    rw [htest] at hcE
    have hD' := (hD z t).trans (add_le_add hP' (mul_le_mul_of_nonneg_left hR' hB.le))
    dsimp only [K]
    linarith only [hcE, hD', hΘ', neg_le_abs (capacityConjugated ψ Θ z g),
      neg_le_abs (capacityConjugated ψ D z t)]
  have hET : E ≤ M * T := capacity_scalar_energy_bound hc₀ hK hE hT hcE'
  have hzv : ρ v = z + t := by
    funext x
    change _ = Real.exp (ψ x) * (v x - u x) + Real.exp (ψ x) * u x
    ring
  have hzf : ρ (v - f) = z + g := by
    funext x
    change Real.exp (ψ x) * (v x - f x) =
      Real.exp (ψ x) * (v x - u x) + Real.exp (ψ x) * (u x - f x)
    ring
  have hQ : FormLE (0 : Matrix (TorusSite N) (TorusSite N) ℝ)
      (-laplacian N + ((b : ℝ) ^ 2)⁻¹ • 1) := by
    intro x
    simpa only [zero_mulVec, dotProduct_zero, coerciveEnergy, coerciveQ] using coercive_energy_nonneg b x
  have hscreen : coerciveEnergy b (z + g) ≤ 2 * coerciveEnergy b z + 2 * coerciveEnergy b g :=
    capacity_qform_add_bound _ hQ z g
  rw [hzv, hzf]
  have hp := capacity_qform_add_bound P hP z t
  have hr' := capacity_R_add_bound r w z t hw
  change _ ≤ C * T
  have hcombined : _ ≤ 2 * (1 + R₀) * E + 2 * T :=
    (add_le_add (add_le_add hp hscreen) hr').trans (by
      have hh := hR z
      change capacityR r w z ≤ R₀ * E at hh
      dsimp only [T, E] at *
      linarith only [hh])
  refine hcombined.trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left hET (by positivity)) le_rfl).trans_eq (by dsimp only [C]; ring)

end Phi44.Proofs
