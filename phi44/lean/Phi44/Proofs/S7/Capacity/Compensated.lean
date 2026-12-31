module

public import Phi44.Proofs.S7.Capacity.Weighted
public import Phi44.Proofs.S7.Capacity.Energy
public import Phi44.Proofs.S7.Coercive.Forms
import Phi44.Proofs.S7.Capacity.Matrix
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted bounds for the compensated curvature

Paper lines 1089–1102. The compensated form is nonnegative, retains
an exponential envelope, and controls the weighted square sum
after adding the screened energy and the oscillation cost.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

private theorem capacity_env_diag {N : ℕ} [NeZero N] (r : ℝ) (w : TorusField N) (x : TorusSite N) :
    env (r / 2) w ![x, x] = ∑ z, w z * Real.exp (-r * torusDist z x) := by
  simp only [env, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  refine sum_congr rfl fun z _ => ?_
  congr 2
  ring

private theorem capacity_env_pair_nonneg {N : ℕ} [NeZero N] (r : ℝ) {w : TorusField N}
    (hw : ∀ x, 0 ≤ w x) (x y : TorusSite N) : 0 ≤ env r w ![x, y] :=
  sum_nonneg fun z _ => mul_nonneg (hw z) (Real.exp_pos _).le

private theorem capacity_env_weight_le {N : ℕ} [NeZero N] {r : ℝ} (hr : 0 ≤ r) {w : TorusField N}
    (hw : ∀ x, 0 ≤ w x) (x y : TorusSite N) :
    w x * Real.exp (-r * torusDist x y) ≤ env (r / 2) w ![x, y] := by
  simp only [env, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  refine le_trans ?_ (single_le_sum (f := fun z => w z *
    Real.exp (-(r / 2) * (torusDist z x + torusDist z y)))
    (fun z _ => mul_nonneg (hw z) (Real.exp_pos _).le) (mem_univ x))
  rw [coercive_dist_self, zero_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (hw x)
  nlinarith only [mul_nonneg hr (coercive_dist_nonneg x y)]

/-- The compensated curvature retains an envelope with half the rate of
the original curvature. -/
public theorem capacity_compensated_envelope {r : ℝ} (hr : 0 < r) :
    ∃ B > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (γ δ Λ : ℝ), 0 ≤ δ → 0 ≤ Λ →
      ∀ (w : TorusField N) (D : Matrix (TorusSite N) (TorusSite N) ℝ),
        (∀ x, 0 ≤ w x) → CurvatureBounds γ δ Λ r D w →
        ∀ x y, |(D - δ • weightedLaplacian r w) x y| ≤ (Λ + δ * B) * env (r / 2) w ![x, y] := by
  obtain ⟨K, hK, hm⟩ := capacity_exp_mass hr
  refine ⟨K + 3, by positivity, ?_⟩
  intro N _ γ δ Λ hδ hΛ w D hw hD x y
  let k (x y : TorusSite N) := (w x + w y) * Real.exp (-r * torusDist x y)
  have hk (x y : TorusSite N) : 0 ≤ k x y :=
    mul_nonneg (add_nonneg (hw _) (hw _)) (Real.exp_pos _).le
  have hkE (x y : TorusSite N) : k x y ≤ 2 * env (r / 2) w ![x, y] := by
    have h₁ := capacity_env_weight_le hr.le hw x y
    have h₂ := capacity_env_weight_le hr.le hw y x
    rw [coercive_dist_comm y x] at h₂
    have he : env (r / 2) w ![y, x] = env (r / 2) w ![x, y] := by
      simp only [env, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_comm]
    rw [he] at h₂
    unfold k
    linarith only [h₁, h₂]
  have hrow (x : TorusSite N) : ∑ z, k x z ≤ (K + 1) * env (r / 2) w ![x, x] := by
    have hwE : w x ≤ env (r / 2) w ![x, x] := by
      simpa only [coercive_dist_self, mul_zero, Real.exp_zero, mul_one] using capacity_env_weight_le hr.le hw x x
    have h' : (∑ z, Real.exp (-r * torusDist x z)) ≤ K := hm N x
    have hsym : (∑ z, w z * Real.exp (-r * torusDist x z)) = env (r / 2) w ![x, x] := by
      rw [capacity_env_diag]
      exact sum_congr rfl fun z _ => by rw [coercive_dist_comm x z]
    unfold k
    simp only [add_mul, sum_add_distrib, ← mul_sum, hsym]
    have hh := (mul_le_mul_of_nonneg_left h' (hw x)).trans (mul_le_mul_of_nonneg_right hwE hK.le)
    linarith only [hh]
  have hL : |weightedLaplacian r w x y| ≤ (K + 3) * env (r / 2) w ![x, y] := by
    change |k x y - if x = y then ∑ z, k x z else 0| ≤ _
    by_cases hxy : x = y
    · subst y
      rw [ite_eq_left rfl]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (hk x x), abs_of_nonneg (sum_nonneg fun z _ => hk x z)]
      linarith only [hkE x x, hrow x]
    · rw [ite_eq_right hxy, sub_zero, abs_of_nonneg (hk x y)]
      exact (hkE x y).trans (mul_le_mul_of_nonneg_right (by linarith only [hK])
        (capacity_env_pair_nonneg _ hw _ _))
  have hD' : |D x y| ≤ Λ * env (r / 2) w ![x, y] := (hD.2 x y).trans (by
    apply mul_le_mul_of_nonneg_left _ hΛ
    apply sum_le_sum
    intro z _
    apply mul_le_mul_of_nonneg_left _ (hw z)
    apply Real.exp_le_exp.mpr
    have hsum : 0 ≤ ∑ j : Fin 2, torusDist z (![x, y] j) :=
      sum_nonneg fun j _ => coercive_dist_nonneg z (![x, y] j)
    nlinarith only [mul_nonneg hr.le hsum])
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hδ]
  exact (add_le_add hD' (mul_le_mul_of_nonneg_left hL hδ)).trans_eq (by ring)

/-- The weighted error term in the localization is controlled by the
compensated curvature and the screened energy, with the oscillation
cost of the comparison field kept as a separate term. -/
public theorem capacity_compensated_R_cost_of (hΔ : BoundsAtEveryField.deltaw.Stmt) {r : ℝ} (hr : 0 < r) :
    ∀ γ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (N b : ℕ) [NeZero N]
      (δ Λ ϱ : ℝ) (w u f : TorusField N) (D : Matrix (TorusSite N) (TorusSite N) ℝ),
      IsWeight w → CurvatureBounds γ δ Λ ϱ D w →
      capacityR r w u ≤ C * (capacityTrialEnergy
        (-laplacian N + ((b : ℝ) ^ 2)⁻¹ • 1) (D - δ • weightedLaplacian ϱ w) f u + capacityP r w f) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hR⟩ := capacity_R_cost_of hΔ hr
  intro γ hγ
  let C := C₁ / γ + C₂ + 4
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro N b _ δ Λ ϱ w u f D hw hD
  let P := D - δ • weightedLaplacian ϱ w
  have hB := capacity_compensated_form_lower hD u
  change γ * (∑ x, w x * u x ^ 2) ≤ u ⬝ᵥ (P *ᵥ u) at hB
  have hp : 0 ≤ u ⬝ᵥ (P *ᵥ u) :=
    (mul_nonneg hγ.le (sum_nonneg fun x _ => mul_nonneg (hw x).1 (sq_nonneg _))).trans hB
  have hmass := coercive_mass_nonneg b (u - f)
  have hS := coercive_laplacian_nonneg (u - f)
  have hP : 0 ≤ capacityP r w f :=
    sum_nonneg fun x _ => sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hw x).1 (Real.exp_pos _).le) (sq_nonneg _)
  have h₁ : C₁ * (∑ x, w x * u x ^ 2) ≤ (C₁ / γ) * (u ⬝ᵥ (P *ᵥ u)) := by
    have hh := mul_le_mul_of_nonneg_left hB (div_nonneg hC₁.le hγ.le)
    rwa [← mul_assoc, div_mul_cancel₀ _ hγ.ne'] at hh
  have h₂ : C₂ * ((u - f) ⬝ᵥ (-laplacian N *ᵥ (u - f))) ≤ C₂ * coerciveEnergy b (u - f) := by
    rw [coercive_energy_eq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hmass) hC₂.le
  have he : capacityTrialEnergy (-laplacian N + ((b : ℝ) ^ 2)⁻¹ • 1) P f u =
      u ⬝ᵥ (P *ᵥ u) + coerciveEnergy b (u - f) := rfl
  change _ ≤ C * (capacityTrialEnergy _ P f u + _)
  rw [he]
  refine (hR N w u f hw).trans ?_
  have hN := coercive_energy_nonneg b (u - f)
  have hC₁' : C₁ / γ ≤ C := by dsimp only [C]; linarith only [hC₂]
  have hC₂' : C₂ ≤ C := by dsimp only [C]; linarith only [div_nonneg hC₁.le hγ.le]
  have h₄ : 4 ≤ C := by dsimp only [C]; linarith only [div_nonneg hC₁.le hγ.le, hC₂]
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_right hC₁' hp, mul_le_mul_of_nonneg_right hC₂' hN,
    mul_le_mul_of_nonneg_right h₄ hP]

end Phi44.Proofs
