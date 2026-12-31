module

public import SigmaModel.Proofs.Step.Array.Polynomial
public import SigmaModel.Proofs.Step.Array.Weights
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# Bounds for the homogeneous parts of the Newton polynomial (L1787)
-/

@[expose] public section

namespace SigmaModel.PredictionArray

open ObsTorus

/-- Weighted sum of absolute values on a finite set, as a seminorm. -/
noncomputable def finiteBudget {I : Type*} (S : Finset I) (w : I → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) : Seminorm ℝ (I → ℝ) :=
  Seminorm.of (fun u => ∑ i ∈ S, w i * |u i|)
    (fun u v => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i hi => by
        simp only [Pi.add_apply, ← mul_add]
        exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hw i hi))
    (fun a u => by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)

noncomputable def row (g : StepGrid) (P : Lattice → Lattice → ℝ)
    (o : Lattice) (ds : List (Fin 2)) (x : Lattice) : Lattice → ℝ :=
  fun z => latticeDiff ds (fun y => P y (g.index o + z)) x

private theorem scaled_bound {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) (a : ℝ) (v : E) {A C : ℝ}
    (ha : |a| ≤ A) (hv : p v ≤ C) :
    p (a • v) ≤ A * C := by
  rw [map_smul_eq_mul, Real.norm_eq_abs]
  exact mul_le_mul ha hv (apply_nonneg p _) (by linarith [abs_nonneg a])

theorem linear_bound (p : Seminorm ℝ (Lattice → ℝ))
    (g : StepGrid) (P : Lattice → Lattice → ℝ) (o r : Lattice) {D ℓ : ℝ}
    (hD : 0 ≤ D) (hℓ : 1 ≤ ℓ)
    (hrow : ∀ ds : List (Fin 2), ds.length ≤ 3 → p (row g P o ds o) ≤ D / ℓ ^ ds.length) :
    p (predLinear g P o r) ≤ 4 * D * (euclNorm r / ℓ) := by
  have hp : 0 < ℓ := by linarith
  let R := euclNorm r
  let v (μ : Fin 2) := row g P o [μ] o - (1 / 2 : ℝ) • row g P o [μ, μ] o
  have hL (μ : Fin 2) : p (v μ) ≤ 2 * D / ℓ := by
    have h1 : p (row g P o [μ] o) ≤ D / ℓ := by simpa using hrow [μ] (by simp)
    have h2 : p (row g P o [μ, μ] o) ≤ D / ℓ ^ 2 := by simpa using hrow [μ, μ] (by simp)
    have hs : D / ℓ ^ 2 ≤ D / ℓ :=
      div_le_div_of_nonneg_left hD hp (by nlinarith)
    calc
      _ ≤ p (row g P o [μ] o) + p ((1 / 2 : ℝ) • row g P o [μ, μ] o) :=
        map_sub_le_add _ _ _
      _ ≤ D / ℓ + (1 / 2) * (D / ℓ ^ 2) := by
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
        gcongr
      _ ≤ 2 * D / ℓ := by rw [mul_div_assoc]; linarith [div_nonneg hD hp.le]
  have hterm (μ : Fin 2) : p ((r μ : ℝ) • v μ) ≤ R * (2 * D / ℓ) :=
    scaled_bound p _ _ (coord_abs_le _ _) (hL μ)
  have he : predLinear g P o r =
      (r 0 : ℝ) • v 0 + (r 1 : ℝ) • v 1 := by
    funext z
    simp [predLinear, v, row, Fin.sum_univ_two, div_eq_mul_inv]
    ring
  rw [he]
  calc
    _ ≤ p ((r 0 : ℝ) • v 0) + p ((r 1 : ℝ) • v 1) := map_add_le_add _ _ _
    _ ≤ R * (2 * D / ℓ) + R * (2 * D / ℓ) := add_le_add (hterm 0) (hterm 1)
    _ = _ := by dsimp [R]; ring

theorem quadratic_bound (p : Seminorm ℝ (Lattice → ℝ))
    (g : StepGrid) (P : Lattice → Lattice → ℝ) (o r : Lattice) {D ℓ : ℝ}
    (hrow : ∀ ds : List (Fin 2), ds.length ≤ 3 → p (row g P o ds o) ≤ D / ℓ ^ ds.length) :
    p (predQuadratic g P o r) ≤ 3 * D * (euclNorm r / ℓ) ^ 2 := by
  let R := euclNorm r
  let a (μ : Fin 2) := ((r μ : ℝ) ^ 2 / 2) • row g P o [μ, μ] o
  let b := ((r 0 : ℝ) * (r 1 : ℝ)) • row g P o [0, 1] o
  have ha (μ : Fin 2) : p (a μ) ≤ R ^ 2 * (D / ℓ ^ 2) := by
    apply scaled_bound p _ _ _ (by simpa using hrow [μ, μ] (by simp))
    rw [abs_of_nonneg (by positivity)]
    have h := pow_le_pow_left₀ (abs_nonneg (r μ : ℝ)) (coord_abs_le r μ) 2
    rw [sq_abs] at h
    linarith [sq_nonneg (r μ : ℝ)]
  have hb : p b ≤ R ^ 2 * (D / ℓ ^ 2) := by
    apply scaled_bound p _ _ _ (by simpa using hrow [0, 1] (by simp))
    rw [abs_mul, pow_two]
    exact mul_le_mul (coord_abs_le r 0) (coord_abs_le r 1) (abs_nonneg _)
      (euclNorm_nonneg _)
  have he : predQuadratic g P o r = a 0 + a 1 + b := by
    funext z
    simp [predQuadratic, a, b, row, Fin.sum_univ_two]
  rw [he]
  calc
    _ ≤ p (a 0 + a 1) + p b := map_add_le_add _ _ _
    _ ≤ (p (a 0) + p (a 1)) + p b := add_le_add (map_add_le_add _ _ _) le_rfl
    _ ≤ (R ^ 2 * (D / ℓ ^ 2) + R ^ 2 * (D / ℓ ^ 2)) + R ^ 2 * (D / ℓ ^ 2) :=
      add_le_add (add_le_add (ha 0) (ha 1)) hb
    _ = _ := by dsimp [R]; ring

end SigmaModel.PredictionArray
