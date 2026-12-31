module

public import SigmaModel.Statements.Drift.Finite

/-! # Absolute sums of folded coefficients for DriftPartitionCoeffBounds, L2467–L2470 -/

public section

open Finset

namespace SigmaModel.DriftFinite

private theorem abs_sum_bounds {R : Type*} (a : R → ℝ) (C : ℝ)
    (h : ∀ S : Finset R, ∑ r ∈ S, |a r| ≤ C) :
    Summable (fun r => |a r|) ∧ (∑' r, |a r|) ≤ C := by
  have hs := summable_of_sum_le (fun r => abs_nonneg (a r)) h
  exact ⟨hs, hs.tsum_le_of_sum_le h⟩

theorem fold_norm_bound {R I : Type*} [Fintype I] {a : R → ℝ} {C : ℝ}
    (h : ∀ S : Finset R, ∑ r ∈ S, |a r| ≤ C) (f : R → I) :
    ∑ i, |∑' r : {r // f r = i}, a r| ≤ C := by
  classical
  obtain ⟨hs, hb⟩ := abs_sum_bounds a C h
  calc
    _ ≤ ∑ i, ∑' r : {r // f r = i}, |a r| :=
      sum_le_sum fun i _ => by
        simp only [← Real.norm_eq_abs] at hs ⊢
        exact norm_tsum_le_tsum_norm (hs.subtype fun r => f r = i)
    _ = ∑' r, |a r| :=
      (tsum_fintype (fun i => ∑' r : {r // f r = i}, |a r|)).symm.trans
        (hs.hasSum.tsum_fiberwise f).tsum_eq
    _ ≤ C := hb

private theorem form_absolute_sums {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (S : Finset Lattice) : ∑ x ∈ S, |κ x| ≤ F.upper := by
  refine (sum_le_sum fun x _ => ?_).trans (hκ.decay S)
  exact le_mul_of_one_le_left (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg F.rate_pos.le (Real.sqrt_nonneg _)))

private theorem polyWeight_ge_one {σ : ℝ} (hσ : 0 < σ) (r : Site 0 0) :
    1 ≤ polyWeight σ r := by
  unfold polyWeight
  have h := Real.sqrt_nonneg (sqNorm r)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
    (Real.one_le_exp (mul_nonneg hσ.le h))

theorem unweighted_poly_sums {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ}
    (ha : CoefBound a σ K) (p : ℕ × ℕ) (hp : p ∈ polyOrders)
    (S : Finset (Fin p.2 → Site 0 0 × Site 0 0)) : ∑ r ∈ S, |a p.1 p.2 r| ≤ K := by
  obtain ⟨hσ, hb⟩ := ha p hp
  refine (sum_le_sum fun r _ => ?_).trans (hb S)
  refine le_mul_of_one_le_right (abs_nonneg _) ?_
  have h₁ : 1 ≤ ∏ i, polyWeight (σ p.1 p.2) (r i).1 * polyWeight (σ p.1 p.2) (r i).2 :=
    one_le_prod₀ fun i _ => one_le_mul_of_one_le_of_one_le
      (polyWeight_ge_one hσ _) (polyWeight_ge_one hσ _)
  refine h₁.trans (le_add_of_nonneg_right ?_)
  split_ifs <;> positivity

theorem folded_kinetic_row_norm {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    {X : Type} [Fintype X] [AddCommGroup X] (T : Periods X) (x : X) :
    ∑ y, |foldKernel T.lift T.proj (convKer κ) x y| ≤ F.upper := by
  classical
  change ∑ y, |∑' z : {z : Lattice // T.proj z = y}, κ (z - T.lift x)| ≤ F.upper
  refine fold_norm_bound (a := fun z => κ (z - T.lift x)) (fun S => ?_) T.proj
  let E : Lattice ≃ Lattice := Equiv.subRight (T.lift x)
  have h := form_absolute_sums hκ (S.image E)
  rwa [Finset.sum_image (fun a _ b _ hab => E.injective hab)] at h

theorem absolute_affine_sum_bound {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ}
    (ha : CoefBound a σ K) (p : ℕ × ℕ) (hp : p ∈ polyOrders) (h : p.2 = 1) :
    Summable (fun r => |a p.1 p.2 r * ∑ i, dispInner (r i).1 (r i).2|) ∧
      |∑' r, a p.1 p.2 r * ∑ i, dispInner (r i).1 (r i).2| ≤ K := by
  obtain ⟨hσ, hb⟩ := ha p hp
  have hw : 1 ≤ polyWeight (σ p.1 p.2) (1, 0) ^ 2 := one_le_pow₀ (polyWeight_ge_one hσ _)
  have habs (S : Finset (Fin p.2 → Site 0 0 × Site 0 0)) :
      ∑ r ∈ S, |a p.1 p.2 r * ∑ i, dispInner (r i).1 (r i).2| ≤ K := by
    refine (sum_le_sum fun r _ => ?_).trans (hb S)
    rw [abs_mul, ite_eq_left h]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc
      _ ≤ ∑ i, |dispInner (r i).1 (r i).2| := abs_sum_le_sum_abs ..
      _ ≤ _ * polyWeight (σ p.1 p.2) (1, 0) ^ 2 :=
        le_mul_of_one_le_right (sum_nonneg fun _ _ => abs_nonneg _) hw
      _ ≤ _ := by
        have h₀ (r : Site 0 0) : 0 ≤ polyWeight (σ p.1 p.2) r := by
          unfold polyWeight
          positivity
        have hprod : 0 ≤ ∏ i, polyWeight (σ p.1 p.2) (r i).1 *
            polyWeight (σ p.1 p.2) (r i).2 :=
          prod_nonneg fun i _ => mul_nonneg (h₀ _) (h₀ _)
        exact le_add_of_nonneg_left hprod
  obtain ⟨hs, hb'⟩ := abs_sum_bounds _ K habs
  refine ⟨hs, ?_⟩
  simp only [← Real.norm_eq_abs] at hs hb' ⊢
  exact (norm_tsum_le_tsum_norm hs).trans hb'

end SigmaModel.DriftFinite