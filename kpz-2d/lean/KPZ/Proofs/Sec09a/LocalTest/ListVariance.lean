module

public import KPZ.Defs.Sec09a.Setting
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import KPZ.Proofs.Sec09a.LocalTest.TorusPacking
import KPZ.Proofs.Sec08.Resolvent.Weight
import Mathlib.Algebra.Order.Chebyshev

/-!
# Variance of a deterministic list of tests

The second moment estimate in Step 4 of the proof of Lemma 9.10. Sum the covariance bound first
over positions with a common velocity. Cauchy–Schwarz over the remaining velocities
gives the square of the velocity count.
-/

open Filter MeasureTheory ProbabilityTheory

namespace KPZ.LocalTest

private theorem integrable_sq_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i j, Integrable (fun ω => f i ω * f j ω) P) :
    Integrable (fun ω => (∑ i ∈ S, f i ω) ^ 2) P := by
  have he (ω : Ω) : (∑ i ∈ S, f i ω) ^ 2 = ∑ i ∈ S, ∑ j ∈ S, f i ω * f j ω := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [he]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))

private theorem integral_sq_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i j, Integrable (fun ω => f i ω * f j ω) P) :
    (∫ ω, (∑ i ∈ S, f i ω) ^ 2 ∂P) = ∑ i ∈ S, ∑ j ∈ S, ∫ ω, f i ω * f j ω ∂P := by
  have he (ω : Ω) : (∑ i ∈ S, f i ω) ^ 2 = ∑ i ∈ S, ∑ j ∈ S, f i ω * f j ω := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [show (fun ω => (∑ i ∈ S, f i ω) ^ 2) = (fun ω => ∑ i ∈ S, ∑ j ∈ S, f i ω * f j ω)
    from funext he, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hf i j)

/-- If same-velocity covariances have the Gaussian distance bound, a list with
at most (n₁) positions and (n₂) velocities has second moment at most (C n₁ n₂²). -/
public theorem list_variance (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (l : ENNReal),
        ∀ (f : ((Fin 2 → ℤ) × (Fin 2 → ℤ)) → Ω → ℝ),
          (∀ i j, Integrable (fun ω => f i ω * f j ω) P) →
          (∀ i j, i.2 = j.2 → (∫ ω, f i ω * f j ω ∂P) ≤
            A * Real.exp (-c * torusNorm l (latticePoint i.1 - latticePoint j.1) ^ 2)) →
          ∀ (S : Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ))) (n₁ n₂ : ℕ),
            (S.image Prod.fst).card ≤ n₁ → (S.image Prod.snd).card ≤ n₂ →
            (∀ i ∈ S, ∀ j ∈ S, i.1 ≠ j.1 → 1 ≤ torusNorm l (latticePoint i.1 - latticePoint j.1)) →
            (∫ ω, (∑ i ∈ S, f i ω) ^ 2 ∂P) ≤ B * n₁ * (n₂ : ℝ) ^ 2 := by
  classical
  obtain ⟨C, hC, hgauss⟩ := local_torus_gaussian_sum c hc
  refine ⟨A * C, mul_pos hA hC, ?_⟩
  intro Ω _ P l f hf hdecay S n₁ n₂ h₁ h₂ hsep
  let V := S.image Prod.snd
  let T := fun u => S.filter (fun i => i.2 = u)
  let g := fun u ω => ∑ i ∈ T u, f i ω
  have hfiber (u : Fin 2 → ℤ) (i : (Fin 2 → ℤ) × (Fin 2 → ℤ)) (hi : i ∈ T u) :
      i ∈ S ∧ i.2 = u := Finset.mem_filter.mp hi
  have hcard (u : Fin 2 → ℤ) : (T u).card ≤ n₁ := by
    refine le_trans (Finset.card_le_card_of_injOn Prod.fst ?_ ?_) h₁
    · exact fun i hi => Finset.mem_image_of_mem _ (hfiber u i hi).1
    · intro i hi j hj hij
      exact Prod.ext hij ((hfiber u i hi).2.trans (hfiber u j hj).2.symm)
  have hvar (u : Fin 2 → ℤ) : (∫ ω, g u ω ^ 2 ∂P) ≤ A * C * n₁ := by
    dsimp [g]
    rw [integral_sq_sum _ _ hf]
    have hrow (i) (hi : i ∈ T u) : (∑ j ∈ T u, ∫ ω, f i ω * f j ω ∂P) ≤ A * C := by
      have hb := hgauss l (T u) (fun j => latticePoint j.1) (latticePoint i.1)
        (fun j hj k hk hjk => hsep j (hfiber u j hj).1 k (hfiber u k hk).1
          (fun he => hjk (Prod.ext he ((hfiber u j hj).2.trans (hfiber u k hk).2.symm))))
      calc
        _ ≤ ∑ j ∈ T u, A * Real.exp (-c * torusNorm l (latticePoint j.1 - latticePoint i.1) ^ 2) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have he : latticePoint j.1 - latticePoint i.1 = -(latticePoint i.1 - latticePoint j.1) := by abel
          rw [he, resolvent_torusNorm_neg]
          exact hdecay i j ((hfiber u i hi).2.trans (hfiber u j hj).2.symm)
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hb hA.le
    calc
      _ ≤ ∑ _ ∈ T u, A * C := Finset.sum_le_sum hrow
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hcard u)) (mul_nonneg hA.le hC.le)
  have hsum (ω : Ω) : (∑ i ∈ S, f i ω) = ∑ u ∈ V, g u ω :=
    (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem Prod.snd hi) _).symm
  have hpoint (ω : Ω) : (∑ i ∈ S, f i ω) ^ 2 ≤ (n₂ : ℝ) * ∑ u ∈ V, g u ω ^ 2 := by
    rw [hsum]
    refine (sq_sum_le_card_mul_sum_sq).trans ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₂) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsq (u : Fin 2 → ℤ) : Integrable (fun ω => g u ω ^ 2) P := integrable_sq_sum _ _ hf
  have hintR : Integrable (fun ω => n₂ * ∑ u ∈ V, g u ω ^ 2) P :=
    (integrable_finsetSum V (fun u _ => hsq u)).const_mul _
  have hineq := integral_mono (integrable_sq_sum S f hf) hintR hpoint
  rw [integral_const_mul, integral_finsetSum V (fun u _ => hsq u)] at hineq
  refine hineq.trans ?_
  calc
    _ ≤ (n₂ : ℝ) * ∑ _ ∈ V, A * C * n₁ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hvar u) (by positivity)
    _ ≤ (n₂ : ℝ) * ((n₂ : ℝ) * (A * C * n₁)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₂) (by positivity)) (by positivity)
    _ = _ := by ring

end KPZ.LocalTest
