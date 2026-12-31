module

public import SigmaModel.Proofs.Spin.Source.GaussianPolynomial
public import SigmaModel.Proofs.Spin.Source.TailIntegration

/-!
# Global Gaussian polynomial moments for the exceptional event
L3472 and L3487. Polynomial growth estimates in the supremum norm
cost at most a dimension factor in the Gaussian coordinate moment.
This factor is admissible in the errors of every inverse power.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory

/-- A positive power of the supremum norm is dominated by the sum of the
same powers of the coordinates. -/
theorem pi_norm_pow_le_sum {I : Type*} [Fintype I] (z : I → ℝ) (m : ℕ)
    (hm : 0 < m) : ‖z‖ ^ m ≤ ∑ i, |z i| ^ m := by
  classical
  rcases isEmpty_or_nonempty I with hI | hI
  · let _ := hI
    have hz : z = 0 := Subsingleton.elim _ _
    simp [hz, hm.ne']
  · let _ := hI
    let A := Finset.univ.image fun i : I => ‖z i‖
    have hA : A.Nonempty := Finset.univ_nonempty.image _
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem A hA)
    have hnorm : ‖z‖ ≤ ‖z i‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
      rw [hi]
      exact Finset.le_max' A _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    refine (pow_le_pow_left₀ (norm_nonneg _) hnorm _).trans ?_
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun j => |z j| ^ m)
      (fun _ _ => by positivity) (Finset.mem_univ i)

/-- A dimension-explicit bound on the Gaussian supremum moment. -/
theorem gaussian_sup_moment (m : ℕ) (hm : 0 < m) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ) (u : I → ℝ)
        (_hP : P.PosSemidef) (_hdiag : ∀ i, P i i ≤ K)
        (M : ℝ) (_hM : 1 ≤ M) (_hmean : ∀ i, |u i| ≤ M),
        Integrable (fun z => ‖z‖ ^ m) (gaussianCoords u P) ∧
        (∫ z, ‖z‖ ^ m ∂gaussianCoords u P) ≤ C * (Fintype.card I : ℝ) * M ^ m := by
  obtain ⟨C, hC, H⟩ := gaussian_weighted_coordinate_moment m K hK
  refine ⟨C, hC, ?_⟩
  intro I _ _ P u hP hdiag M hM hmean
  let μ := gaussianCoords u P
  have hi (i : I) : Integrable (fun z => |z i| ^ m) μ ∧
      (∫ z, |z i| ^ m ∂μ) ≤ C * M ^ m := by
    simpa only [div_one, mul_one] using H P u hP hdiag (fun _ => 1)
      (fun _ => le_rfl) M hM (fun i => by simpa using hmean i) i
  have hs := integrable_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) => (hi i).1
  have hI : Integrable (fun z => ‖z‖ ^ m) μ :=
    hs.mono' (by fun_prop) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact pi_norm_pow_le_sum z m hm)
  refine ⟨hI, ?_⟩
  calc
    _ ≤ ∫ z, ∑ i, |z i| ^ m ∂μ := integral_mono hI hs (fun z => pi_norm_pow_le_sum z m hm)
    _ = ∑ i, ∫ z, |z i| ^ m ∂μ := integral_finsetSum _ fun i _ => (hi i).1
    _ ≤ ∑ _i : I, C * M ^ m := Finset.sum_le_sum fun i _ => (hi i).2
    _ = _ := by simp; ring

/-- An arbitrary globally polynomially bounded nonnegative function has
a dimension-explicit second moment, suitable for the small-event estimate. -/
theorem gaussian_growth_second_moment (m : ℕ) (hm : 0 < m) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ) (u : I → ℝ)
        (_hP : P.PosSemidef) (_hdiag : ∀ i, P i i ≤ K)
        (M B : ℝ) (_hM : 1 ≤ M) (_hB : 0 ≤ B) (_hmean : ∀ i, |u i| ≤ M)
        (f : (I → ℝ) → ℝ) (_hf : AEStronglyMeasurable f (gaussianCoords u P))
        (_hfn : ∀ z, 0 ≤ f z) (_hfg : ∀ z, f z ≤ B * (1 + ‖z‖) ^ m),
        MemLp f 2 (gaussianCoords u P) ∧
        (∫ z, f z ^ 2 ∂gaussianCoords u P) ≤
          C * B ^ 2 * (1 + (Fintype.card I : ℝ)) * M ^ (2 * m) := by
  have hm' : 0 < 2 * m := by omega
  obtain ⟨C, hC, H⟩ := gaussian_sup_moment (2 * m) hm' K hK
  refine ⟨2 ^ (2 * m) * (2 + C), by positivity, ?_⟩
  intro I _ _ P u hP hdiag M B hM hB hmean f hf hfn hfg
  let μ := gaussianCoords u P
  have hI := H P u hP hdiag M hM hmean
  have hg (z : I → ℝ) : f z ^ 2 ≤
      (2 ^ (2 * m) * B ^ 2) * (1 + ‖z‖ ^ (2 * m)) := by
    have hfg' := pow_le_pow_left₀ (hfn z) (hfg z) 2
    rw [mul_pow, ← pow_mul, mul_comm m] at hfg'
    refine hfg'.trans ?_
    by_cases hz : ‖z‖ ≤ 1
    · have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖z‖)
        (by linarith : 1 + ‖z‖ ≤ 2) (2 * m)
      calc
        _ ≤ B ^ 2 * 2 ^ (2 * m) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ ≤ _ := by
          rw [mul_comm (B ^ 2)]
          exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    · have hz' := le_of_not_ge hz
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖z‖)
        (by linarith : 1 + ‖z‖ ≤ 2 * ‖z‖) (2 * m)
      rw [mul_pow] at h
      calc
        _ ≤ B ^ 2 * (2 ^ (2 * m) * ‖z‖ ^ (2 * m)) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ = (2 ^ (2 * m) * B ^ 2) * ‖z‖ ^ (2 * m) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
          (by positivity)
  have hdom : Integrable (fun z => (2 ^ (2 * m) * B ^ 2) *
      (1 + ‖z‖ ^ (2 * m))) μ :=
    ((integrable_const _).add hI.1).const_mul _
  have hf2 : Integrable (fun z => f z ^ 2) μ :=
    hdom.mono' (hf.pow _) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hg z)
  refine ⟨(memLp_two_iff_integrable_sq hf).mpr hf2, ?_⟩
  calc
    _ ≤ ∫ z, (2 ^ (2 * m) * B ^ 2) * (1 + ‖z‖ ^ (2 * m)) ∂μ :=
      integral_mono hf2 hdom hg
    _ = (2 ^ (2 * m) * B ^ 2) * (1 + ∫ z, ‖z‖ ^ (2 * m) ∂μ) := by
      rw [integral_const_mul, integral_add (integrable_const _) hI.1, integral_const]
      simp [μ]
    _ ≤ (2 ^ (2 * m) * B ^ 2) * (1 + C * (Fintype.card I : ℝ) * M ^ (2 * m)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hI.2) (by positivity)
    _ ≤ _ := by
      rw [show 2 ^ (2 * m) * (2 + C) * B ^ 2 * (1 + (Fintype.card I : ℝ)) *
          M ^ (2 * m) = (2 ^ (2 * m) * B ^ 2) *
            ((2 + C) * (1 + (Fintype.card I : ℝ)) * M ^ (2 * m)) by ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hp := one_le_pow₀ hM (n := 2 * m)
      have hc : 0 ≤ (Fintype.card I : ℝ) := by positivity
      have hcoef : 1 + C * (Fintype.card I : ℝ) ≤ (2 + C) * (1 + (Fintype.card I : ℝ)) := by
        nlinarith only [hC, hc]
      calc
        _ ≤ 1 * M ^ (2 * m) + (C * (Fintype.card I : ℝ)) * M ^ (2 * m) :=
          add_le_add (by simpa only [one_mul] using hp) le_rfl
        _ = (1 + C * (Fintype.card I : ℝ)) * M ^ (2 * m) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)

end SigmaModel.SpinSource


