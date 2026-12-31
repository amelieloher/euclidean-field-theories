module

public import Phi44.Defs.S7b.HelfferSjostrand
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Derivative estimates for a matrix entry of the observable
in e.transport, paper line 1547. -/

open scoped ContDiff Matrix

namespace Phi44.Proofs.SmoothCont

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

private theorem coordinate_bound (L : (Y → ℝ) →L[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, |L (Pi.single i 1)| ≤ M) :
    ‖L‖ ≤ Fintype.card Y * M := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have he : (∑ i, v i • (Pi.single i (1 : ℝ) : Y → ℝ)) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  nth_rw 1 [← he]
  simp only [map_sum, map_smul, smul_eq_mul, Real.norm_eq_abs]
  calc
    _ ≤ ∑ i, |v i * L (Pi.single i 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Y, ‖v‖ * M := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i)
        (h i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

/-- Smoothness in the coarse parameter, with an exponential envelope
uniform in that parameter. -/
public theorem observable_regular
    {J : (Y → ℝ) → (X → ℝ) → Matrix X Y ℝ} {Q : (X → ℝ) → Matrix X X ℝ}
    (hJ : ∀ x y, ContDiff ℝ ∞ (fun p : (Y → ℝ) × (X → ℝ) => J p.1 p.2 x y))
    {B C K a : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hBound : ∀ s z x y, |J s z x y| ≤ B)
    (hDeriv : ∀ s z x y i, |sitePartial i (fun t => J t z x y) s| ≤ C)
    (hQ : ∀ x x', Continuous (fun z => Q z x x'))
    (hQb : ∀ z x x', |Q z x x'| ≤ K * Real.exp (a * ‖z‖))
    (y y' : Y) :
    let F (s : Y → ℝ) (z : X → ℝ) := ((J s z)ᵀ * Q z * J s z) y y'
    ∃ (D : (Y → ℝ) → (X → ℝ) → (Y → ℝ) →L[ℝ] ℝ) (M : ℝ), 0 ≤ M ∧
      Continuous (fun p : (Y → ℝ) × (X → ℝ) => F p.1 p.2) ∧
      Continuous (fun p : (Y → ℝ) × (X → ℝ) => D p.1 p.2) ∧
      (∀ s z, HasFDerivAt (fun t => F t z) (D s z) s) ∧
      ∀ s z, ‖F s z‖ + ‖D s z‖ ≤ M * Real.exp (a * ‖z‖) := by
  dsimp only
  let L : (Y → ℝ) →L[ℝ] (Y → ℝ) × (X → ℝ) := ContinuousLinearMap.inl ℝ _ _
  let F (s : Y → ℝ) (z : X → ℝ) := ((J s z)ᵀ * Q z * J s z) y y'
  let j (x : X) (v : Y) (p : (Y → ℝ) × (X → ℝ)) := J p.1 p.2 x v
  let d (s : Y → ℝ) (z : X → ℝ) (x : X) (v : Y) :=
    (fderiv ℝ (j x v) (s, z)).comp L
  let D (s : Y → ℝ) (z : X → ℝ) :=
    ∑ k, ∑ i, ((Q z i k * J s z k y') • d s z i y +
      (J s z i y * Q z i k) • d s z k y')
  have he (s : Y → ℝ) (z : X → ℝ) :
      F s z = ∑ k, ∑ i, J s z i y * Q z i k * J s z k y' := by
    simp only [F, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  have hdiff (s : Y → ℝ) (z : X → ℝ) (x : X) (v : Y) :
      HasFDerivAt (fun t => J t z x v) (d s z x v) s := by
    have h : HasFDerivAt (fun t : Y → ℝ => (t, z)) L s := by
      simpa [L, ContinuousLinearMap.inl] using
        (hasFDerivAt_id (𝕜 := ℝ) s).prodMk (hasFDerivAt_const (𝕜 := ℝ) z s)
    exact ((hJ x v).differentiable (by simp) (s, z)).hasFDerivAt.comp s h
  have hdcont (x : X) (v : Y) :
      Continuous (fun p : (Y → ℝ) × (X → ℝ) => d p.1 p.2 x v) := by
    exact (((hJ x v).fderiv_right (m := 0) (by simp)).continuous.clm_comp_const L)
  have hdB (s : Y → ℝ) (z : X → ℝ) (x : X) (v : Y) :
      ‖d s z x v‖ ≤ Fintype.card Y * C := by
    apply coordinate_bound _ hC
    intro i
    rw [← (hdiff s z x v).fderiv]
    exact hDeriv s z x v i
  have hFdiff (s : Y → ℝ) (z : X → ℝ) : HasFDerivAt (fun t => F t z) (D s z) s := by
    simp_rw [he]
    apply HasFDerivAt.fun_sum
    intro k _
    apply HasFDerivAt.fun_sum
    intro i _
    have ht := ((hdiff s z i y).mul (hasFDerivAt_const (𝕜 := ℝ) (Q z i k) s)).mul
      (hdiff s z k y')
    convert ht using 1
    ext v
    simp only [add_apply, smul_apply,
      zero_apply, Pi.mul_apply, smul_eq_mul, mul_zero, zero_add]
    ring
  let C' : ℝ := Fintype.card Y * C
  have hC' : 0 ≤ C' := by dsimp [C']; positivity
  let A : ℝ := Fintype.card X * Fintype.card X
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨D, A * (B * K * B + (K * B * C' + B * K * C')), by positivity, ?_, ?_, hFdiff, ?_⟩
  · change Continuous (fun p : (Y → ℝ) × (X → ℝ) => F p.1 p.2)
    simp_rw [he]
    exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun i _ =>
      (((hJ i y).continuous.mul ((hQ i k).comp continuous_snd)).mul (hJ k y').continuous)
  · exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun i _ =>
      ((((hQ i k).comp continuous_snd).mul (hJ k y').continuous).smul (hdcont i y)).add
        ((((hJ i y).continuous.mul ((hQ i k).comp continuous_snd)).smul (hdcont k y')))
  · intro s z
    let R := Real.exp (a * ‖z‖)
    have hR : 0 ≤ R := Real.exp_nonneg _
    have hQR : 0 ≤ K * R := mul_nonneg hK hR
    have hF0 : ‖F s z‖ ≤ A * (B * (K * R) * B) := by
      rw [he, Real.norm_eq_abs]
      calc
        _ ≤ ∑ k, ∑ i, |J s z i y * Q z i k * J s z k y'| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _k : X, ∑ _i : X, B * (K * R) * B := Finset.sum_le_sum fun k _ =>
          Finset.sum_le_sum fun i _ => by
            rw [abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul (hBound s z i y) (hQb z i k) (abs_nonneg _) hB)
              (hBound s z k y') (abs_nonneg _) (mul_nonneg hB hQR)
        _ = _ := by simp [A]; ring
    have hD0 : ‖D s z‖ ≤ A * ((K * R) * B * C' + B * (K * R) * C') := by
      dsimp only [D]
      calc
        _ ≤ ∑ k, ∑ i, ‖(Q z i k * J s z k y') • d s z i y +
            (J s z i y * Q z i k) • d s z k y'‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_sum_le _ _)
        _ ≤ ∑ _k : X, ∑ _i : X, ((K * R) * B * C' + B * (K * R) * C') := by
          apply Finset.sum_le_sum
          intro k _
          apply Finset.sum_le_sum
          intro i _
          refine (norm_add_le _ _).trans ?_
          simp only [norm_smul, Real.norm_eq_abs, abs_mul]
          exact add_le_add
            (mul_le_mul (mul_le_mul (hQb z i k) (hBound s z k y') (abs_nonneg _) hQR)
              (hdB s z i y) (norm_nonneg _) (mul_nonneg hQR hB))
            (mul_le_mul (mul_le_mul (hBound s z i y) (hQb z i k) (abs_nonneg _) hB)
              (hdB s z k y') (norm_nonneg _) (mul_nonneg hB hQR))
        _ = _ := by simp [A]; ring
    calc
      _ ≤ _ := add_le_add hF0 hD0
      _ = A * (B * K * B + (K * B * C' + B * K * C')) * R := by ring

end Phi44.Proofs.SmoothCont
