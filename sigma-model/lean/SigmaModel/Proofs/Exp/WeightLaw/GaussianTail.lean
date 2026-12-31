module

public import SigmaModel.Proofs.Exp.TransferBound.MovingDom
public import SigmaModel.Proofs.Exp.TransferBound.BaseMeasure

/-! # Uniform Gaussian tails at the common reference coordinates (L7085–L7092).
The proof of the scalar bound is adapted from the same repository,
`SigmaModel/Proofs/Exp/TransferBound/MovingDom.lean`, where it is private. -/

public section

namespace SigmaModel.WeightLaw

open GaussianCoordinates Matrix Bg DensityTransferBound
open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [DecidableEq ι] in
private theorem ambient_norm_sq_le (v : ι → Amb n) :
    ‖v‖ ^ 2 ≤ ∑ i : AmbientIndex ι n, flatten v i ^ 2 := by
  have hS : 0 ≤ ∑ p : AmbientIndex ι n, flatten v p ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnorm' : ‖v‖ ≤ Real.sqrt (∑ p : AmbientIndex ι n, flatten v p ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hS, Fintype.sum_prod_type, EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun j => ∑ k : Fin n, flatten v (j,k) ^ 2)
      (fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm' 2).trans_eq (Real.sq_sqrt hS)

private theorem tail_scalar (d g x y L B q log quad s : ℝ)
    (hd : 0 ≤ d) (_hg : 0 ≤ g) (hx : 0 ≤ x) (_hy : 0 ≤ y) (_hL : 0 ≤ L)
    (ht : x ≤ y + L) (hsum : g ^ 2 * y ^ 2 ≤ s) (hquad : d * s ≤ quad)
    (hl : |log| ≤ B) (hq : |q| ≤ L) :
    -(1 / 2 : ℝ) * (log + quad) + q ≤
      B / 2 + L + (d * g ^ 2 / 2) * L ^ 2 - (d * g ^ 2 / 4) * x ^ 2 := by
  have hs : x ^ 2 ≤ 2 * (y ^ 2 + L ^ 2) := by
    have hh := pow_le_pow_left₀ hx ht 2
    nlinarith [sq_nonneg (y - L)]
  have he : d * g ^ 2 / 4 * x ^ 2 ≤ quad / 2 + (d * g ^ 2 / 2) * L ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ d * g ^ 2 / 4 by positivity),
      mul_le_mul_of_nonneg_left hsum hd, hquad]
  linarith only [neg_abs_le log, hl, le_abs_self q, hq, he]

/-- Uniform Gaussian upper bound for a log density at a bounded displacement. -/
theorem full_log_tail (G : Matrix (AmbientIndex ι n) (AmbientIndex ι n) ℝ)
    (hG : G.PosDef) (v b : ι → Amb n) (g : ℝ) (hg : 0 < g) (A B L q : ℝ)
    (hA : 1 ≤ A) (hL : 0 ≤ L) (hEntry : ∀ i j, |G i j| ≤ A)
    (hb : ‖b‖ ≤ L) (hlog : |Real.log G.det| ≤ B) (hq : |q| ≤ L) :
    let w := flatten (g⁻¹ • (v + b))
    let d := A * (1 + Fintype.card (AmbientIndex ι n) : ℝ)
    (- (1 / 2 : ℝ)) * (Real.log G.det + w ⬝ᵥ (G⁻¹ *ᵥ w)) + q ≤
      B / 2 + L + (d⁻¹ * g⁻¹ ^ 2 / 2) * L ^ 2 - (d⁻¹ * g⁻¹ ^ 2 / 4) * ‖v‖ ^ 2 := by
  intro w d
  have hd : 0 < d := by dsimp [d]; positivity
  have hquad := inverse_quadratic_lower G hG A (zero_lt_one.trans_le hA) hEntry w
  have hsum := ambient_norm_sq_le (g⁻¹ • (v + b))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hg.le), mul_pow] at hsum
  have ht : ‖v‖ ≤ ‖v + b‖ + L := by
    calc
      _ = ‖v + b - b‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := (norm_sub_le (v + b) b).trans (add_le_add le_rfl hb)
  exact tail_scalar d⁻¹ g⁻¹ ‖v‖ ‖v+b‖ L B q (Real.log G.det)
    (w ⬝ᵥ (G⁻¹ *ᵥ w)) (∑ i, w i ^ 2) (inv_nonneg.mpr hd.le)
    (inv_nonneg.mpr hg.le) (norm_nonneg _) (norm_nonneg _) hL ht hsum hquad hlog hq

/-- The common reference rotation is the identity, so the standardized Gaussian
displacement differs from the reference coordinate only by the bounded mean. -/
theorem moving_log_tail_reference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ι → Sph n) (S : Finset ι) (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (m : E → ι → Amb n) (C : Matrix ι ι ℝ) (x : E) (v : ι → Amb n)
    (g g₀ g₁ A B M Q : ℝ) (hg₀ : 0 < g₀) (hg0 : g₀ ≤ g) (hg1 : g ≤ g₁)
    (hA : 1 ≤ A) (hM : 0 ≤ M)
    (hP : (extendedCov T (R x) C).PosDef)
    (hR₀ : ∀ i, R x i = LinearIsometryEquiv.refl ℝ (Amb n)) (hv : v ∈ transportDomain T S)
    (hEntry : ∀ i j, |extendedCov T (R x) C i j| ≤ A)
    (hval : ‖m x‖ ≤ M) (hlog : |Real.log (extendedCov T (R x) C).det| ≤ B)
    (hq : |chartLogWeight T S R v x| ≤ Q) :
    let D := (A*(1+Fintype.card (AmbientIndex ι n) : ℝ))⁻¹
    movingExponent T S (R x) (m x) g C v + chartLogWeight T S R v x ≤
      B/2+max M Q+(D*g₀⁻¹^2/2)*(max M Q)^2 -(D*g₁⁻¹^2/4)*‖v‖^2 := by
  intro D
  have hg := hg₀.trans_le hg0
  have htransport : transportField T S (R x) v = v := by
    rw [show R x = fun _ => LinearIsometryEquiv.refl ℝ (Amb n) from funext hR₀]
    exact transportField_refl T S v hv
  have hmean : frameMean (R x) (m x) = m x := by
    funext i
    unfold frameMean
    rw [hR₀]
    rfl
  have hbnd := full_log_tail (extendedCov T (R x) C) hP v (-m x) g hg A B (max M Q)
    (chartLogWeight T S R v x) hA (hM.trans (le_max_left _ _)) hEntry
    (by rw [norm_neg]; exact hval.trans (le_max_left _ _)) hlog (hq.trans (le_max_right _ _))
  have hEq : movingExponent T S (R x) (m x) g C v =
      -(1/2:ℝ)*(Real.log (extendedCov T (R x) C).det +
        flatten (g⁻¹ • (v + -m x)) ⬝ᵥ
        ((extendedCov T (R x) C)⁻¹ *ᵥ flatten (g⁻¹ • (v + -m x)))) := by
    unfold movingExponent
    rw [htransport,hmean]
    simp only [sub_eq_add_neg]
    rfl
  rw [hEq]
  refine hbnd.trans ?_
  have hlow : g₁⁻¹ ≤ g⁻¹ := inv_anti₀ hg hg1
  have hupp : g⁻¹ ≤ g₀⁻¹ := inv_anti₀ hg₀ hg0
  have hs₁ := pow_le_pow_left₀ (inv_nonneg.mpr (hg.trans_le hg1).le) hlow 2
  have hs₂ := pow_le_pow_left₀ (inv_nonneg.mpr hg.le) hupp 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  change B/2+max M Q+(D*g⁻¹^2/2)*(max M Q)^2 -
    (D*g⁻¹^2/4)*‖v‖^2 ≤ _
  have hpos : (D*g⁻¹^2/2)*(max M Q)^2 ≤ (D*g₀⁻¹^2/2)*(max M Q)^2 := by gcongr
  have hneg : (D*g₁⁻¹^2/4)*‖v‖^2 ≤ (D*g⁻¹^2/4)*‖v‖^2 := by gcongr
  exact sub_le_sub (add_le_add_right hpos _) hneg

end SigmaModel.WeightLaw

