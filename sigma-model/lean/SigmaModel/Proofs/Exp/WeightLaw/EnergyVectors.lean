module

public import SigmaModel.Proofs.Exp.WeightLaw.EnergyBounds

/-! # Uniform vector bounds for finite regional energy contractions (L7080–L7092). -/

public section

namespace SigmaModel.WeightLaw

variable {I J Q H : Type} [Fintype I] [Fintype J] [Fintype Q] [Fintype H] {n : ℕ}

omit [Fintype Q] [Fintype H] in
/-- The regional energy vectors have bounds depending on the entry budgets and
cardinalities of the finite matrices. -/
theorem energy_vectors_bound (B : ℝ) (hB : 1 ≤ B) :
    ∃ A : ℝ, 1 ≤ A ∧ B ≤ A ∧ ∀ (D : EnergyData I J Q H n),
      √D.c₀ ≤ B → 0 ≤ D.u' →
      (∀ e f, ‖D.root e f‖ ≤ B) →
      (∀ e f, ‖D.root' e f‖ ≤ B) →
      (∀ r s, ‖D.isoM r s‖ ≤ B) →
      (∀ h s, ‖D.isoN h s‖ ≤ B) →
      (∀ e, ‖D.grad e‖ ≤ 2) →
      (∀ f, ‖D.grad' f‖ ≤ 2) →
      (∀ y, ‖D.obs y‖ ≤ 2) →
      (∀ f, ‖D.mask' f‖ ≤ 1) →
      (∀ r, ‖D.X r‖ ≤ A) ∧ (∀ r, ‖D.X' r‖ ≤ A) ∧
      (∀ y, ‖D.obs y‖ ≤ A) ∧ (∀ r, ‖D.ζ r‖ ≤ A) ∧
      (∀ r, ‖D.zw r‖ ≤ A) ∧ (∀ h, ‖D.Nζ h‖ ≤ A) := by
  classical
  let U := 2*B*(1+Fintype.card I+Fintype.card J : ℝ)
  let A := U*(1+2*Fintype.card J*B)
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hUbase : 2*B ≤ U := by
    dsimp [U]
    have hI : 0 ≤ (Fintype.card I : ℝ) := Nat.cast_nonneg _
    have hJ : 0 ≤ (Fintype.card J : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hB₀ hI,mul_nonneg hB₀ hJ]
  have hUB : B ≤ U := by linarith
  have hUA : U ≤ A := by
    dsimp [A]
    exact le_mul_of_one_le_right hU (le_add_of_nonneg_right (by positivity))
  have hU₂ : 2 ≤ U := by linarith
  refine ⟨A,(hB.trans hUB).trans hUA,hUB.trans hUA,?_⟩
  intro D hc hu hroot hroot' hM hN hgrad hgrad' hobs hmask
  have hIb : (Fintype.card I : ℝ)*B*2 ≤ U := by
    dsimp [U]
    have hJ : 0 ≤ (Fintype.card J : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hJ hB₀]
  have hJb : (Fintype.card J : ℝ)*B*2 ≤ U := by
    dsimp [U]
    have hI : 0 ≤ (Fintype.card I : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg hI hB₀]
  have hX (r : Fin 2 × I) : ‖D.X r‖ ≤ U := by
    unfold EnergyData.X
    split
    · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul hc (hgrad _) (norm_nonneg _) hB₀).trans (by linarith)
    · exact (finite_sum_smul_bound (D.root r.2) D.grad B 2 hB₀ (by norm_num)
        (hroot _) hgrad).trans hIb
  have hX' (r : Fin 2 × J) : ‖D.X' r‖ ≤ U := by
    unfold EnergyData.X'
    split
    · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul hc (hgrad' _) (norm_nonneg _) hB₀).trans (by linarith)
    · exact (finite_sum_smul_bound (D.root' r.2) D.grad' B 2 hB₀ (by norm_num)
        (hroot' _) hgrad').trans hJb
  have hζ (r : Fin 2 × J) : ‖D.ζ r‖ ≤ U := by
    unfold EnergyData.ζ
    split
    · have hv : ‖if D.Long r.2 then (D.u'/‖D.grad' r.2‖) • D.grad' r.2
          else D.grad' r.2‖ ≤ 2 := by
        split
        · rename_i hlong
          have hp := hu.trans_lt hlong.2
          rw [norm_smul,Real.norm_of_nonneg (div_nonneg hu hp.le),
            div_mul_cancel₀ _ hp.ne']
          exact hlong.2.le.trans (hgrad' _)
        · exact hgrad' _
      rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_mul hc hv (norm_nonneg _) hB₀).trans (by linarith)
    · rw [norm_smul]
      simpa only [one_mul] using mul_le_mul (hmask _) (hX' _) (norm_nonneg _) zero_le_one
  have hsum : (Fintype.card (Fin 2 × J) : ℝ)*B*U ≤ A := by
    dsimp [A]
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith
  refine ⟨fun r => (hX r).trans hUA,fun r => (hX' r).trans hUA,
    fun y => (hobs y).trans (hU₂.trans hUA),fun r => (hζ r).trans hUA,?_ ,?_⟩
  · intro r
    exact (finite_sum_smul_bound (D.isoM r) D.ζ B U hB₀ hU (hM r) hζ).trans hsum
  · intro h
    exact (finite_sum_smul_bound (D.isoN h) D.ζ B U hB₀ hU (hN h) hζ).trans hsum

end SigmaModel.WeightLaw

