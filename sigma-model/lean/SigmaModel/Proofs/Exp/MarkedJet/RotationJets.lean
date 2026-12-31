module

public import SigmaModel.Proofs.Obs.Jets.RotationDerivOfSpinJet
public import SigmaModel.Proofs.Bg.Gauss.Jets.Composition

/-! # MarkedJet: fixed-input derivatives of the output spin (L1576) -/

public section

namespace SigmaModel.MarkedJets

open NormedSpace ObsJets ContinuousLinearMap

theorem rotation_derivative {G : Type} {n m : ℕ} (A : Fin m → G → Skew n)
    (V : Config G n) (x : G) (u : ℝ) (hu : 0 ≤ u)
    (hA : ∀ j v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖)
    (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun z : Fin m → ℝ => (rotateSpins A z V x : Amb n)) 0‖ ≤
      ((m : ℝ) * u) ^ j := by
  let L := parameterGenerator (fun k => A k x) 1
  let E : SpinEnd n →L[ℝ] Amb n := apply ℝ (Amb n) (V x : Amb n)
  have hL : ‖L‖ ≤ (m : ℝ) * u := by
    apply opNorm_le_bound _ (by positivity)
    intro z
    change ‖parameterGenerator (fun k => A k x) 1 z‖ ≤ _
    rw [parameterGenerator_apply]
    simp only [mul_one]
    calc
      _ ≤ ∑ k, ‖z k • matrixEnd n (A k x)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin m, ‖z‖ * u := by
        apply Finset.sum_le_sum
        intro k hk
        rw [norm_smul]
        apply mul_le_mul (norm_le_pi_norm z k) _ (norm_nonneg _) (norm_nonneg _)
        apply opNorm_le_bound _ hu
        intro v
        rw [matrixEnd_apply]
        exact hA k v
      _ = _ := by simp [mul_assoc, mul_comm, mul_left_comm]
  have hE : ‖E‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro v
    simpa [E] using v.le_opNorm (V x : Amb n)
  have hexp : ContDiff ℝ j (exp : SpinEnd n → SpinEnd n) :=
    contDiff_iff_contDiffAt.mpr fun y => (exp_analytic (𝕂 := ℝ) y).contDiffAt
  have he : ‖iteratedFDeriv ℝ j (exp : SpinEnd n → SpinEnd n) 0‖ ≤ 1 := by
    apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
    intro v
    classical
    rw [(exp_hasFPowerSeriesOnBall (𝕂 := ℝ)
      (𝔸 := SpinEnd n)).iteratedFDeriv_eq_sum_of_completeSpace]
    have hp (σ : Equiv.Perm (Fin j)) :
        ‖expSeries ℝ (SpinEnd n) j (fun i => v (σ i))‖ ≤
          (j.factorial : ℝ)⁻¹ * ∏ i, ‖v i‖ := by
      refine ((expSeries ℝ (SpinEnd n) j).le_opNorm _).trans ?_
      rw [show (∏ i, ‖v (σ i)‖) = ∏ i, ‖v i‖ from Equiv.prod_comp σ (fun i => ‖v i‖)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [expSeries, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤
        (j.factorial : ℝ)⁻¹)]
      exact mul_le_of_le_one_right (by positivity)
        (ContinuousMultilinearMap.norm_mkPiAlgebraFin_le.trans
          (max_le le_rfl (norm_id_le (𝕜 := ℝ) (E := Amb n))))
    calc
      _ ≤ ∑ σ : Equiv.Perm (Fin j), ‖expSeries ℝ (SpinEnd n) j (fun i => v (σ i))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ : Equiv.Perm (Fin j), (j.factorial : ℝ)⁻¹ * ∏ i, ‖v i‖ :=
        Finset.sum_le_sum fun σ _ => hp σ
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, one_mul]
        field_simp
  have heq : (fun z : Fin m → ℝ => (rotateSpins A z V x : Amb n)) = E ∘ exp ∘ L := by
    funext z
    simp [rotateSpins_ambient, E, L, parameterGenerator_apply, Function.comp_def]
  rw [heq, E.iteratedFDeriv_comp_left ((hexp.comp L.contDiff).contDiffAt) le_rfl]
  refine (E.norm_compContinuousMultilinearMap_le _).trans ?_
  rw [L.iteratedFDeriv_comp_right hexp 0 le_rfl, map_zero]
  apply (mul_le_mul_of_nonneg_left
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) (norm_nonneg _)).trans
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ 1 * (1 * ((m : ℝ) * u) ^ j) := by gcongr
    _ = _ := by ring

end SigmaModel.MarkedJets

