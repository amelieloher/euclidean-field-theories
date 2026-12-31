module

public import Phi44Eps.Statements.S17.FastPart
public import Phi44Eps.Statements.S17.SharpJunction
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S16.Slopes.Bijection
import Phi44Eps.Proofs.S16.Slopes.Length
import Phi44Eps.Proofs.S17.Long.Kernels
import Phi44Eps.Proofs.S17.Long.Recursion
import Phi44Eps.Proofs.S17.Long.Settings

/-!
# Lemma 17.7: the fast part at long lengths

Paper `paper/phi44eps.tex`, lines 7304–7366. A good rate `κ/2` gives the lengths of the cell (`good_lengths`), and Proposition 17.6(ii), (iii) its two bounds. So `slow_bound` applies. Proposition 17.6(i) is not used.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Matrix Topology

namespace Phi44Eps.Proofs

namespace LongLengths

/-- The numbers of e.junc.setting for a rate `κ` such that `κ/2` is good for `T`. -/
private theorem good_lengths {J : JunctionConstants} {M : ObsModel} {T κ : ℝ} (hM : M.IsAdmissible) (hΛ : 1 ≤ J.Λ) (hk : 0 ≤ J.k) (hg : M.IsGoodRate J T (κ / 2)) :
    0 < κ ∧ 4 * M.s₀ ≤ M.length (.ofReal T) κ ∧ M.farLength J T κ ≤ T ∧ κ ≤ M.θ ∧ (M.invMob (.ofReal T) κ)⁻¹ = κ * M.length (.ofReal T) κ ^ M.α := by
  have h0 := hM.s₀_pos
  have hΛ0 : 0 < J.Λ := by linarith
  have hκ2 := hg.rate_pos
  have hκ : 0 < κ := by linarith
  have hexp : 1 ≤ Real.exp (2 * J.Λ) := Real.one_le_exp (by linarith)
  have h1 : 8 * M.s₀ ≤ M.length (.ofReal T) (κ / 2) := le_trans (by nlinarith) hg.length_ge
  have hδ : 0 < J.Λ ^ (-J.k) := Real.rpow_pos_of_pos hΛ0 _
  have hT0 : 0 < T := (mul_pos_iff_of_pos_left hδ).1 (by linarith [hg.length_le])
  have hδ1 : J.Λ ^ (-J.k) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hΛ (by linarith)
  have hT : 4 * M.s₀ ≤ T := by linarith [hg.length_le, mul_le_of_le_one_left hT0.le hδ1]
  have hT' := ENNReal.ofReal_le_ofReal hT
  obtain ⟨b1, -, -, -, b5, -, -, -, -, b10, b11⟩ := lengthSlopes M hM (.ofReal T) hT' κ hκ
  have h2 : M.length (.ofReal T) κ ≤ M.length (.ofReal T) (κ / 2) := ((lengthBijection M hM (.ofReal T) hT').2.1 hκ2 hκ (half_lt_self hκ)).le
  have hα := (alpha_bounds hM).1
  have h3 : M.length (.ofReal T) (κ / 2) ≤ 2 * M.length (.ofReal T) κ := by
    refine (Real.rpow_le_rpow_iff (b1.le.trans h2) (by positivity) (by linarith : 0 < M.α)).1 (b10.trans ?_)
    rw [Real.mul_rpow zero_le_two b1.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg b1.le _)
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ 2 ^ M.α := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have h4 : 4 * M.s₀ ≤ M.length (.ofReal T) κ := by linarith
  refine ⟨hκ, h4, ?_, (b11 h4).1.trans (b11 h4).2, by rw [b5, inv_inv]⟩
  have h5 : J.Λ ^ J.k * J.Λ ^ (-J.k) = 1 := by rw [← Real.rpow_add hΛ0, add_neg_cancel, Real.rpow_zero]
  calc J.Λ ^ J.k * M.length (.ofReal T) κ ≤ J.Λ ^ J.k * (J.Λ ^ (-J.k) * T) := mul_le_mul_of_nonneg_left (h2.trans hg.length_le) (Real.rpow_nonneg hΛ0.le _)
    _ = T := by rw [← mul_assoc, h5, one_mul]

end LongLengths

open LongLengths

/-- **Lemma 17.7, The fast part at long lengths** (`Phi44Eps.FastPartAtLongLengths.Stmt`, line 7304). -/
theorem fastPartAtLongLengths_of (_h1 : Phi44Eps.SharpLowerJunction.partResponse.Stmt) (h2 : Phi44Eps.SharpLowerJunction.partGradient.Stmt) (h3 : Phi44Eps.SharpLowerJunction.partFast.Stmt) :
    Phi44Eps.FastPartAtLongLengths.Stmt := by
  intro K
  filter_upwards [exists_inputs K, h2 K, h3 K] with c₁ ⟨C₁, C₂, hI⟩ ⟨Cg, hg⟩ ⟨Cf, hf⟩
  set E := max 0 (max Cg Cf) with hE
  have hE0 : 0 ≤ E := le_max_left _ _
  have hEg : Cg ≤ E := (le_max_left _ _).trans (le_max_right _ _)
  have hEf : Cf ≤ E := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨2 * E + 97, (hI.and (hg.and hf)).mono ?_⟩
  rintro J M Rmax ⟨I, G, F⟩ T κ hT hgood h b' x₀ hsize hb'
  have hM := I.adm
  have hΛ := I.Λ_pos
  have hΛ1 := I.one_le
  have hk := I.one_le_k
  obtain ⟨hκ, hℓ4, hRT, hκθ, hinv⟩ := good_lengths hM hΛ1 (by linarith) hgood
  intro R b s hs
  set ℓ := M.length (.ofReal T) κ with hℓ
  have h2s := I.two_le
  have hℓ0 : 0 < ℓ := by linarith
  have hΛk : 1 ≤ J.Λ ^ J.k := Real.one_le_rpow hΛ1 (by linarith)
  have hRe : R = J.Λ ^ J.k * ℓ := rfl
  have hℓR : ℓ ≤ R := by rw [hRe]; exact le_mul_of_one_le_left hℓ0.le hΛk
  have hR0 : 0 < R := hℓ0.trans_le hℓR
  set B := starNormSq (c₁ / 8) R x₀ b' with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hsm (x : TorusSite M.N) : 0 ≤ torusHeatKernel M.N (M.midLength J T κ ^ 2 / 2) x := Kernels.torusHeatKernel_nonneg M.N (by positivity) x
  have hc := I.c_pos
  have hc' := I.c_le
  have hstar : starNormSq (c₁ / 8) R x₀ b ≤ J.Λ ^ 2 * B := by
    have h4 : M.midLength J T κ ^ 2 = ℓ * R := Real.sq_sqrt (mul_nonneg hℓ0.le hR0.le)
    have h5 : ∑ x : TorusSite M.N, Real.exp (c₁ / 8 / R * torusNorm x) * torusHeatKernel M.N (M.midLength J T κ ^ 2 / 2) x ≤ J.Λ := by
      refine (sum_smooth_le (R := R) ?_ (by linarith) ?_).trans I.heat_le
      · rw [h4]
        nlinarith
      · rw [div_mul_cancel₀ _ hR0.ne']
        linarith
    refine (starNormSq_conv_le (by positivity) hR0 x₀ _ b' hsm).trans (mul_le_mul_of_nonneg_right ?_ hB0)
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (hsm x)) h5 2
  have H : Cell c₁ E J M Rmax R ℓ κ h b B x₀ :=
    { length_ge := hℓ4
      R_eq := hRe
      R_le := hRT.trans hT
      rate_pos := hκ
      rate_le := hκθ
      size_le := hsize
      b_nonneg := fun x => Finset.sum_nonneg fun y _ => mul_nonneg (hsm (x - y)) (hb' y)
      B_nonneg := hB0
      star_le := hstar
      fast := by
        obtain ⟨f1, f2⟩ := F T κ hT hgood h b' x₀ hsize hb'
        rw [← ofReal_integral_eq_lintegral_ofReal f1 (.of_forall fun η => sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (f2.trans ?_)
        have f3 : J.Λ ^ (Cf - junctionC₃ * J.k / 2) ≤ J.Λ ^ E := Real.rpow_le_rpow_of_exponent_le hΛ1 (by linarith [I.k_ge])
        have f4 : 0 ≤ ℓ ^ M.α := Real.rpow_nonneg hℓ0.le _
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right f3 f4) hB0
      grad := fun s hs u hu => by
        have g1 := (G T κ hT hgood h b' x₀ hsize hb' κ (by simp) s hs u hu (M.slowGrad (.ofReal R) h κ b) (by left; rfl)).2
        rw [div_eq_mul_inv, hinv] at g1
        refine g1.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
        have g2 : J.Λ ^ Cg ≤ J.Λ ^ E := Real.rpow_le_rpow_of_exponent_le hΛ1 hEg
        have g3 : 0 ≤ (ℓ / s) ^ junctionC₃ := Real.rpow_nonneg (div_nonneg hℓ0.le (hℓ0.le.trans hs.1)) _
        have g4 : 0 ≤ κ * ℓ ^ M.α := mul_nonneg hκ.le (Real.rpow_nonneg hℓ0.le _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right g2 g3) (Real.sqrt_nonneg _)) g4 }
  have hs1 : ℓ ≤ s := (le_mul_of_one_le_left hℓ0.le (Real.one_le_rpow hΛ1 (by linarith [I.k_ge]))).trans hs.1
  rw [fastMinusNoise_eq]
  exact ⟨differentiable_fmn hM (by linarith) hs.2 (H.memLp_fast I) _ b, slow_bound I H hE0 hs.1 hs.2⟩

end Phi44Eps.Proofs
