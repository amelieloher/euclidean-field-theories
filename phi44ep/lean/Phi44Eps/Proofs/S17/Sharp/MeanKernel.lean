module

public import Phi44Eps.Proofs.S17.Sharp.Inputs
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Laws.Translation
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.Noise.Kernels
import Phi44Eps.Proofs.S16.Response.Conditional
import Phi44Eps.Proofs.S16.Response.Tower
import Phi44Eps.Proofs.S16.Size.Mean
import Phi44Eps.Proofs.S16.Slopes.Schur
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S17.Sharp.Schur
import Phi44Eps.Proofs.S17.Sites.Near

/-!
# The mean of the smoothed response kernel

Paper `paper/phi44eps.tex`, lines 7245–7260. The kernel `E_{s,k}[Γ̃_κ^{ρ,h_ρ}]` is `meanResponse M ρ s κ k`. For the law `E_T` it is an even convolution kernel (`meanResponse_conv`, `meanResponse_symm`), with the sum
`E_T[Γ_κ^{ρ,h_ρ}[v₀]]` (`sum_meanResponse`). For `ρ ≤ s ≤ T` the kernels for `E_{s,k}` and for `E_T` are close (`meanResponse_replace`), since a source is forgotten.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Sharp

/-- The kernel `E_{s,k}[Γ̃_κ^{ρ,h_ρ}]`. -/
@[expose] noncomputable def meanResponse (M : ObsModel) (ρ s κ : ℝ) (k : M.Fld) : M.Mat := fun x y => ∫ q, M.smoothResponse ρ q κ x y ∂M.obsLaw ρ (.ofReal s) k

variable {c₁ D E Rmax T κ ρ s : ℝ} {J : JunctionConstants} {M : ObsModel}

section

variable (I : Inputs c₁ D E J M Rmax) (hρ : 4 * M.s₀ ≤ ρ) (hκ : 0 < κ)

include I hρ hκ

theorem meanResponse_mem (hρs : ρ ≤ s) (hs : s ≤ Rmax) (k : M.Fld) (x y : TorusSite M.N) : meanResponse M ρ s κ k x y ∈ Set.Icc 0 (D * ρ ^ (M.α - 3) * decayWeight c₁ ρ (x - y)) := by
  have hP := NoiseLayer.isProbabilityMeasure_obsLaw I.adm ρ (.ofReal s) k
  refine ⟨integral_nonneg fun q => (I.kernel ρ hρ (hρs.trans hs) κ hκ q x y).1, ?_⟩
  refine (integral_mono ((I.forget ρ s hρ hρs hs κ hκ).1 k x y) (integrable_const _) fun q => (I.kernel ρ hρ (hρs.trans hs) κ hκ q x y).2).trans_eq ?_
  simp

theorem meanResponse_symm (k : M.Fld) (x y : TorusSite M.N) : meanResponse M ρ s κ k x y = meanResponse M ρ s κ k y x :=
  integral_congr_ae (.of_forall fun q => (responseSchur M I.adm ρ q hρ κ hκ).1.apply y x)

theorem meanResponse_conv (hρT : ρ ≤ T) (hT : T ≤ Rmax) (x y : TorusSite M.N) : meanResponse M ρ T κ 0 x y = meanResponse M ρ T κ 0 (x - y) 0 := by
  have hM := I.adm
  have hρ0 : 0 < ρ := by linarith [hM.s₀_pos]
  refine MobilityBounds.IsConv.of_translate (fun a x y => ?_) x y
  have hB : M.IsBase (.ofReal T) 0 := ObsResponse.isBase_ofReal hM (by linarith [hM.s₀_pos]) 0
  have h1 := (responseTranslation M hM (.ofReal T) 0 hB a).1 ρ hρ0 (ENNReal.ofReal_le_ofReal hρT)
  have h2 (q : M.Fld) : M.smoothResponse ρ (fun z => q (z + a)) κ x y = M.smoothResponse ρ q κ (x + a) (y + a) := by
    have h3 := (responseTranslation M hM (.ofReal ρ) q (ObsResponse.isBase_ofReal hM (by linarith [hM.s₀_pos]) q) a).2 κ hκ
    have hK : MobilityBounds.IsConv (M.smooth ρ) := MobilityBounds.isConv_heat (N := M.N) (ρ ^ 2 / 2)
    simp only [ObsModel.smoothResponse, Matrix.mul_apply, Finset.sum_mul]
    symm
    rw [← Equiv.sum_comp (Equiv.addRight a)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight a)]
    refine Finset.sum_congr rfl fun w _ => ?_
    change M.smooth ρ (x + a) (w + a) * M.responseMat (.ofReal ρ) q κ (w + a) (z + a) * M.smooth ρ (z + a) (y + a) = _
    rw [hK.translate, hK.translate, h3]
  have hi := (I.forget ρ T hρ hρT hT κ hκ).1 0 x y
  have h0 : M.obsLaw ρ (.ofReal T) (fun x => (0 : M.Fld) (x + a)) = M.obsLaw ρ (.ofReal T) 0 := rfl
  rw [h0] at h1
  have hm : Measurable fun (k : M.Fld) x => k (x + a) := by fun_prop
  calc meanResponse M ρ T κ 0 (x + a) (y + a) = ∫ q, M.smoothResponse ρ (fun z => q (z + a)) κ x y ∂M.obsLaw ρ (.ofReal T) 0 := integral_congr_ae (.of_forall fun q => (h2 q).symm)
    _ = ∫ q, M.smoothResponse ρ q κ x y ∂(M.obsLaw ρ (.ofReal T) 0).map fun k x => k (x + a) := (integral_map hm.aemeasurable (by rw [h1]; exact hi.aestronglyMeasurable)).symm
    _ = _ := by rw [h1]; rfl

private theorem response_zeroWave (q : M.Fld) :
    M.response (.ofReal ρ) q κ (zeroWave M.N) (zeroWave M.N) = (Fintype.card (TorusSite M.N) : ℝ)⁻¹ * ∑ x, ∑ y, M.smoothResponse ρ q κ x y := by
  have hM := I.adm
  have hN : (0 : ℝ) < (M.N : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (NeZero.pos M.N)) 3
  have hv (x y : TorusSite M.N) : zeroWave M.N x * zeroWave M.N y = (Fintype.card (TorusSite M.N) : ℝ)⁻¹ := by
    have hc : (Fintype.card (TorusSite M.N) : ℝ) = (M.N : ℝ) ^ 3 := by simp [ZMod.card]
    rw [zeroWave, zeroWave, ← Real.rpow_add hN, hc]
    norm_num [Real.rpow_neg_one]
  have hK : M.smooth ρ *ᵥ zeroWave M.N = zeroWave M.N := by
    funext x
    change ∑ y, M.smooth ρ x y * ((M.N : ℝ) ^ 3) ^ (-(1 / 2) : ℝ) = _
    rw [← Finset.sum_mul, sum_smooth, one_mul, zeroWave]
  have h1 := (responseBilinear M hM _ q (ObsResponse.isBase_ofReal hM (s := ρ) (by linarith [hM.s₀_pos]) q) κ hκ).1 (zeroWave M.N) (zeroWave M.N)
  have h2 : zeroWave M.N ⬝ᵥ (M.smoothResponse ρ q κ *ᵥ zeroWave M.N) = zeroWave M.N ⬝ᵥ (M.responseMat (.ofReal ρ) q κ *ᵥ zeroWave M.N) := by
    rw [ObsModel.smoothResponse, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hK, ← SmoothGrad.smooth_dotProduct, hK]
  rw [h1, ← h2, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← hv x y]
  ring

/-- **The sum of the mean kernel** (line 7258) is the mean of the response of the zero wave. -/
theorem sum_meanResponse (hρT : ρ ≤ T) (hT : T ≤ Rmax) (x : TorusSite M.N) :
    ∑ y, meanResponse M ρ T κ 0 x y = ∫ q, M.response (.ofReal ρ) q κ (zeroWave M.N) (zeroWave M.N) ∂M.obsLaw ρ (.ofReal T) 0 := by
  have hi := (I.forget ρ T hρ hρT hT κ hκ).1 0
  have hc := meanResponse_conv I hρ hκ hρT hT
  have hrow (z : TorusSite M.N) : ∑ y, meanResponse M ρ T κ 0 z y = ∑ y, meanResponse M ρ T κ 0 x y := by
    rw [← Equiv.sum_comp (Equiv.addRight (z - x))]
    refine Finset.sum_congr rfl fun y _ => ?_
    change meanResponse M ρ T κ 0 z (y + (z - x)) = _
    rw [hc, hc x y, sub_add_eq_sub_sub, sub_right_comm, sub_sub_cancel]
  simp only [response_zeroWave I hρ hκ]
  rw [integral_const_mul, integral_finsetSum _ fun z _ => integrable_finsetSum _ fun y _ => hi z y]
  have e (z : TorusSite M.N) : ∫ q, ∑ y, M.smoothResponse ρ q κ z y ∂M.obsLaw ρ (.ofReal T) 0 = ∑ y, meanResponse M ρ T κ 0 x y := (integral_finsetSum _ fun y _ => hi z y).trans (hrow z)
  simp only [e]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- The kernel for `E_T` is the mean over `h_s` of the kernels for `E_{s,h_s}`. -/
private theorem meanResponse_tower (hρs : ρ ≤ s) (hsT : s ≤ T) (hT : T ≤ Rmax) (x y : TorusSite M.N) :
    Integrable (fun k => meanResponse M ρ s κ k x y) (M.obsLaw s (.ofReal T) 0) ∧ meanResponse M ρ T κ 0 x y = ∫ k, meanResponse M ρ s κ k x y ∂M.obsLaw s (.ofReal T) 0 := by
  have hM := I.adm
  have hρ0 : 0 < ρ := by linarith [hM.s₀_pos]
  have hs0 := hρ0.trans_le hρs
  have hb : IsChainBase (.ofReal T) (0 : M.Fld) := ⟨ENNReal.ofReal_pos.2 (hs0.trans_le hsT), fun e => absurd e ENNReal.ofReal_ne_top⟩
  have hi := (I.forget ρ T hρ (hρs.trans hsT) hT κ hκ).1 0 x y
  have e1 := NoiseLayer.obsLaw_eq_comp (h := 0) hM hb hρ0 hρs (ENNReal.ofReal_le_ofReal hsT)
  rw [e1] at hi
  have h1 := ObsResponse.integrable_mean hi
  have h2 := ObsResponse.integral_mean hi
  simp only [NoiseLayer.obsKernel_apply hM ρ hs0] at h1 h2
  refine ⟨h1, Eq.trans ?_ h2.symm⟩
  rw [← e1]
  rfl

omit I hρ hκ in
private theorem size_sub_le (hs : 0 < s) (x : TorusSite M.N) (k k' : M.Fld) : M.size s x (k - k') ≤ M.size s x k * (1 + M.size s x k') := by
  have h1 : M.size s x (k - k') ≤ M.size s x k + (M.size s x (k - k' - k) - 1) := NaturalSize.obsSize_le_add hs x (k - k') k
  have h2 : M.size s x (k - k' - k) = M.size s x k' := by
    rw [show k - k' - k = -k' by abel]
    simp [ObsModel.size, obsSize]
  have h3 : 1 ≤ M.size s x k := one_le_obsSize hs.le x k
  have h4 : 1 ≤ M.size s x k' := one_le_obsSize hs.le x k'
  rw [h2] at h1
  nlinarith

/-- **The kernel is replaced by its mean** (line 7247). -/
theorem meanResponse_replace (hD : 1 ≤ D) (hρs : ρ ≤ s) (hsT : s ≤ T) (hT : T ≤ Rmax) (k : M.Fld) (x : TorusSite M.N) :
    ∑ y, |meanResponse M ρ s κ k x y - meanResponse M ρ T κ 0 x y| * decayWeight c₁ ρ (x - y) ^ (-(1 / 4) : ℝ) ≤
      3 * D ^ 2 * ρ ^ M.α * ((ρ / s) ^ ((3 - M.α) / 2)) ^ (1 / 6 : ℝ) * M.size s x k ^ (1 / 2 : ℝ) := by
  have hM := I.adm
  have hρ0 : 0 < ρ := by linarith [hM.s₀_pos]
  have hs0 := hρ0.trans_le hρs
  have hP := NoiseLayer.isProbabilityMeasure_obsLaw hM s (.ofReal T) 0
  set ν := M.obsLaw s (.ofReal T) 0 with hν
  have hsz (q : M.Fld) : 1 ≤ M.size s x q := one_le_obsSize hs0.le x q
  -- the mean size
  have hz : M.size T x 0 = 1 := by simp [ObsModel.size, obsSize]
  have h1 := I.size T s 0 x (hρ.trans hρs) hsT hT
  rw [hz] at h1
  have hiz : Integrable (fun q => M.size s x q) ν :=
    ⟨(sizeMeasurableSites M s x).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall fun q => zero_le_one.trans (hsz q))).2 (h1.trans_lt ENNReal.ofReal_lt_top)⟩
  have h2 : ∫ q, M.size s x q ∂ν ≤ 2 * D := by
    have h3 := h1
    rw [← ofReal_integral_eq_lintegral_ofReal hiz (.of_forall fun q => zero_le_one.trans (hsz q)), ENNReal.ofReal_le_ofReal_iff (by linarith)] at h3
    linarith
  set Q := (ρ / s) ^ ((3 - M.α) / 2) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set A := D * ρ ^ M.α * Q ^ (1 / 6 : ℝ) * M.size s x k ^ (1 / 2 : ℝ) with hA
  have hA0 : 0 ≤ A := by
    have := hsz k
    positivity
  have hw (y : TorusSite M.N) : 0 ≤ decayWeight c₁ ρ (x - y) ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg (Real.exp_pos _).le _
  have hid (y : TorusSite M.N) : Integrable (fun q => |meanResponse M ρ s κ k x y - meanResponse M ρ s κ q x y|) ν := ((integrable_const _).sub (meanResponse_tower I hρ hκ hρs hsT hT x y).1).abs
  have hy (y : TorusSite M.N) : |meanResponse M ρ s κ k x y - meanResponse M ρ T κ 0 x y| ≤ ∫ q, |meanResponse M ρ s κ k x y - meanResponse M ρ s κ q x y| ∂ν := by
    obtain ⟨t1, t2⟩ := meanResponse_tower I hρ hκ hρs hsT hT x y
    have e : meanResponse M ρ s κ k x y - meanResponse M ρ T κ 0 x y = ∫ q, (meanResponse M ρ s κ k x y - meanResponse M ρ s κ q x y) ∂ν := by
      rw [integral_sub (integrable_const _) t1, ← t2]
      simp
    rw [e]
    exact abs_integral_le_integral_abs
  calc _ ≤ ∑ y, (∫ q, |meanResponse M ρ s κ k x y - meanResponse M ρ s κ q x y| ∂ν) * decayWeight c₁ ρ (x - y) ^ (-(1 / 4) : ℝ) := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hy y) (hw y)
    _ = ∫ q, ∑ y, |meanResponse M ρ s κ k x y - meanResponse M ρ s κ q x y| * decayWeight c₁ ρ (x - y) ^ (-(1 / 4) : ℝ) ∂ν := by
        rw [integral_finsetSum _ fun y _ => (hid y).mul_const _]
        simp only [integral_mul_const]
    _ ≤ ∫ q, A * (1 + M.size s x q) ∂ν := by
        refine integral_mono (integrable_finsetSum _ fun y _ => (hid y).mul_const _) (((integrable_const _).add hiz).const_mul _) fun q => ?_
        refine ((I.forget ρ s hρ hρs (hsT.trans hT) κ hκ).2 k q x).trans ?_
        have h3 := size_sub_le hs0 x k q
        have h4 : 0 ≤ M.size s x (k - q) := zero_le_one.trans (one_le_obsSize hs0.le x _)
        have h5 : M.size s x (k - q) ^ (1 / 6 : ℝ) ≤ M.size s x k ^ (1 / 2 : ℝ) * (1 + M.size s x q) := by
          have h6 := hsz k
          have h7 := hsz q
          calc _ ≤ (M.size s x k * (1 + M.size s x q)) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow h4 h3 (by norm_num)
            _ = M.size s x k ^ (1 / 6 : ℝ) * (1 + M.size s x q) ^ (1 / 6 : ℝ) := Real.mul_rpow (by linarith) (by linarith)
            _ ≤ M.size s x k ^ (1 / 2 : ℝ) * (1 + M.size s x q) ^ (1 : ℝ) :=
                mul_le_mul (Real.rpow_le_rpow_of_exponent_le h6 (by norm_num)) (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity) (by positivity)
            _ = _ := by rw [Real.rpow_one]
        rw [Real.mul_rpow hQ0 h4]
        calc _ = D * ρ ^ M.α * Q ^ (1 / 6 : ℝ) * M.size s x (k - q) ^ (1 / 6 : ℝ) := by ring
          _ ≤ D * ρ ^ M.α * Q ^ (1 / 6 : ℝ) * (M.size s x k ^ (1 / 2 : ℝ) * (1 + M.size s x q)) := mul_le_mul_of_nonneg_left h5 (by positivity)
          _ = _ := by rw [hA]; ring
    _ = A * (1 + ∫ q, M.size s x q ∂ν) := by
        rw [integral_const_mul, integral_add (integrable_const _) hiz]
        simp
    _ ≤ A * (3 * D) := mul_le_mul_of_nonneg_left (by linarith) hA0
    _ = _ := by rw [hA]; ring

end

end Phi44Eps.Proofs.Sharp
