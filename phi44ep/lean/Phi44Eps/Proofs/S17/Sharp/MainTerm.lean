module

public import Phi44Eps.Proofs.S17.Sharp.MeanKernel
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S16.Dependence.Weights
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels
import Phi44Eps.Proofs.S17.Sharp.Schur
import Phi44Eps.Proofs.S17.Sharp.Slowly
import Phi44Eps.Proofs.S17.Sharp.Weights

/-!
# The main term of the flux

Paper `paper/phi44eps.tex`, lines 7245–7260. For `β = K_σ^{1/2} b̂` with `b̂ ≥ 0` and `ρ ≤ σ`, the pairing of `w` with `(E_{s,k}[Γ̃_κ^{ρ,h_ρ}] - L K_ρ) β` is at most `Θ (∑ₓ ς_{s,x}(k) w(x)²)^{1/2} |b̂|` (`exists_main_le`).
Here `Θ` has the terms of the paper: the kernel is replaced by its mean, the mean acts on `β` as its mass, the mass is `L` up to the defect of the saturation, and `K_ρ` acts on `β` as the identity.
-/

public section

open Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Sharp

variable {c₁ D E Rmax T κ ρ s : ℝ} {J : JunctionConstants} {M : ObsModel}

private theorem heat_even {t : ℝ} (ht : 0 ≤ t) (x : TorusSite M.N) : torusHeatKernel M.N t (-x) = torusHeatKernel M.N t x := by
  have h := smooth_comm M √(2 * t) (-x) 0
  have e : √(2 * t) ^ 2 / 2 = t := by rw [Real.sq_sqrt (by linarith)]; ring
  change torusHeatKernel M.N (√(2 * t) ^ 2 / 2) (-x - 0) = torusHeatKernel M.N (√(2 * t) ^ 2 / 2) (0 - -x) at h
  rwa [e, sub_zero, zero_sub, neg_neg] at h

/-- `K_ρ^{1/2} K_ρ^{1/2}` has the kernel of `e^{ρ²Δ}`. -/
theorem smooth_mul_self (M : ObsModel) (ρ : ℝ) : M.smooth ρ * M.smooth ρ = Matrix.circulant (torusHeatKernel M.N (ρ ^ 2)) := by
  have h := MobilityBounds.heat_mul (N := M.N) (ρ ^ 2 / 2) (ρ ^ 2 / 2)
  rwa [add_halves] at h

private theorem dot_le (hs : 0 < s) (k w z : M.Fld) : |w ⬝ᵥ z| ≤ √(∑ x, M.size s x k * w x ^ 2) * √(sqNorm z) := by
  refine (abs_dotProduct_le w z).trans ((sum_abs_mul_le w z).trans ?_)
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (sqNorm_le_sum hs k w)) (Real.sqrt_nonneg _)

/-- `|⟨w, z⟩| ≤ A (∑ ς w²)^{1/2} ‖B‖` for `|z| ≤ A ς^{1/2} B`. -/
private theorem dot_le_size (hs : 0 < s) (k w z B : M.Fld) {A : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : ∀ x, |z x| ≤ A * M.size s x k ^ (1 / 2 : ℝ) * B x) :
    |w ⬝ᵥ z| ≤ A * √(∑ x, M.size s x k * w x ^ 2) * √(sqNorm B) := by
  have h0 (x : TorusSite M.N) : 0 ≤ M.size s x k := zero_le_one.trans (one_le_size hs.le x k)
  have h1 := sum_abs_mul_le (fun x => √(M.size s x k) * w x) B
  have e (x : TorusSite M.N) : (√(M.size s x k) * w x) ^ 2 = M.size s x k * w x ^ 2 := by rw [mul_pow, Real.sq_sqrt (h0 x)]
  simp only [e] at h1
  calc _ ≤ ∑ x, |w x| * |z x| := abs_dotProduct_le w z
    _ ≤ ∑ x, A * (|√(M.size s x k) * w x| * |B x|) := sum_le_sum fun x _ => by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (hB x), Real.sqrt_eq_rpow]
        calc _ ≤ |w x| * (A * M.size s x k ^ (1 / 2 : ℝ) * B x) := mul_le_mul_of_nonneg_left (h x) (abs_nonneg _)
          _ = _ := by ring
    _ = A * ∑ x, |√(M.size s x k) * w x| * |B x| := (mul_sum _ _ _).symm
    _ ≤ A * (√(∑ x, M.size s x k * w x ^ 2) * √(sqNorm B)) := mul_le_mul_of_nonneg_left h1 hA
    _ = _ := by ring

/-- **The main term** (lines 7245–7260). -/
theorem exists_main_le : ∃ A : ℝ → ℝ, ∀ {c₁ D E Rmax T κ ρ s σ L : ℝ} {J : JunctionConstants} {M : ObsModel}, Inputs c₁ D E J M Rmax → 0 < c₁ → c₁ ≤ 1 / 8 → 1 ≤ D → A c₁ ≤ D →
    4 * M.s₀ ≤ ρ → 0 < κ → ρ ≤ s → s ≤ T → T ≤ Rmax → ρ ≤ σ → σ ≤ T → 0 ≤ L → ∀ b' : M.Fld, 0 ≤ b' → ∀ k w : M.Fld,
      |w ⬝ᵥ ((meanResponse M ρ s κ k - L • (M.smooth ρ * M.smooth ρ)) *ᵥ (M.smooth σ *ᵥ b'))| ≤
        (3 * D ^ 3 * ρ ^ M.α * (((ρ / s) ^ ((3 - M.α) / 2)) ^ (1 / 6 : ℝ) + ρ ^ 2 / σ ^ 2) +
          |∫ q, M.response (.ofReal ρ) q κ (zeroWave M.N) (zeroWave M.N) ∂M.obsLaw ρ (.ofReal T) 0 - L| + D * L * (ρ ^ 2 / σ ^ 2)) *
          √(∑ x, M.size s x k * w x ^ 2) * √(sqNorm b') := by
  obtain ⟨C₁, hC₁, H₁⟩ := exists_even_mulVec_le
  obtain ⟨C₂, hC₂, H₂⟩ := exists_sup_le
  refine ⟨fun c => C₂ / c ^ 3 + 2 * C₁ * (8 / c ^ 2 * (512 * (12 / c) ^ 3)) + 2 * C₁ * (2 * TestVector.heatConst), ?_⟩
  intro c₁ D E Rmax T κ ρ s σ L J M I hc₁ hc₁' hD hA hρ hκ hρs hsT hT hρσ hσT hL b' hb' k w
  have hM := I.adm
  have hs0 := hM.s₀_pos
  have h2 := I.two_le
  have hρ0 : 0 < ρ := by linarith
  have hσ0 : 0 < σ := by linarith
  have hs' : 0 < s := by linarith
  have hh := TestVector.heatConst_pos
  have a1 : 0 < C₂ / c₁ ^ 3 := by positivity
  have a2 : 0 < 2 * C₁ * (8 / c₁ ^ 2 * (512 * (12 / c₁) ^ 3)) := by positivity
  have a3 : 0 < 2 * C₁ * (2 * TestVector.heatConst) := by positivity
  have hσN : σ ≤ M.N := hσT.trans (hT.trans I.le_side)
  have hτ : 2 ≤ σ ^ 2 / 2 := by nlinarith
  have hτ' : σ ^ 2 / 2 ≤ 2 * (M.N : ℝ) ^ 2 := by nlinarith
  set W := √(∑ x, M.size s x k * w x ^ 2) with hW
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  set β := M.smooth σ *ᵥ b' with hβ
  have hβ' : β = Matrix.circulant (torusHeatKernel M.N (σ ^ 2 / 2)) *ᵥ b' := rfl
  have hβ0 : 0 ≤ β := fun x => sum_nonneg fun y _ => mul_nonneg (SmoothGrad.smooth_nonneg M σ x y) (hb' y)
  have hβ1 : √(sqNorm β) ≤ √(sqNorm b') := Real.sqrt_le_sqrt (sqNorm_smooth_le M σ b')
  set m := ∫ q, M.response (.ofReal ρ) q κ (zeroWave M.N) (zeroWave M.N) ∂M.obsLaw ρ (.ofReal T) 0 with hm
  set G := meanResponse M ρ s κ k with hG
  set g : M.Fld := fun x => meanResponse M ρ T κ 0 x 0 with hg
  have hρT := hρs.trans hsT
  have hconv := meanResponse_conv I hρ hκ hρT hT
  have hGT : meanResponse M ρ T κ 0 = Matrix.circulant g := by
    ext x y
    exact hconv x y
  have hg0 (y : TorusSite M.N) : 0 ≤ g y := (meanResponse_mem I hρ hκ hρT hT 0 y 0).1
  have hgeven (y : TorusSite M.N) : g (-y) = g y := by
    have h := hconv 0 y
    rw [zero_sub] at h
    exact h.symm.trans (meanResponse_symm I hρ hκ 0 0 y)
  have hgsum : ∑ y, g y = m := by
    rw [hm, ← sum_meanResponse I hρ hκ hρT hT 0]
    exact sum_congr rfl fun y _ => (meanResponse_symm I hρ hκ 0 y 0)
  set H := torusHeatKernel M.N (ρ ^ 2) with hH
  have hH0 (y : TorusSite M.N) : 0 ≤ H y := Kernels.torusHeatKernel_nonneg _ (sq_nonneg ρ) y
  have hHsum : ∑ y, H y = 1 := Kernels.sum_torusHeatKernel _ _
  have hαρ : 0 < ρ ^ M.α := Real.rpow_pos_of_pos hρ0 _
  -- the first term: the kernel is replaced by its mean
  obtain ⟨B, hB0, hB1, hB2⟩ := H₂ M.N c₁ ρ σ hc₁ (by linarith) (by linarith) hρσ (by linarith) hσN b' hb'
  have t1 : |w ⬝ᵥ ((G - Matrix.circulant g) *ᵥ β)| ≤ 3 * D ^ 3 * ρ ^ M.α * ((ρ / s) ^ ((3 - M.α) / 2)) ^ (1 / 6 : ℝ) * W * √(sqNorm b') := by
    have h3 := dot_le_size hs' k w ((G - Matrix.circulant g) *ᵥ β) B (A := 3 * D ^ 2 * ρ ^ M.α * ((ρ / s) ^ ((3 - M.α) / 2)) ^ (1 / 6 : ℝ)) (by positivity) hB0 fun x => ?_
    · refine h3.trans ?_
      have h4 : √(sqNorm B) ≤ D * √(sqNorm b') := hB2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
      calc _ ≤ 3 * D ^ 2 * ρ ^ M.α * ((ρ / s) ^ ((3 - M.α) / 2)) ^ (1 / 6 : ℝ) * W * (D * √(sqNorm b')) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring
    · rw [← hGT]
      calc _ ≤ ∑ y, |(G - meanResponse M ρ T κ 0) x y * β y| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ y, |G x y - meanResponse M ρ T κ 0 x y| * decayWeight c₁ ρ (x - y) ^ (-(1 / 4) : ℝ) * B x := sum_le_sum fun y _ => by
            rw [abs_mul, abs_of_nonneg (hβ0 y), Matrix.sub_apply, mul_assoc]
            exact mul_le_mul_of_nonneg_left (hB1 x y) (abs_nonneg _)
        _ = (∑ y, |G x y - meanResponse M ρ T κ 0 x y| * decayWeight c₁ ρ (x - y) ^ (-(1 / 4) : ℝ)) * B x := (sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (meanResponse_replace I hρ hκ hD hρs hsT hT k x) (hB0 x)
  -- the second term: the mean acts as its mass
  have t2 : |w ⬝ᵥ (Matrix.circulant g *ᵥ β - m • β)| ≤ D ^ 2 * ρ ^ M.α * (ρ ^ 2 / σ ^ 2) * W * √(sqNorm b') := by
    have h3 := H₁ M.N (σ ^ 2 / 2) hτ hτ' g hg0 hgeven b'
    rw [hgsum, ← hβ'] at h3
    have h4 : ∑ y, g y * torusNorm y ^ 2 ≤ D * ρ ^ (M.α - 3) * (8 / c₁ ^ 2 * (512 * (12 / c₁) ^ 3) * ρ ^ 5) := by
      calc _ ≤ ∑ y, D * ρ ^ (M.α - 3) * (decayWeight c₁ ρ y * torusNorm y ^ 2) := sum_le_sum fun y _ => by
            have := (meanResponse_mem I hρ hκ hρT hT 0 y 0).2
            rw [sub_zero] at this
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
        _ = D * ρ ^ (M.α - 3) * ∑ y : TorusSite M.N, decayWeight c₁ ρ y * torusNorm y ^ 2 := (mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (sum_decayWeight_sq_le hc₁ (by linarith) (by linarith)) (by positivity)
    have h5 : ρ ^ (M.α - 3) * ρ ^ 5 = ρ ^ M.α * ρ ^ 2 := by
      rw [← Real.rpow_natCast ρ 5, ← Real.rpow_natCast ρ 2, ← Real.rpow_add hρ0, ← Real.rpow_add hρ0]
      congr 1
      push_cast
      ring
    refine (dot_le hs' k w _).trans ?_
    calc _ ≤ W * (C₁ / (σ ^ 2 / 2) * (D * ρ ^ (M.α - 3) * (8 / c₁ ^ 2 * (512 * (12 / c₁) ^ 3) * ρ ^ 5)) * √(sqNorm b')) :=
          mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity)) (Real.sqrt_nonneg _))) hW0
      _ = (2 * C₁ * (8 / c₁ ^ 2 * (512 * (12 / c₁) ^ 3))) * (D * (ρ ^ (M.α - 3) * ρ ^ 5) / σ ^ 2 * W * √(sqNorm b')) := by field_simp
      _ ≤ D * (D * (ρ ^ (M.α - 3) * ρ ^ 5) / σ ^ 2 * W * √(sqNorm b')) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by rw [h5]; ring
  have t3 : |w ⬝ᵥ ((m - L) • β)| ≤ |m - L| * W * √(sqNorm b') := by
    rw [dotProduct_smul, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((dot_le hs' k w β).trans (mul_le_mul_of_nonneg_left hβ1 hW0)) (abs_nonneg _)
  have t4 : |w ⬝ᵥ (Matrix.circulant H *ᵥ β - (1 : ℝ) • β)| ≤ D * (ρ ^ 2 / σ ^ 2) * W * √(sqNorm b') := by
    have h3 := H₁ M.N (σ ^ 2 / 2) hτ hτ' H hH0 (heat_even (sq_nonneg ρ)) b'
    rw [hHsum, ← hβ'] at h3
    have h4 := sum_heat_sq_le M.N (ρ := ρ) (by linarith)
    refine (dot_le hs' k w _).trans ?_
    calc _ ≤ W * (C₁ / (σ ^ 2 / 2) * (2 * TestVector.heatConst * ρ ^ 2) * √(sqNorm b')) :=
          mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity)) (Real.sqrt_nonneg _))) hW0
      _ = (2 * C₁ * (2 * TestVector.heatConst)) * (ρ ^ 2 / σ ^ 2 * W * √(sqNorm b')) := by field_simp
      _ ≤ D * (ρ ^ 2 / σ ^ 2 * W * √(sqNorm b')) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  have e : (G - L • (M.smooth ρ * M.smooth ρ)) *ᵥ β = (G - Matrix.circulant g) *ᵥ β + (Matrix.circulant g *ᵥ β - m • β) + (m - L) • β - L • (Matrix.circulant H *ᵥ β - (1 : ℝ) • β) := by
    rw [smooth_mul_self, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec]
    module
  rw [e, dotProduct_sub, dotProduct_add, dotProduct_add, dotProduct_smul L w, smul_eq_mul]
  have t4' : |L * (w ⬝ᵥ (Matrix.circulant H *ᵥ β - (1 : ℝ) • β))| ≤ L * (D * (ρ ^ 2 / σ ^ 2) * W * √(sqNorm b')) := by
    rw [abs_mul, abs_of_nonneg hL]
    exact mul_le_mul_of_nonneg_left t4 hL
  have t2' : D ^ 2 * ρ ^ M.α * (ρ ^ 2 / σ ^ 2) * W * √(sqNorm b') ≤ 3 * D ^ 3 * ρ ^ M.α * (ρ ^ 2 / σ ^ 2) * W * √(sqNorm b') := by
    have h3 : D ^ 2 ≤ 3 * D ^ 3 := by nlinarith [sq_nonneg D, mul_nonneg (sq_nonneg D) (sub_nonneg.2 hD)]
    gcongr
  refine ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 (t2.trans t2'))) t3)) t4')).trans_eq ?_
  ring

end Phi44Eps.Proofs.Sharp
