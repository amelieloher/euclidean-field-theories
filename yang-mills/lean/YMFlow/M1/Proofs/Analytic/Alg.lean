module

public import YMFlow.M1.Proofs.Analytic.PartB
public import YMFlow.M1.Proofs.Analytic.Kcheck
import YMFlow.Lib.Torus.Torus01

/-!
# Algebra of part (c) of Statement 4.11 (helper of Analytic)

`ℓ²t_{m,0} = diag(σ_i² ŵ²)`, `ȟ_i = 2ℓ sin(k_i/2ℓ) σ_i`, hence `ȟᵀ(ℓ²t_{m,0})⁻¹ȟ = 𝒫/ŵ²`;
`ȟᵀM⁻¹ȟ = 𝒫·den`; on `𝒟_m`, `Ĝ = 𝒫⁻¹M` and `Ǩ^Δ` is the right side of (e.kcheck).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Analytic

open YMFlow Matrix

/-- The diagonal entries `σ_i² ŵ²` of `ℓ_m² t_{m,0}`. -/
def tau (b r m : ℕ) (k : Dir → ℂ) (i : Dir) : ℂ := sigmaA (b ^ m) 0 (k i) ^ 2 * what0 b r m k ^ 2

theorem T_eq {b : ℕ} (hb : Odd b) (r m : ℕ) (k : Dir → ℂ) :
    ellC b m ^ 2 • tjz b r m 0 k = diagonal (tau b r m k) := by
  have hl := ellC_ne hb m
  unfold tjz tau what0
  rw [← Matrix.diagonal_smul]
  congr 1; funext i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [← Finset.prod_pow]
  simp only [← pow_mul']
  field_simp

theorem hcheck_eq {b : ℕ} (hb : Odd b) (m : ℕ) (w : ℂ) :
    2 * Complex.sin (w / 2) =
      2 * ellC b m * Complex.sin (w / (2 * ellC b m)) * sigmaA (b ^ m) 0 w := by
  obtain ⟨h, hh⟩ := Lib.Torus.odd_half (hb.pow (n := m))
  have hl : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * h + 1 ≠ 0)
  have key := dA_mul_sin h (w / ((2 * h + 1 : ℕ) : ℂ))
  have e1 : ((2 * h + 1 : ℕ) : ℂ) * (w / ((2 * h + 1 : ℕ) : ℂ)) / 2 = w / 2 := by field_simp
  have e2 : w / ((2 * h + 1 : ℕ) : ℂ) / 2 = w / (2 * ((2 * h + 1 : ℕ) : ℂ)) := by ring
  rw [e1, e2] at key
  unfold ellC sigmaA
  rw [hh]
  simp only [zpow_zero, one_mul, Int.cast_zero, mul_zero, add_zero]
  rw [← key]; ring

theorem Pm_eq0 (b m : ℕ) (k : Dir → ℂ) :
    Pm b m k = ellC b m ^ 2 * ∑ i, 4 * Complex.sin (k i / (2 * ellC b m)) ^ 2 := by
  simp [Pm, Dz]

theorem qT_eq {b : ℕ} (hb : Odd b) (r m : ℕ) (k : Dir → ℂ)
    (hs : ∀ i, sigmaA (b ^ m) 0 (k i) ≠ 0) (hw : what0 b r m k ≠ 0) :
    hcheck k ⬝ᵥ ((diagonal (tau b r m k))⁻¹ *ᵥ hcheck k) = Pm b m k * (what0 b r m k ^ 2)⁻¹ := by
  have ht : ∀ i, tau b r m k i ≠ 0 := fun i => mul_ne_zero (pow_ne_zero 2 (hs i)) (pow_ne_zero 2 hw)
  rw [inv_diag_eq ht, Pm_eq0, Finset.mul_sum, Finset.sum_mul]
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_diagonal]
  unfold hcheck tau
  rw [hcheck_eq hb m (k i)]
  have := hs i
  field_simp
  ring

theorem inv_expand {T M Gr : Matrix Dir Dir ℂ} {P : ℂ} (hM : M = T + P • Gr) (hT : IsUnit T.det)
    (hMu : IsUnit M.det) : M⁻¹ = T⁻¹ - P • (T⁻¹ * Gr * M⁻¹) := by
  have h1 : T⁻¹ * M * M⁻¹ = T⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hMu, mul_one]
  have h2 : T⁻¹ * M * M⁻¹ = M⁻¹ + P • (T⁻¹ * Gr * M⁻¹) := by
    rw [hM, Matrix.mul_add, Matrix.nonsing_inv_mul _ hT, Matrix.add_mul, one_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  exact eq_sub_of_add_eq (h2.symm.trans h1)

theorem quad_expand {T M Gr : Matrix Dir Dir ℂ} {P : ℂ} (hM : M = T + P • Gr) (hT : IsUnit T.det)
    (hMu : IsUnit M.det) (h : Dir → ℂ) :
    h ⬝ᵥ (M⁻¹ *ᵥ h) = h ⬝ᵥ (T⁻¹ *ᵥ h) - P * (h ⬝ᵥ ((T⁻¹ * Gr * M⁻¹) *ᵥ h)) := by
  have e := inv_expand hM hT hMu
  conv_lhs => rw [e]
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]

theorem quad_M {b : ℕ} (hb : Odd b) (r m : ℕ) (k : Dir → ℂ)
    (hs : ∀ i, sigmaA (b ^ m) 0 (k i) ≠ 0) (hw : what0 b r m k ≠ 0)
    (hMu : IsUnit (Mmat b r m k).det) :
    hcheck k ⬝ᵥ ((Mmat b r m k)⁻¹ *ᵥ hcheck k) = Pm b m k * denF b r m k := by
  have ht : ∀ i, tau b r m k i ≠ 0 := fun i => mul_ne_zero (pow_ne_zero 2 (hs i)) (pow_ne_zero 2 hw)
  have hT : IsUnit (ellC b m ^ 2 • tjz b r m 0 k).det := by
    rw [T_eq hb, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => ht i)
  rw [quad_expand (show Mmat b r m k = ellC b m ^ 2 • tjz b r m 0 k + Pm b m k • Greg b r m k
    from rfl) hT hMu, T_eq hb, qT_eq hb r m k hs hw, denF, T_eq hb]
  ring

theorem Ghat_split {b : ℕ} (hb : Odd b) (r m : ℕ) (k : Dir → ℂ) :
    Ghat b r m k = Greg b r m k + (Dz b m 0 k)⁻¹ • tjz b r m 0 k := by
  have hb1 : 1 ≤ b ^ m := Nat.one_le_iff_ne_zero.2 (pow_ne_zero m (by rintro rfl; simp at hb))
  unfold Ghat Greg
  rw [← Finset.add_sum_erase _ _ (zero_mem_centredCube hb1)]
  abel

theorem Ghat_eq_M {b : ℕ} (hb : Odd b) (r m : ℕ) (k : Dir → ℂ) (hP : Pm b m k ≠ 0) :
    Ghat b r m k = (Pm b m k)⁻¹ • Mmat b r m k := by
  rw [Ghat_split hb, Mmat, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hP, one_smul, add_comm]
  congr 2
  have hl := ellC_ne hb m
  rw [Pm, mul_inv]
  field_simp

theorem kcheck_M {b : ℕ} (hb : Odd b) (r m : ℕ) (k : Dir → ℂ) (hP : Pm b m k ≠ 0)
    (hMu : IsUnit (Mmat b r m k).det)
    (hq : hcheck k ⬝ᵥ ((Mmat b r m k)⁻¹ *ᵥ hcheck k) = Pm b m k * denF b r m k)
    (hd : denF b r m k ≠ 0) :
    hcheck k ⬝ᵥ ((Ghat b r m k)⁻¹ *ᵥ hcheck k) ≠ 0 ∧
      KDelta b r m k = kcheckRHS (Ghat b r m k) (hcheck k) := by
  have hGi : (Ghat b r m k)⁻¹ = Pm b m k • (Mmat b r m k)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Ghat_eq_M hb r m k hP, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ hP, one_smul, Matrix.nonsing_inv_mul _ hMu]
  have hq' : hcheck k ⬝ᵥ ((Ghat b r m k)⁻¹ *ᵥ hcheck k) = Pm b m k * (Pm b m k * denF b r m k) := by
    rw [hGi, Matrix.smul_mulVec, dotProduct_smul, hq, smul_eq_mul]
  refine ⟨by rw [hq']; exact mul_ne_zero hP (mul_ne_zero hP hd), ?_⟩
  unfold kcheckRHS KDelta
  rw [hq', hGi]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Matrix.smul_mulVec,
    Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul]
  field_simp

end YMFlow.M1.Analytic
