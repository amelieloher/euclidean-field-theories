module

public import YMFlow.M1.Proofs.Fluctuation.MN
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc21
import YMFlow.Lib.Misc.Misc30
import YMFlow.Lib.Torus.Torus06
import YMFlow.Lib.Torus.Torus13

/-!
# `C_K - |h|⁻²Π = O(|k|⁻¹)` when `K̂ - K̂₀ = O(|k|³)` (helper of Fluctuation)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

theorem inv_hsq_le {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0) :
    (hsq k)⁻¹ ≤ Real.pi ^ 2 / 4 * (kEuc k ^ 2)⁻¹ := by
  have hp := Lib.Misc.hsq_pos_of_ne (Lib.Misc.hvec_ne_zero hk hk0)
  have he := Lib.Misc.kEuc_pos hk0
  have hg := Lib.Misc.hsq_ge hk
  have hpi := Real.pi_pos
  rw [inv_le_iff_one_le_mul₀ hp]
  calc (1 : ℝ) = 4 / Real.pi ^ 2 * kEuc k ^ 2 * (Real.pi ^ 2 / 4 * (kEuc k ^ 2)⁻¹) := by
        field_simp
    _ ≤ hsq k * (Real.pi ^ 2 / 4 * (kEuc k ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_right hg (by positivity)
    _ = _ := mul_comm _ _

section Bounds

variable {η ν : ℝ} (hη : 0 < η) (hν : 0 < ν) {K : Kern} (hK : InClass η ν K)
  (hL : _root_.YMFlow.Legendre.Stmt) {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0)

include hη hν hK hL hk hk0

theorem CK_mnorm : mnorm (K.transInv k) ≤ η⁻¹ * (hsq k)⁻¹ := by
  obtain ⟨-, -, -, -, h5, -⟩ := (hL η hη K (Lib.Misc.legHyp hη hν hK)).1 k hk hk0
  have hp := Lib.Misc.hsq_pos_of_ne (Lib.Misc.hvec_ne_zero hk hk0)
  refine mnorm_psd (Matrix.nonneg_iff_posSemidef.1 h5) (by positivity) fun x => ?_
  refine (CK_upper hη hν hK hL hk hk0 x).trans ?_
  exact mul_le_mul_of_nonneg_left (Lib.Torus.nsq_piOf_le _ x) (by positivity)

theorem CK_diff_eq : K.transInv k - ((hsq k : ℂ)⁻¹) • piK k =
    K.transInv k * (symbolK0 k - K.symbolK k) * (((hsq k : ℂ)⁻¹) • piK k) := by
  obtain ⟨-, h2, h3, -, -, -⟩ := (hL η hη K (Lib.Misc.legHyp hη hν hK)).1 k hk hk0
  have hh := Lib.Misc.hvec_ne_zero hk hk0
  have hc : (hsq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Lib.Misc.hsq_pos_of_ne hh).ne'
  have hCP : K.transInv k * piK k = K.transInv k := Lib.Misc.Y_mul_pi h2
  have hPP : piK k * piK k = piK k := Lib.Misc.piOf_idem _
  rw [Lib.Torus.symbolK0_eq hh, mul_sub, sub_mul, h3]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hPP, hCP]
  rw [inv_mul_cancel₀ hc, one_smul]

variable (hcub : ∀ q, mnorm (K.symbolK q - symbolK0 q) ≤ η⁻¹ * kEuc q ^ 3)

include hcub

theorem CK_diff : mnorm (K.transInv k - ((hsq k : ℂ)⁻¹) • piK k) ≤
    η⁻¹ ^ 2 * Real.pi ^ 4 * (kEuc k)⁻¹ := by
  have hp := Lib.Misc.hsq_pos_of_ne (Lib.Misc.hvec_ne_zero hk hk0)
  have he := Lib.Misc.kEuc_pos hk0
  have hpi := Real.pi_pos
  rw [CK_diff_eq hη hν hK hL hk hk0]
  have m1 := CK_mnorm hη hν hK hL hk hk0
  have m2 : mnorm (symbolK0 k - K.symbolK k) ≤ η⁻¹ * kEuc k ^ 3 := by
    have := hcub k
    rwa [← neg_sub, show mnorm (-(K.symbolK k - symbolK0 k)) = mnorm (K.symbolK k - symbolK0 k)
      from by unfold mnorm; exact norm_neg _]
  have m3 : mnorm (((hsq k : ℂ)⁻¹) • piK k) ≤ (hsq k)⁻¹ := by
    refine (Lib.Misc.mnorm_smul_Fluctuation _ _).trans ?_
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    exact mul_le_of_le_one_right (by positivity) (mnorm_piOf _)
  have hi := inv_hsq_le hk hk0
  have n1 := Lib.Torus.mnorm_nonneg (K.transInv k)
  have n2 := Lib.Torus.mnorm_nonneg (symbolK0 k - K.symbolK k)
  have n3 := Lib.Torus.mnorm_nonneg (((hsq k : ℂ)⁻¹) • piK k)
  calc _ ≤ 4 * mnorm (K.transInv k * (symbolK0 k - K.symbolK k)) *
        mnorm (((hsq k : ℂ)⁻¹) • piK k) := Lib.Misc.mnorm_mul _ _
    _ ≤ 4 * (4 * mnorm (K.transInv k) * mnorm (symbolK0 k - K.symbolK k)) *
        mnorm (((hsq k : ℂ)⁻¹) • piK k) := by
        gcongr; exact Lib.Misc.mnorm_mul _ _
    _ ≤ 4 * (4 * (η⁻¹ * (hsq k)⁻¹) * (η⁻¹ * kEuc k ^ 3)) * (hsq k)⁻¹ := by gcongr
    _ = 16 * η⁻¹ ^ 2 * kEuc k ^ 3 * ((hsq k)⁻¹) ^ 2 := by ring
    _ ≤ 16 * η⁻¹ ^ 2 * kEuc k ^ 3 * (Real.pi ^ 2 / 4 * (kEuc k ^ 2)⁻¹) ^ 2 := by
        gcongr
    _ = η⁻¹ ^ 2 * Real.pi ^ 4 * (kEuc k)⁻¹ := by field_simp; ring

end Bounds

end YMFlow.M1.Fluctuation
