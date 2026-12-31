module

public import YMFlow.M1.Proofs.Lift.HsqB
public import YMFlow.M1.Proofs.Lift.Per
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc30
import YMFlow.Lib.Torus.Torus02
import YMFlow.Lib.Torus.Torus06

/-!
# Lift: bounds on `C_m(k)` and `K̂_n(q)` from Statement 4.10 (helper of Lift)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Lift

open YMFlow Matrix

/-- `|C_m(k)| ≤ 64(1+16C)/|h(k)|²`, from `C_m = Π Ĝ Π` and `|Ĝ - |h|⁻²| ≤ C`. -/
theorem mnorm_transInv_le {K : Kern} {C : ℝ}
    (h : ∀ k : Dir → ℝ, hsq k ≠ 0 → ∃ G : Matrix Dir Dir ℂ, K.transInv k = piK k * G * piK k ∧
      mnorm (G - ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ C)
    (k : Dir → ℝ) (hk : hsq k ≠ 0) : mnorm (K.transInv k) ≤ 64 * (1 + 16 * C) / hsq k := by
  obtain ⟨G, hG, hGD⟩ := h k hk
  have hpos : 0 < hsq k := lt_of_le_of_ne (Lib.Misc.hsq_nonneg k) (Ne.symm hk)
  have hC : 0 ≤ C := (Lib.Torus.mnorm_nonneg _).trans hGD
  have h1 : mnorm G ≤ (hsq k)⁻¹ + C := by
    have : G = (G - ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) + ((hsq k : ℂ)⁻¹) • 1 := by abel
    have hD : mnorm (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ (hsq k)⁻¹ := (Lib.Misc.mnorm_smul_Fluctuation _ _).trans (by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
      exact mul_le_of_le_one_right (inv_nonneg.2 hpos.le) Lib.Misc.mnorm_one_le)
    calc mnorm G = mnorm ((G - ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) + ((hsq k : ℂ)⁻¹) • 1) := by
          rw [← this]
      _ ≤ _ := Lib.Misc.mnorm_add _ _
      _ ≤ C + (hsq k)⁻¹ := add_le_add hGD hD
      _ = _ := add_comm _ _
  have h2 : mnorm (K.transInv k) ≤ 64 * mnorm G := by
    rw [hG]
    have a1 := Lib.Misc.mnorm_mul (piK k * G) (piK k)
    have a2 := Lib.Misc.mnorm_mul (piK k) G
    have a3 := Lib.Misc.mnorm_piK_le k
    have a4 := Lib.Torus.mnorm_nonneg (piK k)
    have a5 := Lib.Torus.mnorm_nonneg G
    nlinarith [mul_nonneg a4 a5, mul_nonneg (mul_nonneg a4 a5) a4]
  have h16 := Lib.Misc.hsq_le k
  calc mnorm (K.transInv k) ≤ 64 * mnorm G := h2
    _ ≤ 64 * ((hsq k)⁻¹ + C) := by linarith
    _ ≤ 64 * (1 + 16 * C) / hsq k := by
        rw [le_div_iff₀ hpos]
        have : (hsq k)⁻¹ * hsq k = 1 := inv_mul_cancel₀ hk
        nlinarith [mul_nonneg hC hpos.le]

/-- `|K̂(q)| ≤ (2 + Cπ⁴) |h(q)|²` at every `q` with `h(q) ≠ 0`, from `|K̂ - K̂₀| ≤ C|k|⁴`. -/
theorem mnorm_symbolK_le {K : Kern} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k : Dir → ℝ, k ≠ 0 → mnorm (K.symbolK k - symbolK0 k) ≤ C * kEuc k ^ 4)
    (q : Dir → ℝ) (hq : hvec q ≠ 0) : mnorm (K.symbolK q) ≤ (2 + C * Real.pi ^ 4) * hsq q := by
  obtain ⟨q', hq', z, hz⟩ := Lib.Torus.exists_shift q
  have hq0 := hvec_ne_of_shift hz hq
  subst hz
  rw [Lib.Torus.symbolK_shift]
  have hs : hsq (Lib.Torus.shiftK q' z) = hsq q' := by unfold hsq; rw [Lib.Torus.hvec_shift]
  rw [hs]
  have h1 : K.symbolK q' = (K.symbolK q' - symbolK0 q') + symbolK0 q' := by abel
  have h2 := h q' hq0
  have h3 := mnorm_K0_le q'
  have h4 := Lib.Misc.hsq_ge hq'
  have h5 := Lib.Misc.kEuc_le hq'
  have h6 := Lib.Misc.kEuc_nonneg q'
  have hpi := Real.pi_pos
  have h7 : kEuc q' ^ 4 ≤ (2 * Real.pi) ^ 2 * kEuc q' ^ 2 := by
    have : kEuc q' ^ 2 ≤ (2 * Real.pi) ^ 2 := pow_le_pow_left₀ h6 h5 2
    nlinarith [sq_nonneg (kEuc q')]
  have h8 : kEuc q' ^ 2 ≤ Real.pi ^ 2 / 4 * hsq q' := by
    have : 0 < 4 / Real.pi ^ 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
    have := h4
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    nlinarith
  calc mnorm (K.symbolK q') ≤ mnorm (K.symbolK q' - symbolK0 q') + mnorm (symbolK0 q') := by
        conv_lhs => rw [h1]
        exact Lib.Misc.mnorm_add _ _
    _ ≤ C * kEuc q' ^ 4 + 2 * hsq q' := add_le_add h2 h3
    _ ≤ C * ((2 * Real.pi) ^ 2 * (Real.pi ^ 2 / 4 * hsq q')) + 2 * hsq q' := by
        gcongr
        exact h7.trans (by gcongr)
    _ = (2 + C * Real.pi ^ 4) * hsq q' := by ring

end YMFlow.M1.Lift

end
