module

public import YMFlow.M1.Proofs.Fluctuation.Leg2
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc21
import YMFlow.Lib.Torus.Torus01
public import YMFlow.Lib.Torus.Torus06
import YMFlow.Lib.Torus.Torus13

/-!
# Loewner bounds on `K̂` and `C_K` (helper of Fluctuation)

For `K` of the class (e.class) and `k ∈ [-π,π]⁴ \ {0}`:
`0 ≤ K̂ ≤ (η⁻¹+1)|h|²Π` and `|w|² ≤ (η⁻¹+1)|h|² w*C_K w`, `w*C_K w ≤ η⁻¹|h|⁻²|Πw|²` on `w = Πw`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Fluctuation

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

theorem curl_wnorm0 : curlKern.wnorm 0 ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (curlKern_wnorm_le 0 le_rfl)

theorem symbolK_comb {K : Kern} (hK : K.wnorm 0 ≠ ⊤) (a : ℝ) (k : Dir → ℝ) :
    (combK a K).symbolK k = (a : ℂ) • symbolK0 k - K.symbolK k := by
  ext i i'
  rw [Matrix.sub_apply, Matrix.smul_apply, ← Lib.Torus.symbolK_curl_eq, Lib.Torus.symbolK_apply, Lib.Torus.symbolK_apply,
    Lib.Torus.symbolK_apply]
  have e : ∀ z : Pt ℤ, ((combK a K (0, i) (z, i') : ℝ) : ℂ) * ewave k z =
      (a : ℂ) * ((curlKern (0, i) (z, i') : ℂ) * ewave k z) - (K (0, i) (z, i') : ℂ) * ewave k z :=
    fun z => by simp only [combK]; push_cast; ring
  rw [tsum_congr e, Summable.tsum_sub ((Lib.Torus.symb_summable_norm curl_wnorm0 i i' k).of_norm.mul_left _)
    (Lib.Torus.symb_summable_norm hK i i' k).of_norm, tsum_mul_left, smul_eq_mul]

section Bounds

variable {η ν : ℝ} (hη : 0 < η) (hν : 0 < ν) {K : Kern} (hK : InClass η ν K)
  (hL : _root_.YMFlow.Legendre.Stmt) {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0)

include hη hν hK hL hk hk0

theorem symb_nonneg (x : Dir → ℂ) : 0 ≤ Lib.Torus.qf (K.symbolK k) x := by
  obtain ⟨h1, -, h3, -, h5, -⟩ := (hL η hη K (Lib.Misc.legHyp hη hν hK)).1 k hk hk0
  exact Lib.Torus.psd_of_inv (Lib.Torus.symbolK_herm hK.1 hK.2.1 k) h1 h5 h3 x

theorem symb_le (x : Dir → ℂ) :
    Lib.Torus.qf (K.symbolK k) x ≤ (η⁻¹ + 1) * (hsq k * Lib.Torus.nsq (piK k *ᵥ x)) := by
  have hH := combHyp hη hν hK
  obtain ⟨h1, -, h3, -, h5, -⟩ := (hL 1 one_pos _ hH).1 k hk hk0
  have h := Lib.Torus.psd_of_inv (Lib.Torus.symbolK_herm hH.1 hH.2.1 k) h1 h5 h3 x
  rw [symbolK_comb (Lib.Misc.legHyp hη hν hK).2.2.1, Lib.Torus.qf_sub, Lib.Torus.qf_smul, Lib.Torus.qf_K0 (Lib.Misc.hvec_ne_zero hk hk0)] at h
  linarith

theorem symb_psd : (K.symbolK k).PosSemidef :=
  Lib.Torus.psd_of_qf (Lib.Torus.symbolK_herm hK.1 hK.2.1 k) (symb_nonneg hη hν hK hL hk hk0)

/-- Lower bound on `C_K` on the complement of `h`. -/
theorem CK_lower (w : Dir → ℂ) (hw : piK k *ᵥ w = w) :
    Lib.Torus.nsq w ≤ (η⁻¹ + 1) * hsq k * Lib.Torus.qf (K.transInv k) w := by
  obtain ⟨-, -, -, h4, -, -⟩ := (hL η hη K (Lib.Misc.legHyp hη hν hK)).1 k hk hk0
  obtain ⟨h1, -, h3, -, -, -⟩ := (hL η hη K (Lib.Misc.legHyp hη hν hK)).1 k hk hk0
  have hH := Lib.Torus.symbolK_herm hK.1 hK.2.1 k
  set u := K.transInv k *ᵥ w
  have hu : K.symbolK k *ᵥ u = w := by rw [mulVec_mulVec, h4, hw]
  have hq : Lib.Torus.qf (K.transInv k) w = Lib.Torus.qf (K.symbolK k) u := by
    conv_lhs => rw [← hu]
    rw [Lib.Torus.qf_congr, hH.eq, mul_assoc, h3]
    exact congrArg (fun M => Lib.Torus.qf M u) (Lib.Misc.Y_mul_pi h1)
  have hl : ∀ y, Lib.Torus.qf (K.symbolK k) y ≤ (η⁻¹ + 1) * hsq k * Lib.Torus.nsq y := fun y => by
    have := symb_le hη hν hK hL hk hk0 y
    have h2 := Lib.Torus.nsq_piOf_le (hvec k) y
    have h0 : 0 ≤ (η⁻¹ + 1) * hsq k :=
      mul_nonneg (by positivity) (Lib.Misc.hsq_pos_of_ne (Lib.Misc.hvec_ne_zero hk hk0)).le
    calc _ ≤ (η⁻¹ + 1) * (hsq k * Lib.Torus.nsq (piK k *ᵥ y)) := this
      _ = (η⁻¹ + 1) * hsq k * Lib.Torus.nsq (piOf (hvec k) *ᵥ y) := by rw [mul_assoc]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 h0
  have := Lib.Torus.nsq_mulVec_le (symb_psd hη hν hK hL hk hk0) hl u
  rw [hu] at this
  rw [hq]
  exact this

/-- Upper bound on `C_K`. -/
theorem CK_upper (w : Dir → ℂ) :
    Lib.Torus.qf (K.transInv k) w ≤ η⁻¹ * (hsq k)⁻¹ * Lib.Torus.nsq (piK k *ᵥ w) := by
  obtain ⟨-, -, -, -, -, h6⟩ := (hL η hη K (Lib.Misc.legHyp hη hν hK)).1 k hk hk0
  have := Lib.Torus.qf_le_of_le h6 w
  rwa [Lib.Torus.qf_smul, piK, Lib.Torus.qf_piOf] at this

end Bounds

end YMFlow.M1.Fluctuation
