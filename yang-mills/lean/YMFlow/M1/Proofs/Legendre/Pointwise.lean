module

public import YMFlow.M1.Proofs.Legendre.Coercive
public import YMFlow.M1.Proofs.Legendre.Transverse
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Torus.Torus01

@[expose] public section

noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace YMFlow.M1.Legendre

open YMFlow

theorem hvec_ne_of_hsq_pos {k : Dir → ℝ} (h : 0 < hsq k) : hvec k ≠ 0 := by
  intro h0
  have : hsq k = 0 := by simp [hsq, h0]
  exact h.ne' this

theorem hvec_neg (k : Dir → ℝ) : hvec (-k) = fun i => conj (hvec k i) := by
  funext i
  simp only [hvec, Pi.neg_apply, map_sub, map_one, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  congr 2
  push_cast
  ring

/-- The hypotheses of Statement 4.4, in the form used here. -/
structure Setup (η : ℝ) (K : Kern) : Prop where
  pos : 0 < η
  symm : K.IsSymm
  transInv : K.TransInv
  wnorm : K.wnorm 0 ≠ ⊤
  grad : K.VanishesOnGrad
  coer : ∀ A : Link ℤ →₀ ℝ, η * curlSq A ≤ K.quad A

theorem Setup.hc {η : ℝ} {K : Kern} (S : Setup η K) (k : Dir → ℝ) (w : Dir → ℂ)
    (hw : star (hvec k) ⬝ᵥ w = 0) :
    (η * hsq k) * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (K.symbolK k *ᵥ w)).re := by
  have := coercive S.pos.le S.wnorm S.transInv S.coer k w
  rw [qform_eq, hw] at this
  simpa [mul_sub, mul_assoc] using this

theorem Setup.herm {η : ℝ} {K : Kern} (S : Setup η K) (k : Dir → ℝ) :
    (K.symbolK k).IsHermitian := Lib.Torus.symbolK_herm S.symm S.transInv k

theorem Setup.sym_h {η : ℝ} {K : Kern} (S : Setup η K) (k : Dir → ℝ) :
    K.symbolK k *ᵥ hvec k = 0 := Lib.Torus.symbolK_mulVec_hvec S.wnorm S.transInv S.grad k

theorem Setup.pointwise {η : ℝ} {K : Kern} (S : Setup η K) {k : Dir → ℝ} (hk : hvec k ≠ 0) :
    K.symbolK k *ᵥ hvec k = 0 ∧ K.transInv k *ᵥ hvec k = 0 ∧
      K.transInv k * K.symbolK k = piK k ∧ K.symbolK k * K.transInv k = piK k ∧
      0 ≤ K.transInv k ∧ K.transInv k ≤ ((η⁻¹ * (hsq k)⁻¹ : ℝ) : ℂ) • piK k := by
  have hlam : 0 < η * hsq k := mul_pos S.pos (Lib.Misc.hsq_pos_of_ne hk)
  have hc := S.hc k
  have hH := S.herm k
  have hY := S.sym_h k
  have hu := isUnit_det_of_coercive hlam hH hY hc
  refine ⟨hY, C_mulVec hlam hH hY hc, transInvMat_mul hk hY (Lib.Misc.vecMul_star_zero hH hY) hu,
    Y_mul_C hlam hk hH hY hc, ?_⟩
  have := transInv_bounds hlam hk hH hY hc
  rw [mul_inv] at this
  exact this

theorem Setup.neg {η : ℝ} {K : Kern} (S : Setup η K) (k : Dir → ℝ) :
    K.transInv (-k) = (K.transInv k).map (starRingEnd ℂ) := by
  by_cases hk : hvec k = 0
  · have hk' : hvec (-k) = 0 := by rw [hvec_neg]; funext i; simp [hk]
    simp [Kern.transInv, transInvMat, hk, hk']
  · have hlam : 0 < η * hsq k := mul_pos S.pos (Lib.Misc.hsq_pos_of_ne hk)
    have hu := isUnit_det_of_coercive hlam (S.herm k) (S.sym_h k) (S.hc k)
    unfold Kern.transInv
    rw [Lib.Torus.symbolK_neg, hvec_neg]
    exact transInvMat_conj hu

end YMFlow.M1.Legendre
