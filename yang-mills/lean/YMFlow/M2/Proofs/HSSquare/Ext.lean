module

public import YMFlow.M2.Proofs.HSSquare.WPoinc
import YMFlow.Lib.Haar.Haar02
import YMFlow.Lib.Haar.Haar05
import YMFlow.Lib.Misc.Misc18

/-!
# The exterior derivative of a weak gradient vanishes (x.hssquare, step 2)

If `𝖸` is the weak gradient of `v` (`HS.IsWeakGrad`), then `d𝖸 = 0` (`HS.IsExtDeriv 𝖸 0`): testing the
weak gradient against `R_aφ`, `R_bφ` and `φ`, the defining identity of `d𝖸` becomes `∫ v · (d∂φ)_{ab} = 0`
(`dX_grad`). `kk` and `ite_lbp_sum` are copied from the proof of x.hsform (`Proj.lean`).
-/

public section

noncomputable section

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory

namespace YMFlow.M2.Proofs.HSSquare

open YMFlow

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `(d∂φ)_{ab} = 0`, written in the frame. -/
private theorem dd_zero {φ : (ι → SU N) → ℝ} (hφ : HS.IsSmooth φ) (a b : HS.VecIdx ι N)
    (U : ι → SU N) :
    Lib.Haar.vD (Lib.Haar.vD φ b) a U - Lib.Haar.vD (Lib.Haar.vD φ a) b U +
      (if a.1 = b.1 then ∑ A, Lib.Misc.kk a b A * Lib.Haar.vD φ (a.1, A) U else 0) = 0 := by
  have h := Lib.Haar.dX_grad hφ U a b
  have hxc : ∀ c, Lib.Haar.xc (HS.grad φ) c = Lib.Haar.vD φ c := fun c => funext fun V => Lib.Haar.cmp_grad hφ V c
  simp only [Lib.Haar.dX, hxc, Lib.Misc.ite_lbp_sum] at h
  simp only [Lib.Haar.cmp_grad hφ] at h
  exact h

/-- **`d𝖸 = 0`** for a weak gradient `𝖸`. -/
theorem isExt_of_weakGrad {v : (ι → SU N) → ℝ} {Y : (ι → SU N) → (ι → Lie N)}
    (hv : MemLp v 2 (HS.haar ι N)) (hY : MemLp Y 2 (HS.haar ι N)) (hw : HS.IsWeakGrad v Y) :
    HS.IsExtDeriv Y 0 := by
  refine ⟨hw.2.1, fun a b => integrable_zero _ _ _, fun φ hφ a b => ?_⟩
  have hYc := Lib.Haar.memLp_xc hY
  have W : ∀ (c : HS.VecIdx ι N) {ψ : (ι → SU N) → ℝ}, HS.IsSmooth ψ →
      ∫ U, Lib.Haar.xc Y c U * ψ U ∂HS.haar ι N = -∫ U, v U * Lib.Haar.vD ψ c U ∂HS.haar ι N :=
    fun c ψ hψ => hw.2.2 ψ hψ c
  have Iv : ∀ {q : (ι → SU N) → ℝ}, Continuous q →
      Integrable (fun U => v U * q U) (HS.haar ι N) :=
    fun hq => Lib.Haar.integrable_mul_L2 hv (Lib.Haar.memLp_of_continuous hq _ 2)
  have Iy : ∀ (c : HS.VecIdx ι N) {q : (ι → SU N) → ℝ}, Continuous q →
      Integrable (fun U => Lib.Haar.xc Y c U * q U) (HS.haar ι N) :=
    fun c _ hq => Lib.Haar.integrable_mul_L2 (hYc c) (Lib.Haar.memLp_of_continuous hq _ 2)
  have cφ := Lib.Haar.IsSmooth.continuous hφ
  have ca := Lib.Haar.continuous_vD hφ a
  have cb := Lib.Haar.continuous_vD hφ b
  have cab := Lib.Haar.continuous_vD (Lib.Haar.isSmooth_vD hφ a) b
  have cba := Lib.Haar.continuous_vD (Lib.Haar.isSmooth_vD hφ b) a
  have hite : ∀ U, (if a.1 = b.1 then lieBracketPair (Y U a.1) (lieBasis N a.2) (lieBasis N b.2)
      else 0) = if a.1 = b.1 then ∑ A, Lib.Misc.kk a b A * Lib.Haar.xc Y (a.1, A) U else 0 :=
    fun U => Lib.Misc.ite_lbp_sum (Y U) a b
  change ∫ U, (0 : ℝ) * φ U ∂HS.haar ι N =
    ∫ U, (-(Lib.Haar.xc Y b U) * Lib.Haar.vD φ a U + Lib.Haar.xc Y a U * Lib.Haar.vD φ b U +
      (if a.1 = b.1 then lieBracketPair (Y U a.1) (lieBasis N a.2) (lieBasis N b.2) else 0) *
        φ U) ∂HS.haar ι N
  simp_rw [hite]
  simp only [zero_mul, integral_zero]
  have hd := dd_zero hφ a b
  have In : Integrable (fun U => -(Lib.Haar.xc Y b U * Lib.Haar.vD φ a U)) (HS.haar ι N) := (Iy b ca).neg
  split_ifs with h
  · simp only [if_pos h] at hd
    have e : ∀ U, -(Lib.Haar.xc Y b U) * Lib.Haar.vD φ a U + Lib.Haar.xc Y a U * Lib.Haar.vD φ b U +
        (∑ A, Lib.Misc.kk a b A * Lib.Haar.xc Y (a.1, A) U) * φ U =
        (-(Lib.Haar.xc Y b U * Lib.Haar.vD φ a U) + Lib.Haar.xc Y a U * Lib.Haar.vD φ b U) +
          ∑ A, Lib.Misc.kk a b A * (Lib.Haar.xc Y (a.1, A) U * φ U) := fun U => by
      rw [Finset.sum_mul]; simp only [mul_assoc, neg_mul]
    simp_rw [e]
    have I1 : Integrable (fun U => -(Lib.Haar.xc Y b U * Lib.Haar.vD φ a U) + Lib.Haar.xc Y a U * Lib.Haar.vD φ b U)
        (HS.haar ι N) := In.add (Iy a cb)
    rw [integral_add I1 (integrable_finsetSum _ fun A _ => (Iy _ cφ).const_mul _),
      integral_add In (Iy a cb), integral_neg,
      integral_finsetSum _ fun A _ => (Iy _ cφ).const_mul _]
    simp only [integral_const_mul]
    rw [W b (Lib.Haar.isSmooth_vD hφ a), W a (Lib.Haar.isSmooth_vD hφ b)]
    simp only [W _ hφ]
    have z : ∫ U, v U * (Lib.Haar.vD (Lib.Haar.vD φ b) a U - Lib.Haar.vD (Lib.Haar.vD φ a) b U +
        ∑ A, Lib.Misc.kk a b A * Lib.Haar.vD φ (a.1, A) U) ∂HS.haar ι N = 0 := by
      simp only [hd, mul_zero, integral_zero]
    have e2 : ∀ U, v U * (Lib.Haar.vD (Lib.Haar.vD φ b) a U - Lib.Haar.vD (Lib.Haar.vD φ a) b U +
        ∑ A, Lib.Misc.kk a b A * Lib.Haar.vD φ (a.1, A) U) =
        (v U * Lib.Haar.vD (Lib.Haar.vD φ b) a U - v U * Lib.Haar.vD (Lib.Haar.vD φ a) b U) +
          ∑ A, Lib.Misc.kk a b A * (v U * Lib.Haar.vD φ (a.1, A) U) := fun U => by
      rw [mul_add, mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun A _ => by ring
    simp_rw [e2] at z
    have Is : Integrable (fun U => v U * Lib.Haar.vD (Lib.Haar.vD φ b) a U - v U * Lib.Haar.vD (Lib.Haar.vD φ a) b U)
        (HS.haar ι N) := (Iv cba).sub (Iv cab)
    rw [integral_add Is
        (integrable_finsetSum _ fun A _ => (Iv (Lib.Haar.continuous_vD hφ _)).const_mul _),
      integral_sub (Iv cba) (Iv cab),
      integral_finsetSum _ fun A _ => (Iv (Lib.Haar.continuous_vD hφ _)).const_mul _] at z
    simp only [integral_const_mul] at z
    simp only [mul_neg, Finset.sum_neg_distrib]
    linarith
  · simp only [if_neg h, add_zero] at hd
    simp only [zero_mul, add_zero, neg_mul]
    rw [integral_add In (Iy a cb), integral_neg, W b (Lib.Haar.isSmooth_vD hφ a),
      W a (Lib.Haar.isSmooth_vD hφ b)]
    have z : ∫ U, (v U * Lib.Haar.vD (Lib.Haar.vD φ b) a U - v U * Lib.Haar.vD (Lib.Haar.vD φ a) b U) ∂HS.haar ι N = 0 := by
      simp only [← mul_sub, hd, mul_zero, integral_zero]
    rw [integral_sub (Iv cba) (Iv cab)] at z
    linarith

end YMFlow.M2.Proofs.HSSquare
