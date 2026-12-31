module

public import Phi44.Defs.S8b.BareDerivative
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!
The denominator in line 2187 is positive for the reference covariance.
The proof uses translations and the derivative of the precision matrix.
It also applies to the even block widths quantified by FlowBareDerivative.
-/

open Filter MeasureTheory Matrix Finset
open scoped Matrix Topology

namespace Phi44.Proofs

private theorem scaleAdd {s N : ℕ} [NeZero s] [NeZero N] (u v : TorusSite N) :
    scaleSite s (u + v) = scaleSite s u + scaleSite s v := by
  funext k
  have hh : ((u k + v k).val : ZMod N) = (((u k).val + (v k).val : ℕ) : ZMod N) := by
    rw [ZMod.natCast_zmod_val, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub
    ((u k + v k).val : ℤ) (((u k).val + (v k).val : ℕ) : ℤ) N).mp
    (by simpa only [Int.cast_natCast] using hh)
  have he : (((u k).val + (v k).val : ℕ) : ℤ) = ((u k + v k).val : ℤ) + (N : ℤ) * l := by
    linarith only [hl]
  have hc := congrArg (fun z : ℤ => ((z * (s : ℤ) : ℤ) : ZMod (s * N))) he
  simp only [add_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hc
  have hz : (N : ZMod (s * N)) * (l : ZMod (s * N)) * (s : ZMod (s * N)) = 0 := by
    rw [show (N : ZMod (s * N)) * (l : ZMod (s * N)) * (s : ZMod (s * N)) =
      (((s * N : ℕ) : ZMod (s * N))) * (l : ZMod (s * N)) by push_cast; ring,
      ZMod.natCast_self, zero_mul]
  rw [hz, add_zero] at hc
  simp only [scaleSite, Pi.add_apply, Nat.cast_mul]
  simpa only [Nat.cast_add, add_mul, Pi.add_apply] using hc.symm

private theorem block_translate {s N : ℕ} [NeZero s] [NeZero N] (a : TorusSite N) :
    (blockAvg s N).submatrix (Equiv.addRight a) (Equiv.addRight (scaleSite s a)) = blockAvg s N := by
  ext x y
  have hx : inBlock s (x + a) (y + scaleSite s a) ↔ inBlock s x y := by
    simp only [inBlock, torusDistInf, scaleAdd, Pi.add_apply, cdist, add_sub_add_right_eq_sub]
  simp only [Matrix.submatrix_apply, Equiv.coe_addRight, blockAvg, Matrix.of_apply, hx]

private theorem lap_translate (N : ℕ) [NeZero N] (a : TorusSite N) :
    (laplacian N).submatrix (Equiv.addRight a) (Equiv.addRight a) = laplacian N := by
  ext x y
  have hp (k : Fin 4) : y + a = x + a + unitSite k ↔ y = x + unitSite k := by
    rw [add_right_comm x a, add_left_inj]
  have hm (k : Fin 4) : y + a = x + a - unitSite k ↔ y = x - unitSite k := by
    rw [add_sub_right_comm, add_left_inj]
  simp only [Matrix.submatrix_apply, Equiv.coe_addRight, laplacian, Matrix.of_apply,
    hp, hm, add_left_inj]

private theorem precision_translate (b m N : ℕ) [NeZero b] [NeZero N] (ν t : ℝ) (a : TorusSite N) :
    ((refCov b m N ν t)⁻¹).submatrix (Equiv.addRight a) (Equiv.addRight a) =
      (refCov b m N ν t)⁻¹ := by
  let e := Equiv.addRight a
  let f := Equiv.addRight (scaleSite (b ^ m) a)
  have hL : (laplacian (b ^ m * N)).submatrix f f = laplacian (b ^ m * N) := lap_translate _ _
  have hB : (smoothing (b ^ m * N)).submatrix f f = smoothing (b ^ m * N) := by
    change (1 : Matrix _ _ ℝ).submatrix f f + (64 : ℝ)⁻¹ • (laplacian _).submatrix f f = _
    rw [submatrix_one_equiv, hL, smoothing]
  have hE : (refEnergy b m N ν t).submatrix f f = refEnergy b m N ν t := by
    change ν • ((-laplacian (b ^ m * N)) * (smoothing (b ^ m * N))⁻¹).submatrix f f +
      (t / ((b : ℝ) ^ m) ^ 2) • (1 : Matrix _ _ ℝ).submatrix f f = _
    rw [← submatrix_mul_equiv _ _ f f f, ← inv_submatrix_equiv, hB, submatrix_one_equiv]
    have hn : (-laplacian (b ^ m * N)).submatrix f f = -laplacian (b ^ m * N) :=
      congrArg Neg.neg hL
    rw [hn, refEnergy]
  have hT : (blockAvg (b ^ m) N).submatrix e f = blockAvg (b ^ m) N := block_translate a
  have hTt : (blockAvg (b ^ m) N)ᵀ.submatrix f e = (blockAvg (b ^ m) N)ᵀ := by
    rw [← transpose_submatrix, hT]
  have hC : (refCov b m N ν t).submatrix e e = refCov b m N ν t := by
    change (blockAvg (b ^ m) N * (refEnergy b m N ν t)⁻¹ * (blockAvg (b ^ m) N)ᵀ).submatrix e e +
      tau b m • (1 : Matrix _ _ ℝ).submatrix e e = _
    rw [submatrix_one_equiv, ← submatrix_mul_equiv _ _ e f e, ← submatrix_mul_equiv _ _ e f f,
      hT, hTt, ← inv_submatrix_equiv, hE, refCov]
  change ((refCov b m N ν t)⁻¹).submatrix e e = _
  rw [← inv_submatrix_equiv, hC]

private theorem matrix_deriv_mul {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {A : ℝ → Matrix I J ℝ} {B : ℝ → Matrix J K ℝ}
    {t : ℝ} {D : Matrix I J ℝ} {E : Matrix J K ℝ}
    (hA : ∀ i j, HasDerivAt (fun z => A z i j) (D i j) t)
    (hB : ∀ j k, HasDerivAt (fun z => B z j k) (E j k) t) (i : I) (k : K) :
    HasDerivAt (fun z => (A z * B z) i k) ((D * B t + A t * E) i k) t := by
  simpa only [Matrix.mul_apply, Matrix.add_apply, ← sum_add_distrib, Pi.mul_apply] using
    (HasDerivAt.fun_sum (u := (univ : Finset J)) (fun j _ => (hA i j).mul (hB j k)))

private theorem matrix_deriv_inv {I : Type*} [Fintype I] [DecidableEq I]
    {A : ℝ → Matrix I I ℝ} {D : Matrix I I ℝ} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun z => A z i j) (D i j) t)
    (hunit : ∀ᶠ z in 𝓝 t, IsUnit (A z).det) (i j : I) :
    HasDerivAt (fun z => (A z)⁻¹ i j) ((-(A t)⁻¹ * D * (A t)⁻¹) i j) t := by
  have hd (i j : I) : DifferentiableAt ℝ (fun z => (A z)⁻¹ i j) t := by
    have det_diff (M : ℝ → Matrix I I ℝ)
        (hM : ∀ i j, DifferentiableAt ℝ (fun z => M z i j) t) :
        DifferentiableAt ℝ (fun z => (M z).det) t := by
      simp only [Matrix.det_apply']
      apply DifferentiableAt.fun_sum
      intro σ _
      refine (differentiableAt_const (c := (Equiv.Perm.sign σ : ℝ))).mul ?_
      apply DifferentiableAt.fun_finsetProd
      intro k _
      exact hM (σ k) k
    have ha := det_diff A (fun i j => (hA i j).differentiableAt)
    have hdet (i : I) (a : I → ℝ) :
        DifferentiableAt ℝ (fun z => ((A z).updateRow i a).det) t := by
      apply det_diff
      intro k l
      by_cases hk : k = i
      · simpa only [Matrix.updateRow_apply, hk, ite_true] using
          (differentiableAt_const (c := a l) (x := t))
      · simpa only [Matrix.updateRow_apply, hk, ite_false] using (hA k l).differentiableAt
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
    exact (ha.inv (isUnit_iff_ne_zero.mp hunit.self_of_nhds)).mul (hdet _ _)
  let B : Matrix I I ℝ := Matrix.of fun i j => deriv (fun z => (A z)⁻¹ i j) t
  have hB (i j : I) : HasDerivAt (fun z => (A z)⁻¹ i j) (B i j) t := (hd i j).hasDerivAt
  have hsum : B * A t + (A t)⁻¹ * D = 0 := by
    ext i j
    have hz : HasDerivAt (fun z => ((A z)⁻¹ * A z) i j) 0 t := by
      apply (hasDerivAt_const t ((1 : Matrix I I ℝ) i j)).congr_of_eventuallyEq
      filter_upwards [hunit] with z hz
      rw [nonsing_inv_mul _ hz]
    exact (matrix_deriv_mul hB hA i j).unique hz
  have he : B = -(A t)⁻¹ * D * (A t)⁻¹ := by
    have h := congrArg (fun M => M * (A t)⁻¹) (eq_neg_of_add_eq_zero_left hsum)
    simpa only [mul_assoc, mul_nonsing_inv _ hunit.self_of_nhds, mul_one, neg_mul] using h
  rw [← he]
  exact hB i j

/-- The constant-mode precision has a strictly positive mass derivative,
including for the even block widths in the background statement. -/
public theorem flowDiff_refInvDerivT_total_pos (b m N : ℕ) [NeZero b] [NeZero N]
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    0 < matrixTotal (refInvDerivT b m N ν t) := by
  let I := TorusSite N
  let J := TorusSite (b ^ m * N)
  let A (z : ℝ) : Matrix J J ℝ := refEnergy b m N ν z
  let C (z : ℝ) : Matrix I I ℝ := refCov b m N ν z
  let T : Matrix I J ℝ := blockAvg (b ^ m) N
  let a : ℝ := (((b : ℝ) ^ m) ^ 2)⁻¹
  have ha : 0 < a := by
    have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
    unfold a
    positivity
  have hpos (z : ℝ) (hz : 0 < z) : (A z).PosDef ∧ (C z).PosDef :=
    (referenceMatricesPosDef N).2 b m ν z hν hz
  have hAu : ∀ᶠ z in 𝓝 t, IsUnit (A z).det :=
    (eventually_gt_nhds ht).mono fun z hz => isUnit_iff_ne_zero.mpr (hpos z hz).1.det_pos.ne'
  have hCu : ∀ᶠ z in 𝓝 t, IsUnit (C z).det :=
    (eventually_gt_nhds ht).mono fun z hz => isUnit_iff_ne_zero.mpr (hpos z hz).2.det_pos.ne'
  have hA (i j : J) : HasDerivAt (fun z => A z i j) ((a • (1 : Matrix J J ℝ)) i j) t := by
    unfold A refEnergy
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    simpa only [a, one_div, id_eq] using (((hasDerivAt_id t).div_const (((b : ℝ) ^ m) ^ 2)).mul_const
      ((1 : Matrix J J ℝ) i j)).const_add (ν * (-laplacian (b ^ m * N) * (smoothing (b ^ m * N))⁻¹) i j)
  let D := -(A t)⁻¹ * (a • (1 : Matrix J J ℝ)) * (A t)⁻¹
  have hAi (i j : J) : HasDerivAt (fun z => (A z)⁻¹ i j) (D i j) t :=
    matrix_deriv_inv hA hAu i j
  have hTC (i : I) (j : J) : HasDerivAt (fun z => (T * (A z)⁻¹) i j) ((T * D) i j) t := by
    simpa only [Matrix.zero_mul, zero_add] using
      matrix_deriv_mul (A := fun _ => T) (D := 0) (fun i j => hasDerivAt_const t (T i j)) hAi i j
  have hC (i j : I) : HasDerivAt (fun z => C z i j) ((T * D * Tᵀ) i j) t := by
    have h := matrix_deriv_mul (B := fun _ => Tᵀ) (E := 0) hTC
      (fun i j => hasDerivAt_const t (Tᵀ i j)) i j
    simpa only [C, refCov, Matrix.add_apply, Matrix.mul_zero, Matrix.zero_apply, add_zero] using
      (h.add_const ((tau b m • (1 : Matrix I I ℝ)) i j))
  let W := (A t)⁻¹ * Tᵀ * (C t)⁻¹
  have hAs : ((A t)⁻¹)ᵀ = (A t)⁻¹ := (hpos t ht).1.inv.isHermitian.isSymm.eq
  have hCs : ((C t)⁻¹)ᵀ = (C t)⁻¹ := (hpos t ht).2.inv.isHermitian.isSymm.eq
  have he : refInvDerivT b m N ν t = a • (Wᵀ * W) := by
    have hl : refInvDerivT b m N ν t = -(C t)⁻¹ * (T * D * Tᵀ) * (C t)⁻¹ := by
      ext i j
      exact (matrix_deriv_inv hC hCu i j).deriv
    rw [hl]
    unfold D W
    simp only [Matrix.transpose_mul, transpose_transpose, hAs, hCs, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  let w : I → ℝ := (C t)⁻¹ *ᵥ 1
  have hw : C t *ᵥ w = 1 := by
    unfold w
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hCu.self_of_nhds, Matrix.one_mulVec]
  have hT : Tᵀ *ᵥ (1 : I → ℝ) ≠ 0 := by
    have hs : (0 : ℝ) < (b ^ m : ℕ) := by exact_mod_cast (pow_pos (NeZero.pos b) m)
    have h00 : 0 < T (0 : I) (0 : J) := by
      have hb₀ : inBlock (b ^ m) (0 : I) (0 : J) := by
        have hscale : scaleSite (b ^ m) (0 : I) = (0 : J) := by
          funext i
          change ((ZMod.val (0 : ZMod N) * b ^ m : ℕ) : ZMod (b ^ m * N)) = 0
          simp
        simpa [inBlock, hscale, torusDistInf, cdist, Pi.zero_apply,
          Finset.sup_const Finset.univ_nonempty] using div_pos hs (by norm_num : (0 : ℝ) < 2)
      unfold T
      rw [blockAvg, Matrix.of_apply, ite_eq_left hb₀]
      exact inv_pos.mpr (pow_pos hs _)
    intro h
    have hh := congrFun h (0 : J)
    change (∑ i : I, T i (0 : J) * (1 : ℝ)) = 0 at hh
    simp only [mul_one] at hh
    have hb (i : I) : 0 ≤ T i (0 : J) := by
      unfold T blockAvg
      simp only [Matrix.of_apply]
      split <;> positivity
    exact h00.not_ge ((single_le_sum (f := fun i => T i (0 : J)) (fun i _ => hb i)
      (mem_univ 0)).trans_eq hh)
  have hW : W *ᵥ (1 : I → ℝ) ≠ 0 := by
    intro hz
    have h₁ : (A t)⁻¹ *ᵥ (Tᵀ *ᵥ w) = 0 := by
      simpa only [W, w, Matrix.mulVec_mulVec, mul_assoc] using (show ((A t)⁻¹ * (Tᵀ * (C t)⁻¹)) *ᵥ 1 = 0 by
        rw [← Matrix.mul_assoc]; exact hz)
    have h₂ : Tᵀ *ᵥ w = 0 := by
      have h := congrArg (A t).mulVec h₁
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hAu.self_of_nhds, Matrix.one_mul, Matrix.mulVec_zero] at h
      exact h
    have h₃ : (1 : I → ℝ) = tau b m • w := by
      rw [← hw]
      change (T * (A t)⁻¹ * Tᵀ + tau b m • 1) *ᵥ w = _
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, h₂, Matrix.mulVec_zero,
        zero_add, Matrix.smul_mulVec, Matrix.one_mulVec]
    apply hT
    rw [h₃, Matrix.mulVec_smul, h₂, smul_zero]
  let F := refInvDerivT b m N ν t
  have hF (v x y : I) : F (x + v) (y + v) = F x y := by
    simp only [F, refInvDerivT, Matrix.of_apply]
    congr 1
    funext z
    exact congrFun (congrFun (precision_translate b m N ν z v) x) y
  have hrow (x : I) : (F *ᵥ 1) x = matrixTotal F := by
    change (∑ y : I, F x y * (1 : ℝ)) = ∑ y, F 0 y
    simp only [mul_one]
    rw [← Equiv.sum_comp (Equiv.addRight x) (fun y => F x y)]
    exact sum_congr rfl fun y _ => by simpa only [zero_add, Equiv.coe_addRight] using hF x 0 y
  have hquad : 0 < (1 : I → ℝ) ⬝ᵥ (F *ᵥ 1) := by
    have hS : 0 < (W *ᵥ (1 : I → ℝ)) ⬝ᵥ (W *ᵥ (1 : I → ℝ)) := by
      simpa only [star_trivial] using dotProduct_self_star_pos_iff.mpr hW
    change 0 < (1 : I → ℝ) ⬝ᵥ (refInvDerivT b m N ν t *ᵥ 1)
    rw [he, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_transpose_mulVec]
    exact mul_pos ha hS
  have hx : (1 : I → ℝ) ⬝ᵥ (F *ᵥ 1) = (Fintype.card I : ℝ) * matrixTotal F := by
    simp only [dotProduct, Pi.one_apply, one_mul, hrow, sum_const, card_univ, nsmul_eq_mul]
  rw [hx] at hquad
  exact pos_of_mul_pos_right hquad (Nat.cast_nonneg _)

end Phi44.Proofs
