module

public import YMFlow.M2.Proofs.ScalingAll.SymB
public import YMFlow.M2.Proofs.ScalingAll.KernG
public import Mathlib.Analysis.Matrix.Order
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc11

/-!
# The symbols of the forms of l.km

For `K` with `KmAll.Body`: `K̂` is Hermitian with `K̂h = 0` (from `cK̂₀ ≤ K̂ ≤ CK̂₀`), so `K̂ = ΠK̂Π`;
`Ĝ` and `C_K` are Hermitian, `C_Kᴴ K̂ C_K = C_K` and `K̂ C_K K̂ = K̂` on `[-π,π]⁴ \ {0}`.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder MatrixOrder

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow Matrix

theorem symbolK0_mulVec_hvec (q : Dir → ℝ) : symbolK0 q *ᵥ hvec q = 0 := by
  unfold symbolK0
  rw [sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul, Lib.Misc.hsq_dot, sub_self]

/-- `Y = ΠYΠ` for a Hermitian `Y` with `Yh = 0`. -/
theorem proj_of_herm {Y : Matrix Dir Dir ℂ} {q : Dir → ℝ} (hH : Yᴴ = Y) (h1 : Y *ᵥ hvec q = 0) :
    Y = piK q * Y * piK q := by
  have h2 : star (hvec q) ᵥ* Y = 0 := by
    have := congrArg star h1
    rw [star_mulVec, hH, star_zero] at this
    exact this
  have hr : Y * projOf (hvec q) = 0 := by
    unfold projOf; rw [Matrix.mul_smul, mul_vecMulVec, h1, zero_vecMulVec, smul_zero]
  have hl : projOf (hvec q) * Y = 0 := by
    unfold projOf; rw [Matrix.smul_mul, vecMulVec_mul, h2, vecMulVec_zero, smul_zero]
  unfold piK piOf
  rw [Matrix.sub_mul, Matrix.one_mul, hl, sub_zero, Matrix.mul_sub, Matrix.mul_one, hr, sub_zero]

theorem piK_idem {q : Dir → ℝ} (hq : hvec q ≠ 0) : piK q * piK q = piK q := by
  unfold piK piOf
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Lib.Misc.proj_mul_proj hq, sub_self, sub_zero]

section Body

variable {c ν C : ℝ} {K : Kern} {G : (Dir → ℝ) → Matrix Dir Dir ℂ}

theorem body_herm (hB : M2.KmAll.Body c ν C K G) (q : Dir → ℝ) : (K.symbolK q)ᴴ = K.symbolK q :=
  symbol_herm hB.2.1.2.1 hB.2.1.1 q

theorem body_hvec (hB : M2.KmAll.Body c ν C K G) (q : Dir → ℝ) : K.symbolK q *ᵥ hvec q = 0 := by
  have h1 : (K.symbolK q - (c : ℂ) • symbolK0 q).PosSemidef := (hB.2.2.2.1 q).1
  have h2 : ((C : ℂ) • symbolK0 q - K.symbolK q).PosSemidef := (hB.2.2.2.1 q).2.1
  have e1 : (K.symbolK q - (c : ℂ) • symbolK0 q) *ᵥ hvec q = K.symbolK q *ᵥ hvec q := by
    rw [sub_mulVec, smul_mulVec, symbolK0_mulVec_hvec, smul_zero, sub_zero]
  have e2 : ((C : ℂ) • symbolK0 q - K.symbolK q) *ᵥ hvec q = -(K.symbolK q *ᵥ hvec q) := by
    rw [sub_mulVec, smul_mulVec, symbolK0_mulVec_hvec, smul_zero, zero_sub]
  have n1 := h1.dotProduct_mulVec_nonneg (hvec q)
  have n2 := h2.dotProduct_mulVec_nonneg (hvec q)
  rw [e1] at n1
  rw [e2, dotProduct_neg] at n2
  have h0 : star (hvec q) ⬝ᵥ (K.symbolK q - (c : ℂ) • symbolK0 q) *ᵥ hvec q = 0 := by
    rw [e1]; exact le_antisymm (neg_nonneg.1 n2) n1
  rw [← e1]
  exact (h1.dotProduct_mulVec_zero_iff (hvec q)).1 h0

theorem body_proj (hB : M2.KmAll.Body c ν C K G) (q : Dir → ℝ) :
    K.symbolK q = piK q * K.symbolK q * piK q :=
  proj_of_herm (body_herm hB q) (body_hvec hB q)

theorem body_G_herm (hB : M2.KmAll.Body c ν C K G) {q : Dir → ℝ} (hq : hsq q ≠ 0) : (G q)ᴴ = G q := by
  have h1 : (G q - (c : ℂ) • (((hsq q : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ))).PosSemidef := (hB.1 q hq).2.1
  have hX : ((c : ℂ) • (((hsq q : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)))ᴴ =
      (c : ℂ) • (((hsq q : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) := by
    rw [conjTranspose_smul, conjTranspose_smul, conjTranspose_one, Complex.star_def,
      map_inv₀, Complex.conj_ofReal, Complex.conj_ofReal]
  have h2 := h1.isHermitian
  unfold IsHermitian at h2
  rw [conjTranspose_sub, hX] at h2
  exact sub_left_inj.1 h2

theorem body_C_herm (hB : M2.KmAll.Body c ν C K G) {q : Dir → ℝ} (hq : hsq q ≠ 0) :
    (K.transInv q)ᴴ = K.transInv q := by
  rw [(hB.1 q hq).1, conjTranspose_mul, conjTranspose_mul, Lib.Misc.piK_herm, body_G_herm hB hq,
    Matrix.mul_assoc]

theorem body_piK_C (hB : M2.KmAll.Body c ν C K G) {q : Dir → ℝ} (hq : hsq q ≠ 0) :
    piK q * K.transInv q = K.transInv q := by
  have hv : hvec q ≠ 0 := fun h0 => hq (by unfold hsq; simp [h0])
  rw [(hB.1 q hq).1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, piK_idem hv]

/-- `C_Kᴴ K̂ C_K = C_K` on `[-π,π]⁴ \ {0}`. -/
theorem body_CKC (hB : M2.KmAll.Body c ν C K G) {q : Dir → ℝ} (hq : q ∈ kbox) (h0 : q ≠ 0) :
    (K.transInv q)ᴴ * K.symbolK q * K.transInv q = K.transInv q := by
  have hs : hsq q ≠ 0 := (Lib.Misc.hsq_pos hq h0).ne'
  rw [body_C_herm hB hs, (hB.2.2.2.2.2.2.2.2.2 q hq h0).2.1, body_piK_C hB hs]

/-- `K̂ C_K K̂ = K̂` on `[-π,π]⁴ \ {0}`. -/
theorem body_KCK (hB : M2.KmAll.Body c ν C K G) {q : Dir → ℝ} (hq : q ∈ kbox) (h0 : q ≠ 0) :
    K.symbolK q * K.transInv q * K.symbolK q = K.symbolK q := by
  have hs : hsq q ≠ 0 := (Lib.Misc.hsq_pos hq h0).ne'
  have hv : hvec q ≠ 0 := fun h0' => hs (by unfold hsq; simp [h0'])
  rw [(hB.2.2.2.2.2.2.2.2.2 q hq h0).2.2]
  conv_rhs => rw [body_proj hB q]
  conv_lhs => rw [body_proj hB q]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, piK_idem hv]

end Body

end YMFlow.M2.Proofs.ScalingAll
