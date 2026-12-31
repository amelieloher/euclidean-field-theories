module

public import YMFlow.M1.Proofs.Analytic.Cov
public import YMFlow.M1.Proofs.Analytic.Kcheck
public import YMFlow.M1.Proofs.Analytic.Periodic
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Taylor.Taylor10
import YMFlow.Lib.Torus.Torus06

/-!
# Part (o) of Statement 4.11 (helper of Analytic)

note:858: real `k ∈ [-π,π]⁴ \ {0}` lie in `𝒟_m`; `Ĝ_m(k)` is positive definite (from `c|h|⁻² ≤ Ĝ_m`,
Statement 4.10), it is the alias sum of (e.conj) (Statement 4.5), (e.kcheck) holds, the kernel of
`Ĝ_m` is `G_m`, and `𝒟_m`, `Ĝ_m` are `2π`-periodic.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ComplexOrder MatrixOrder

namespace YMFlow.M1.Analytic

open YMFlow

/-- `D_z(k) ≠ 0` at real `k ∈ [-π,π]⁴ \ {0}`, for every `z ∈ ℤ⁴`. -/
theorem Dz_real_ne {b : ℕ} (hb0 : b ≠ 0) (m : ℕ) {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0)
    (z : Pt ℤ) : Dz b m z (realK k) ≠ 0 := by
  rw [Lib.Torus.dz_eq, Ne, Complex.ofReal_eq_zero]
  intro h
  have h0 : hvec (fineMom b m k z) = 0 := by
    funext i
    have : Complex.normSq (hvec (fineMom b m k z) i) = 0 := by
      have hn : ∀ j ∈ Finset.univ, 0 ≤ Complex.normSq (hvec (fineMom b m k z) j) :=
        fun j _ => Complex.normSq_nonneg _
      exact (Finset.sum_eq_zero_iff_of_nonneg hn).1 h i (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.1 this
  have hb : hvec (((b ^ m : ℕ) : ℝ) • fineMom b m k z) = 0 := by
    funext i
    have h1 : Complex.exp (Complex.I * (fineMom b m k z i : ℂ)) = 1 := by
      have := congrFun h0 i
      simp only [hvec, Pi.zero_apply, sub_eq_zero] at this
      exact this
    simp only [hvec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero]
    have : Complex.I * ((((b ^ m : ℕ) : ℝ) * fineMom b m k z i : ℝ) : ℂ) =
        ((b ^ m : ℕ) : ℂ) * (Complex.I * (fineMom b m k z i : ℂ)) := by push_cast; ring
    rw [this, Complex.exp_nat_mul, h1, one_pow]
  have he : ((b ^ m : ℕ) : ℝ) • fineMom b m k z = k + fun α => 2 * Real.pi * (z α : ℝ) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, fineMom]
    have : ((b ^ m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hb0)
    field_simp
  rw [he, Lib.Taylor.hvec_add_int] at hb
  exact Lib.Misc.hvec_ne_zero hk hk0 hb

/-- Part (o) of Statement 4.11 at the scale `m`. -/
theorem partO {N : ℕ} {ε : ℝ} (K : Construction N ε) (hS : Symbols.Stmt N ε K)
    (hK : Km.Stmt N ε K) (m : ℕ) : _root_.YMFlow.Analytic.PartO K.params m := by
  have hb : Odd K.b := K.b_odd
  have hb0 : K.b ≠ 0 := by rintro h; rw [h] at hb; simp at hb
  obtain ⟨cS, CS, -, -, hj⟩ := hS
  have hconj : ∀ j, Symbols.Conj K.b K.r j CS := fun j => (hj j).2.2.1
  obtain ⟨-, c, C, hc, -, hall⟩ := hK
  obtain ⟨-, -, hsym, hG⟩ := hall m
  obtain ⟨hint, hcov⟩ := covKernel_ghat hb hconj m
  refine ⟨fun k hk hk0 => ?_, hint, hcov, fun α k => ?_, fun α k _ => ?_⟩
  · have hv := Lib.Misc.hvec_ne_zero hk hk0
    have hs := Lib.Misc.hsq_pos_of_ne hv
    obtain ⟨hT, hG1, -, -⟩ := hG k hs.ne'
    obtain ⟨hK1, hK2, -⟩ := hsym k hk0
    -- positive definiteness
    have hPD : (Ghat K.b K.r m (realK k)).PosDef := by
      have hd := Matrix.le_iff.1 hG1
      have e : Ghat K.b K.r m (realK k) = (Ghat K.b K.r m (realK k) -
          (c : ℂ) • (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ))) +
          (c : ℂ) • (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) := by abel
      rw [e]
      refine Matrix.PosDef.posSemidef_add hd ?_
      rw [smul_smul]
      refine Matrix.PosDef.one.smul ?_
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
      exact Complex.zero_lt_real.2 (mul_pos hc (inv_pos.2 hs))
    refine ⟨fun z _ => Dz_real_ne hb0 m hk hk0 z, hPD, ?_, Lib.Torus.ghat_eq_conj hb K.r m k⟩
    -- (e.kcheck)
    obtain ⟨hKH, hKh, -, hu⟩ := kh_facts hv hc hK1 hK2
    have hX := Xmat_eq hv hKH hKh hu hT hPD
    have hdiag := (Lib.Torus.ghat_isDiag K.b K.r m k).diagonal_diag
    have hg : ∀ i, (Ghat K.b K.r m (realK k)).diag i ≠ 0 := fun i => hPD.diag_pos.ne'
    show checkMat ((Kseq K.params m).symbolK k) (realK k) =
      kcheckRHS (Ghat K.b K.r m (realK k)) (hcheck (realK k))
    rw [← hX]
    conv_lhs => rw [← hdiag]
    conv_rhs => rw [← hdiag]
    exact checkMat_Xmat k hg
  · rw [shift2pi_eq]
    exact (InDm_shiftC hb m k _).symm
  · rw [shift2pi_eq]
    exact Ghat_shiftC hb K.r m k _

end YMFlow.M1.Analytic
