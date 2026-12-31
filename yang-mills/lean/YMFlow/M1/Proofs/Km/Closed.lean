module

public import YMFlow.M1.Proofs.Km.Legendre
public import YMFlow.M1.Defs.Aliases
public import YMFlow.M1.Defs.Fourier
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import YMFlow.M1.Defs.GaussStep
import YMFlow.Lib.Haar.Haar01
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Taylor.Taylor10
import YMFlow.Lib.Taylor.Taylor36
import YMFlow.Lib.Torus.Torus06
import YMFlow.Lib.Torus.Torus11
import YMFlow.Lib.Torus.Torus13

/-!
# The closed form `C_m = Π Ĝ_m Π` (helper of Km)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Km

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder

/-- `C_m = Π Ĝ_m Π` on `[-π,π]⁴ \ {0}`. -/
def ClosedBox {N : ℕ} {ε : ℝ} (K : Construction N ε) (m : ℕ) : Prop :=
  ∀ k ∈ kbox, k ≠ 0 →
    (Kseq K.params m).transInv k = piK k * Ghat K.b K.r m (realK k) * piK k

theorem closed_of_box {N : ℕ} {ε : ℝ} (K : Construction N ε) {m : ℕ} (h : ClosedBox K m) :
    ∀ k : Dir → ℝ, hsq k ≠ 0 →
      (Kseq K.params m).transInv k = piK k * Ghat K.b K.r m (realK k) * piK k := by
  intro k hk
  obtain ⟨n, hn⟩ := Lib.Misc.exists_reduce k
  have hk' : k = (k - Lib.Misc.shv n) + Lib.Misc.shv n := by simp
  set k' := k - Lib.Misc.shv n with hk'def
  have hs : hsq k' ≠ 0 := by
    have : hsq (k' + Lib.Misc.shv n) = hsq k' := Lib.Taylor.hsq_add_int k' n
    rw [← this, ← hk']; exact hk
  have hk0 : k' ≠ 0 := fun h0 => hs (by rw [h0]; exact Lib.Misc.hsq_zero)
  rw [hk', transInv_add_int, h k' hn hk0, show Lib.Misc.shv n = fun α => 2 * Real.pi * (n α : ℝ) from rfl,
    Lib.Taylor.piK_add_int, Lib.Torus.ghat_shift K.b_odd]

theorem hsq_alias_ne {k : Dir → ℝ} (hk : k ∈ kbox) (hk0 : k ≠ 0) {b : ℕ} (hb0 : b ≠ 0) (z : Pt ℤ) :
    hsq (fineMom b 1 k z) ≠ 0 := by
  intro h
  have h0 : hvec (fineMom b 1 k z) = 0 := by
    funext i
    have : Complex.normSq (hvec (fineMom b 1 k z) i) = 0 := by
      have hn : ∀ j ∈ Finset.univ, 0 ≤ Complex.normSq (hvec (fineMom b 1 k z) j) :=
        fun j _ => Complex.normSq_nonneg _
      exact (Finset.sum_eq_zero_iff_of_nonneg hn).1 h i (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.1 this
  have hb : hvec (((b : ℝ) ^ 1) • fineMom b 1 k z) = 0 := by
    funext i
    have h1 : Complex.exp (Complex.I * (fineMom b 1 k z i : ℂ)) = 1 := by
      have := congrFun h0 i
      simp only [hvec, Pi.zero_apply, sub_eq_zero] at this
      exact this
    simp only [hvec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero]
    have : Complex.I * (((b : ℝ) ^ 1 * fineMom b 1 k z i : ℝ) : ℂ) =
        (b : ℂ) * (Complex.I * (fineMom b 1 k z i : ℂ)) := by push_cast; ring
    rw [this, Complex.exp_nat_mul, h1, one_pow]
  have he : ((b : ℝ) ^ 1) • fineMom b 1 k z = k + Lib.Misc.shv z := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Lib.Misc.shv, fineMom, pow_one]
    have : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb0
    field_simp
  rw [he, show Lib.Misc.shv z = fun α => 2 * Real.pi * (z α : ℝ) from rfl, Lib.Taylor.hvec_add_int] at hb
  exact Lib.Misc.hvec_ne_zero hk hk0 hb

theorem piK_idem (k : Dir → ℝ) : piK k * piK k = piK k := Lib.Misc.piOf_idem _

/-- The consequence of `Proj` used in the sandwich. -/
def ProjAlias (b r : ℕ) : Prop :=
  ∀ (k : Dir → ℝ) (z : Pt ℤ), piK k * That b r 1 (realK (fineMom b 1 k z)) *
    piK (fineMom b 1 k z) = piK k * That b r 1 (realK (fineMom b 1 k z))

theorem projAlias_of {b r : ℕ} (hb0 : b ≠ 0) (hP : Symbols.Proj b r 1) : ProjAlias b r := by
  intro k z
  have h := hP (fineMom b 1 k z)
  have he : ((b : ℝ) ^ 1) • fineMom b 1 k z = k + Lib.Misc.shv z := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Lib.Misc.shv, fineMom, pow_one]
    have : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb0
    field_simp
  rw [he, show Lib.Misc.shv z = fun α => 2 * Real.pi * (z α : ℝ) from rfl, Lib.Taylor.piK_add_int] at h
  exact h

theorem sandwich {b r : ℕ} (hP : ProjAlias b r) (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) (k : Dir → ℝ) :
    piK k * conjSymbol b r 1 (fun u => piK u * Y u * piK u) k * piK k =
      piK k * conjSymbol b r 1 Y k * piK k := by
  unfold conjSymbol
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum,
    Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  set T := That b r 1 (realK (fineMom b 1 k z))
  set κ := fineMom b 1 k z
  have hA := hP k z
  have hB : piK κ * Tᴴ * piK k = Tᴴ * piK k := by
    have := congrArg Matrix.conjTranspose hA
    simpa only [conjTranspose_mul, Lib.Misc.piK_herm, Matrix.mul_assoc] using this
  calc piK k * (T * (piK κ * Y κ * piK κ) * Tᴴ) * piK k
      = (piK k * T * piK κ) * Y κ * (piK κ * Tᴴ * piK k) := by simp only [Matrix.mul_assoc]
    _ = (piK k * T) * Y κ * (Tᴴ * piK k) := by rw [hA, hB]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem closedBox_zero {N : ℕ} {ε : ℝ} (K : Construction N ε) (hL : Legendre.Stmt)
    (hF : Fluctuation.Stmt N ε K) : ClosedBox K 0 := by
  intro k hk hk0
  obtain ⟨-, h2, h3, -⟩ := legAt_all K hL hF 0 hk hk0
  have hv : hvec k ≠ 0 := Lib.Misc.hvec_ne_zero hk hk0
  have hs : (hsq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Lib.Misc.hsq_pos_of_ne hv).ne'
  have e1 : (Kseq K.params 0).transInv k * piK k = (Kseq K.params 0).transInv k :=
    Lib.Misc.Y_mul_pi h2
  have e2 : (Kseq K.params 0).transInv k * ((hsq k : ℂ) • piK k) = piK k := by
    have := h3
    rw [show (Kseq K.params 0).symbolK k = symbolK0 k from Lib.Torus.symbolK_curl k, Lib.Torus.symbolK0_eq hv] at this
    exact this
  rw [Matrix.mul_smul, e1] at e2
  rw [Lib.Torus.ghat_zero, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, piK_idem]
  rw [← e2, smul_smul, inv_mul_cancel₀ hs, one_smul]

theorem closedBox_succ {N : ℕ} {ε : ℝ} (K : Construction N ε) (hS : Symbols.Stmt N ε K)
    (hF : Fluctuation.Stmt N ε K) (m : ℕ) (ih : ClosedBox K m) : ClosedBox K (m + 1) := by
  intro k hk hk0
  have hb0 : K.b ≠ 0 := by have := K.three_le_b; omega
  obtain ⟨c0, C0, hc0, hC0, hj⟩ := hS
  have hPA : ProjAlias K.b K.r := projAlias_of hb0 (hj 1).2.2.2.1
  rw [covstep_all K hF m k hk hk0]
  have hX : conjSymbol K.b K.r 1 (Kseq K.params m).transInv k =
      conjSymbol K.b K.r 1 (fun u => piK u * Ghat K.b K.r m (realK u) * piK u) k :=
    Lib.Haar.conjSymbol_congr _ _ _ _ _ _ fun z _ => closed_of_box K ih _ (hsq_alias_ne hk hk0 hb0 z)
  rw [hX, show Ghat K.b K.r (m + 1) (realK k) =
    1 + conjSymbol K.b K.r 1 (fun u => Ghat K.b K.r m (realK u)) k from Lib.Torus.ghat_succ K.b_odd _ _ _]
  rw [Matrix.mul_add, Matrix.add_mul, sandwich hPA (fun u => Ghat K.b K.r m (realK u)) k,
    ← Matrix.add_mul, ← Matrix.mul_add]

theorem closed_all {N : ℕ} {ε : ℝ} (K : Construction N ε) (hL : Legendre.Stmt)
    (hS : Symbols.Stmt N ε K) (hF : Fluctuation.Stmt N ε K) (m : ℕ) :
    ∀ k : Dir → ℝ, hsq k ≠ 0 →
      (Kseq K.params m).transInv k = piK k * Ghat K.b K.r m (realK k) * piK k := by
  refine closed_of_box K ?_
  induction m with
  | zero => exact closedBox_zero K hL hF
  | succ m ih => exact closedBox_succ K hS hF m ih

end YMFlow.M1.Km
