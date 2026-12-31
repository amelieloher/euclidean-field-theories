module

public import YMFlow.M2.Proofs.TreePolyN.Theta
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.UnitaryGroup
public import YMFlow.Defs.Group
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import YMFlow.M1.Statements.Facts
public import Mathlib.Algebra.Order.Chebyshev
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.SUChart.SUChart02
import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.Taylor.Taylor03
import YMFlow.Lib.Taylor.Taylor13

/-!
# TreePolyN: the logarithm on the links of the cube (12:53, 12:89)

For `0 < s ≤ c/(R r₀)` and `e` in the cube, `σ = Σ_{loop} |s A| ≤ 17 K₀ c` is small, hence
`‖(g_V V)_e - 1‖ ≤ e^σ - 1 < N⁻²` (`hol_log`): the logarithm series converges absolutely (geometric
majorant) and `exp(log V) = V` (M1 `SU/Log.lean` `log_of_small`, copied, with the diagonalisation of
M1 `F2_6/Diag.lean`, copied).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TreePolyN

open YMFlow Finset
open scoped Matrix.Norms.Frobenius

variable {N : ℕ}

/-- The constant `c(N)` of (ii) and (iii). -/
def cst (N : ℕ) : ℝ := 1 / (100 * (K0 N + 1) * (N : ℝ) ^ 2)

theorem cst_pos (hN : 2 ≤ N) : 0 < cst N := by
  have := K0_nonneg (N := N)
  have h : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold cst
  positivity

theorem cst_le_one (hN : 2 ≤ N) : cst N ≤ 1 := by
  have := K0_nonneg (N := N)
  have h : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  unfold cst
  rw [div_le_one (by positivity)]
  nlinarith

/-- `K₀ c ≤ 1/(100 N²)`. -/
theorem K0_cst (hN : 2 ≤ N) : K0 N * cst N ≤ 1 / (100 * (N : ℝ) ^ 2) := by
  have := K0_nonneg (N := N)
  have h : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold cst
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (N : ℝ)]

theorem logSummable_of {V : Lib.SUChart.Mat N} (h : ‖V - 1‖ ≤ 1 / 2) : LogSeriesSummable V := by
  unfold LogSeriesSummable
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left (1 / 2))
  refine (norm_smul_le _ _).trans ?_
  have h1 : ‖(-1 : ℂ) ^ k / ((k : ℂ) + 1)‖ ≤ 1 := by
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow]
    have : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
      rw [show (k : ℂ) + 1 = ((k + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [this, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h2 : ‖(V - 1) ^ (k + 1)‖ ≤ (1 / 2) ^ (k + 1) :=
    (norm_pow_le' _ (Nat.succ_pos k)).trans (pow_le_pow_left₀ (norm_nonneg _) h _)
  calc ‖(-1 : ℂ) ^ k / ((k : ℂ) + 1)‖ * ‖(V - 1) ^ (k + 1)‖ ≤ 1 * (1 / 2) ^ (k + 1) :=
        mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 / 2 * (1 / 2) ^ k := by ring

/-- The size of the loop sum in the cube. -/
theorem sigL_box (hN : 2 ≤ N) {R : ℕ} {r₀ : ℝ} (hR : 1 ≤ R) (hr : 1 ≤ r₀) {τ : ℝ} (hτ : 0 ≤ τ)
    (hτc : τ ≤ 2 * cst N / (R * r₀)) {φ : Lib.Taylor.Slot N → ℝ} (hφ : ∀ x, 0 ≤ φ x) (hφr : ∀ x, φ x ≤ r₀)
    {e : Link ℤ} (he : InBox R e) :
    sigL (fun x => τ * φ x) e.1 e.2 ≤ 34 / (100 * (N : ℝ) ^ 2) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hz : ∀ a, |e.1 a| ≤ (R : ℤ) := fun a => by simpa using he.1 a
  have h1 := sigL_const (φ := fun x => τ * φ x) (fun x => mul_nonneg hτ (hφ x))
    (c := τ * r₀) (by positivity) (fun x => mul_le_mul_of_nonneg_left (hφr x) hτ) e.1 e.2 R hz
  have hK := K0_nonneg (N := N)
  have hKc := K0_cst hN
  have h2 : τ * r₀ * (8 * R + 9) ≤ 2 * cst N * 17 := by
    have : τ * r₀ ≤ 2 * cst N / R := by
      rw [le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < R * r₀)).1 hτc
      linarith
    calc τ * r₀ * (8 * R + 9) ≤ 2 * cst N / R * (17 * R) :=
          mul_le_mul this (by linarith) (by positivity) (by have := cst_pos hN; positivity)
      _ = 2 * cst N * 17 := by field_simp
  calc sigL (fun x => τ * φ x) e.1 e.2 ≤ K0 N * (τ * r₀ * (8 * R + 9)) := h1
    _ ≤ K0 N * (2 * cst N * 17) := mul_le_mul_of_nonneg_left h2 hK
    _ = 34 * (K0 N * cst N) := by ring
    _ ≤ 34 * (1 / (100 * (N : ℝ) ^ 2)) := by linarith
    _ = 34 / (100 * (N : ℝ) ^ 2) := by ring

theorem small_N (hN : 2 ≤ N) : 34 / (100 * (N : ℝ) ^ 2) ≤ 1 / 4 := by
  have h : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- **(ii)**: on the links of the cube the logarithm series converges absolutely and inverts `exp`. -/
theorem clause_ii (hN : 2 ≤ N) (R : ℕ) (r₀ : ℝ) (hR : 1 ≤ R) (hr : 1 ≤ r₀) (A : Field ℤ (Lie N))
    (hA : ∀ e, ‖A e‖ ≤ r₀) (s : ℝ) (hs : 0 < s) (hsc : s ≤ cst N / (R * r₀)) (e : Link ℤ)
    (he : InBox R e) :
    LogSeriesSummable ((loopHol (expField (s • A)) 0 e.1 e.2 : SU N) : Matrix (Fin N) (Fin N) ℂ) ∧
      expSU (logSU (loopHol (expField (s • A)) 0 e.1 e.2)) = loopHol (expField (s • A)) 0 e.1 e.2 := by
  set V := loopHol (expField (s • A)) 0 e.1 e.2 with hVd
  have hN0 : 0 < N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hcp := cst_pos hN
  have hσ := sigL_box hN hR hr hs.le (τ := s) (by
      refine hsc.trans (div_le_div_of_nonneg_right (by linarith) (by positivity)))
    (φ := fun x => |Lib.Taylor.coord A x|) (fun _ => abs_nonneg _)
    (fun x => (Lib.Taylor.abs_coord_le A x).trans (hA _)) he
  have hB : ∀ x, |Lib.Taylor.coord (s • A) x| ≤ s * |Lib.Taylor.coord A x| := fun x => by
    rw [coord_smul, abs_mul, abs_of_pos hs]
  obtain ⟨-, hV1⟩ := hol_log (s • A) (φ := fun x => s * |Lib.Taylor.coord A x|)
    (fun x => mul_nonneg hs.le (abs_nonneg _)) hB e.1 e.2 (hσ.trans (small_N hN))
  set σ := sigL (fun x => s * |Lib.Taylor.coord A x|) e.1 e.2
  have hσ0 : 0 ≤ σ := sigL_nonneg (fun x => mul_nonneg hs.le (abs_nonneg _)) _ _
  have hexp : Real.exp σ - 1 ≤ 2 * σ := by
    have := Real.abs_exp_sub_one_le (x := σ) (by
      rw [abs_of_nonneg hσ0]; exact (hσ.trans (small_N hN)).trans (by norm_num))
    rw [abs_of_nonneg hσ0] at this
    exact (le_abs_self _).trans this
  have hsmall : ‖(V : Lib.SUChart.Mat N) - 1‖ < 1 / (N : ℝ) ^ 2 := by
    have h1 : 2 * (34 / (100 * (N : ℝ) ^ 2)) < 1 / (N : ℝ) ^ 2 := by
      rw [div_eq_mul_one_div 34, ← mul_assoc, show (100 * (N : ℝ) ^ 2) = 100 * (N : ℝ) ^ 2 from rfl]
      have : (0 : ℝ) < 1 / (N : ℝ) ^ 2 := by positivity
      rw [show 1 / (100 * (N : ℝ) ^ 2) = 1 / 100 * (1 / (N : ℝ) ^ 2) by field_simp]
      nlinarith
    linarith
  have hhalf : ‖(V : Lib.SUChart.Mat N) - 1‖ ≤ 1 / 2 := by
    refine hsmall.le.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  refine ⟨logSummable_of hhalf, ?_⟩
  have hc : (0 : ℝ) < 1 / (N : ℝ) ^ 2 := by positivity
  have hcN : (N : ℝ) ^ 2 * (1 / (N : ℝ) ^ 2) ≤ 1 := by
    rw [mul_one_div_cancel (by positivity)]
  have habs : absSU V < 1 / (N : ℝ) ^ 2 := by
    rw [Lib.SUChart.absSU_eq hN0]
    have hs1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 hN1
    refine lt_of_le_of_lt (div_le_self (norm_nonneg _) hs1) hsmall
  exact (Lib.SUChart.log_of_small hN0 (fun _ hW => Lib.SUChart.diag_unitary hW) hc hcN V habs).2.1

end YMFlow.M2.Proofs.TreePolyN
