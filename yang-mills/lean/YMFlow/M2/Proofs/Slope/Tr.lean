module

public import YMFlow.M2.Proofs.Slope.Data
public import YMFlow.M2.Proofs.Slope.Int
public import YMFlow.Paper.Defs.AppB
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Tactic.Module
public import YMFlow.Paper.Defs.AppBInt
import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.Torus.PJ2

/-!
# l.slope, helper: the traces of the model (11:443-445)

`tr 𝒪°_2 = ⟨k⟩⁻⁶ tr P°² + (⟨k⟩⁻⁶ - 2(k₁²+k₂²)⟨k⟩⁻⁸) tr ad_X²`, with `tr ad_X² = -2N²` on each component (the Killing form),
`tr P°² = 16N²`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Slope

open YMFlow

variable {N : ℕ}

/-! ## The second bracket of the model -/

section Model

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem gS_eq (η : ℝ) (k : Dir → ℝ) : gS ι η k = ((Lib.Torus.jq η k ^ 2 : ℝ) : ℂ) • 1 := by
  rw [gS, Lib.Torus.jq, inv_pow]

omit [Fintype ι] in
theorem momDeriv2_gS {η : ℝ} (h : 0 < η) (j : Dir) (k : Dir → ℝ) :
    momDeriv (momDeriv (gS ι η) j) j k =
      ((-2 * Lib.Torus.jq η k ^ 4 + 8 * k j ^ 2 * Lib.Torus.jq η k ^ 6 : ℝ) : ℂ) • 1 := by
  rw [momDeriv_gS h j]
  have h0 : Lib.Torus.jw η (k + (0 : ℝ) • (Pi.single j 1 : Dir → ℝ)) ^ 2 ≠ 0 := (pow_pos (Lib.Torus.jw_pos h _) 2).ne'
  have h1 := (((hasDerivAt_coord j j k).const_mul 2).fun_neg).fun_mul (((hasDerivAt_jwsq η j k).fun_inv h0).fun_pow 2)
  refine Lib.Torus.momDeriv_smul_one (f := fun k => -(2 * k j) * ((Lib.Torus.jw η k ^ 2)⁻¹) ^ 2) (h1.congr_deriv ?_)
  simp only [zero_smul, add_zero, if_true, Lib.Torus.jq, show (2 - 1 : ℕ) = 1 from rfl, pow_one]
  push_cast
  ring

theorem moyal2_mg (A : Matrix ι ι ℝ) {η : ℝ} (h : 0 < η) (k : Dir → ℝ) :
    moyal2 A (mS ι η) (gS ι η) k =
      ((-Lib.Torus.jq η k ^ 4 + 2 * (k 0 ^ 2 + k 1 ^ 2) * Lib.Torus.jq η k ^ 6 : ℝ) : ℂ) •
        (A.map ((↑) : ℝ → ℂ) * A.map ((↑) : ℝ → ℂ)) := by
  rw [moyal2, momDeriv2_mS, momDeriv2_mS, momDeriv2_mS, momDeriv2_gS h, momDeriv2_gS h, adLeftC, adLeftC]
  simp only [if_true, show (0 : Dir) ≠ 1 by decide, if_false, Complex.ofReal_zero, zero_smul, Matrix.zero_mul,
    smul_zero, sub_zero, smul_smul, ← add_smul, Matrix.mul_smul, Matrix.mul_one]
  congr 1
  push_cast
  ring

theorem trace_model {Λ : Type} (A : Λ → Matrix ι ι ℝ) (Po : Λ → Matrix ι ι ℂ) (e : Λ → ℝ) (l : Λ) (h : 0 < e l)
    (k : Dir → ℝ) : (-(gS ι (e l) k * RecData.Mn A Po e l k)).trace =
      ((Lib.Torus.jq (e l) k ^ 6 : ℝ) : ℂ) * (Po l * Po l).trace +
      ((Lib.Torus.jq (e l) k ^ 6 - 2 * ((k 0 ^ 2 + k 1 ^ 2) * Lib.Torus.jq (e l) k ^ 8) : ℝ) : ℂ) *
        ((A l).map ((↑) : ℝ → ℂ) * (A l).map ((↑) : ℝ → ℂ)).trace := by
  rw [RecData.Mn, moyal2_mg _ h, gS_eq]
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_neg, Matrix.trace_neg,
    Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
  push_cast
  ring

end Model

/-! ## The traces of `ad_X²` and `P°²` -/

theorem adSq_sum (hN : N ≠ 0) (X : Lie N) (hX : ‖X‖ = 1) :
    ∑ α, ∑ ρ, ((adMat X α ρ : ℝ) : ℂ) * ((adMat X ρ α : ℝ) : ℂ) = -(2 * (N : ℂ) ^ 2) := by
  have h := Lib.SUChart.trace_adMat_sq hN X (by rw [real_inner_self_eq_norm_sq, hX, one_pow])
  exact_mod_cast congrArg ((↑) : ℝ → ℂ) h

theorem trace_fun (hN : N ≠ 0) (X : Lie N) (hX : ‖X‖ = 1) :
    ((M2.adFun X 1).map ((↑) : ℝ → ℂ) * (M2.adFun X 1).map ((↑) : ℝ → ℂ)).trace = -(2 * (N : ℂ) ^ 2) := by
  rw [← adSq_sum hN X hX]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply, Fintype.sum_prod_type,
    Fintype.sum_unique, M2.adFun, M2.adIdx, if_true]

theorem trace_cell (hN : N ≠ 0) (X : Lie N) (hX : ‖X‖ = 1) :
    ((M2.adCell X 1).map ((↑) : ℝ → ℂ) * (M2.adCell X 1).map ((↑) : ℝ → ℂ)).trace = -(8 * (N : ℂ) ^ 2) := by
  have h : ((M2.adCell X 1).map ((↑) : ℝ → ℂ) * (M2.adCell X 1).map ((↑) : ℝ → ℂ)).trace =
      ∑ _i : Dir, ∑ α, ∑ ρ, ((adMat X α ρ : ℝ) : ℂ) * ((adMat X ρ α : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply, Fintype.sum_prod_type,
      Fintype.sum_unique, M2.adCell, M2.adIdx, Prod.mk.injEq, true_and]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp
  rw [h, adSq_sum hN X hX]
  simp
  ring

/-- `ω_{ij}`. -/
def om (i j : Dir) : ℂ := (if i = 0 ∧ j = 1 then 1 else 0) - if i = 1 ∧ j = 0 then 1 else 0

theorem adOm_apply (X : Lie N) (a b : CellIdx 1 N) :
    ((M2.adCell X 1).map ((↑) : ℝ → ℂ) * Om N) a b = ((adMat X a.2.2 b.2.2 : ℝ) : ℂ) * om a.2.1 b.2.1 := by
  simp only [Matrix.mul_apply, Matrix.map_apply, Fintype.sum_prod_type, Fintype.sum_unique, M2.adCell, M2.adIdx,
    Prod.mk.injEq, Om, Matrix.sub_apply, FF_apply]
  rw [Finset.sum_eq_single a.2.1 (fun j _ hj => by simp [Ne.symm hj]) (by simp),
    Finset.sum_eq_single b.2.2 (fun j _ hj => by simp [hj]) (by simp)]
  simp [om, Subsingleton.elim a.1 default]

theorem trace_Po (hN : N ≠ 0) (l : Lam N) : (PoC N l * PoC N l).trace = 16 * (N : ℂ) ^ 2 := by
  have hP := adOm_apply l.1.1
  rw [PoC]
  generalize (M2.adCell l.1.1 1).map ((↑) : ℝ → ℂ) * Om N = P at hP ⊢
  have h : (P * P).trace = (∑ i : Dir, ∑ j : Dir, om i j * om j i) *
      ∑ α, ∑ ρ, ((adMat l.1.1 α ρ : ℝ) : ℂ) * ((adMat l.1.1 ρ α : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hP, Fintype.sum_prod_type, Fintype.sum_unique]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    ring
  have h2 : ∑ i : Dir, ∑ j : Dir, om i j * om j i = -2 := by
    simp [om, Fin.sum_univ_four]
    norm_num
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, h, h2, adSq_sum hN _ l.2.1]
  simp only [smul_eq_mul]
  ring

/-- **The model of `½ tr 𝒪̂_2 - tr 𝒪̂'_2`** (11:445). -/
theorem model_trace (hN : N ≠ 0) (l : Lam N) (k : Dir → ℝ) :
    (1 / 2) * (-(gS (CellIdx 1 N) (eL N l) k *
        RecData.Mn (fun l : Lam N => M2.adCell l.1.1 1) (PoC N) (eL N) l k)).trace.re -
      (-(gS (FunIdx 1 N) (eL N l) k *
        RecData.Mn (fun l : Lam N => M2.adFun l.1.1 1) (fun _ => 0) (eL N) l k)).trace.re = Md N (eL N l) k := by
  have h := (eL_ok N l).1
  rw [trace_model _ _ _ l h, trace_model _ _ _ l h, trace_Po hN, trace_cell hN _ l.2.1, trace_fun hN _ l.2.1,
    Matrix.zero_mul, Matrix.trace_zero, mul_zero, zero_add]
  have c1 : (16 * (N : ℂ) ^ 2) = ((16 * (N : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have c2 : (-(8 * (N : ℂ) ^ 2)) = ((-(8 * (N : ℝ) ^ 2) : ℝ) : ℂ) := by push_cast; ring
  have c3 : (-(2 * (N : ℂ) ^ 2)) = ((-(2 * (N : ℝ) ^ 2) : ℝ) : ℂ) := by push_cast; ring
  rw [c1, c2, c3, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.ofReal_re, Complex.ofReal_re, Md]
  ring

end YMFlow.M2.Proofs.Slope
