module

public import YMFlow.M2.Proofs.TreePolyN.Cauchy
public import YMFlow.M2.Proofs.TreePolyN.Loop
public import YMFlow.Paper.Defs.S12
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exponential
import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.Taylor.Taylor03

/-!
# TreePolyN: the expansion of `𝒲^s(A)_e` in powers of `s` (12:47-52, 12:77-79)

Letters `x_(f,±) = ±Σ_β single (f,β) U_β` (`U_β` the matrix of the basis vector `u_β`), so that
`ev A x_(f,±) = ±A_f`; the holonomy of the loop of `e` for `V = exp(B)` is the ordered product of
`exp(ev B x_a)` over the loop list (`hol_mat`); `logW z i m` is the term of degree `m` of its logarithm.
Then `𝒲^s(A)_e = Σ_k s^k skewPart(ev A (logW (k+1)))` for `|s| σ ≤ 1/4` (`Wfill_hasSum`), including
`s = 0` (`𝒲_0`, `W0`), and the coordinates `⟪u_α, 𝒲^s(A)_e⟫ = Σ_k s^k ev A (θ (e,α) k)`.
Matrices carry the Frobenius norm.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TreePolyN

open YMFlow
open scoped Matrix.Norms.Frobenius

variable {N : ℕ}

/-- `X ↦ X.mat` as a linear map. -/
def matL : Lie N →ₗ[ℝ] Lib.SUChart.Mat N where
  toFun := Lie.mat
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `K₀ = Σ_β ‖U_β‖`. -/
def K0 (N : ℕ) : ℝ := ∑ β : LieIdx N, ‖Lib.OneStep.ub (N := N) β‖

theorem K0_nonneg : 0 ≤ K0 N := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem lie_expand (X : Lie N) : X.mat = ∑ β : LieIdx N, inner ℝ (lieBasis N β) X • (@Lib.OneStep.ub _ β) := by
  have h := congrArg (matL (N := N)) ((lieBasis N).sum_repr' X)
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h.symm

theorem coord_smul (s : ℝ) (A : Field ℤ (Lie N)) : Lib.Taylor.coord (s • A) = fun x => s * Lib.Taylor.coord A x := by
  funext x; simp [Lib.Taylor.coord, inner_smul_right]

theorem abs_sgn (b : Bool) : |Lib.OneStep.sgn b| = 1 := by cases b <;> simp [Lib.OneStep.sgn]

/-- The letter `±Σ_β single (f,β) U_β` of a signed link. -/
def letter (a : Link ℤ × Bool) : MonoidAlgebra (Lib.SUChart.Mat N) (Word N) :=
  ∑ β : LieIdx N, MonoidAlgebra.single (FreeMonoid.of (a.1, β)) (Lib.OneStep.sgn a.2 • (@Lib.OneStep.ub _ β))

theorem ev_letter (B : Field ℤ (Lie N)) (a : Link ℤ × Bool) :
    ev (Lib.Taylor.coord B) (letter a) = Lib.OneStep.sgn a.2 • (B a.1).mat := by
  rw [letter, map_sum, lie_expand, Finset.smul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [ev_single, wt, FreeMonoid.lift_eval_of, smul_comm]
  rfl

theorem Nw_letter_le {φ : Lib.Taylor.Slot N → ℝ} (hφ : ∀ x, 0 ≤ φ x) (a : Link ℤ × Bool) {c : ℝ}
    (hc : ∀ β, φ (a.1, β) ≤ c) : Nw φ (letter a) ≤ K0 N * c := by
  refine (Nw_sum_le hφ _ _).trans ?_
  rw [K0, Finset.sum_mul]
  refine Finset.sum_le_sum fun β _ => ?_
  rw [Nw_single, wt, FreeMonoid.lift_eval_of, norm_smul, Real.norm_eq_abs, abs_sgn, one_mul]
  exact mul_le_mul_of_nonneg_left (hc β) (norm_nonneg _)

theorem letter_hom (a : Link ℤ × Bool) : Hom 1 (letter (N := N) a) :=
  Hom.sum _ fun β _ => Hom.single (w := FreeMonoid.of (a.1, β)) _

theorem letter_lett (a : Link ℤ × Bool) : Lett {x : Lib.Taylor.Slot N | x.1 = a.1} (letter a) :=
  Lett.sum _ fun β _ => Lett.single (by simp) _

/-! ## The holonomy and `𝒲_0` along the loop list -/

/-- The holonomy of the loop of `(z, i)` for `exp(B)` is the ordered product of `exp(ev B x_a)`. -/
theorem hol_mat (B : Field ℤ (Lie N)) (z : Pt ℤ) (i : Dir) :
    ((loopHol (expField B) 0 z i : SU N) : Lib.SUChart.Mat N) =
      ((Lib.OneStep.loopL z i).map fun a => NormedSpace.exp (ev (Lib.Taylor.coord B) (letter a))).prod := by
  rw [Lib.OneStep.loopHol_eq_lval, Lib.OneStep.lval, Lib.Misc.coe_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  rw [ev_letter]
  obtain ⟨f, b⟩ := a
  cases b
  · simp only [Function.comp, Bool.false_eq_true, if_false, Lib.OneStep.sgn, expField]
    rw [← Lib.SUChart.expSU_neg]
    simp only [neg_one_smul]
    rfl
  · simp [Lib.OneStep.sgn, expField]
    rfl

/-! ## The logarithm of the holonomy -/

/-- The terms of `hol - 1`. -/
def hW (z : Pt ℤ) (i : Dir) : ℕ → MonoidAlgebra (Lib.SUChart.Mat N) (Word N) := gK ((Lib.OneStep.loopL z i).map letter)

/-- The term of degree `m` of `log hol`. -/
def logW (z : Pt ℤ) (i : Dir) (m : ℕ) : MonoidAlgebra (Lib.SUChart.Mat N) (Word N) := logK (hW z i) m

/-- `σ_φ = Σ_a Nw φ x_a` over the loop. -/
def sigL (φ : Lib.Taylor.Slot N → ℝ) (z : Pt ℤ) (i : Dir) : ℝ := ((Lib.OneStep.loopL z i).map fun a => Nw φ (letter a)).sum

theorem sigL_nonneg {φ : Lib.Taylor.Slot N → ℝ} (hφ : ∀ x, 0 ≤ φ x) (z : Pt ℤ) (i : Dir) : 0 ≤ sigL φ z i :=
  List.sum_nonneg fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact Nw_nonneg hφ _

theorem exp_quarter : Real.exp (1 / 4) - 1 ≤ 1 / 3 := by
  have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 4) (by norm_num) (by norm_num)
  norm_num at this ⊢
  linarith

theorem logW_hom (z : Pt ℤ) (i : Dir) (m : ℕ) : Hom m (logW (N := N) z i m) :=
  logK_hom (gK_hom fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact letter_hom a) m

theorem logW_lett (z : Pt ℤ) (i : Dir) (m : ℕ) :
    Lett {x : Lib.Taylor.Slot N | ∃ a ∈ Lib.OneStep.loopL z i, x.1 = a.1} (logW z i m) :=
  logK_lett (gK_lett fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    intro w hw y hy
    exact ⟨a, ha, letter_lett a w hw y hy⟩) m

theorem logW_zero (z : Pt ℤ) (i : Dir) : logW (N := N) z i 0 = 0 := by
  simp [logW, logK]

theorem logW_one (z : Pt ℤ) (i : Dir) : logW (N := N) z i 1 = ((Lib.OneStep.loopL z i).map letter).sum := by
  rw [logW, logK_one, hW, gK_one]

/-- The sizes of the terms of the logarithm. -/
theorem logW_Nw {φ : Lib.Taylor.Slot N → ℝ} (hφ : ∀ x, 0 ≤ φ x) (z : Pt ℤ) (i : Dir)
    (hσ : sigL φ z i ≤ 1 / 4) :
    Summable (fun m => Nw φ (logW z i m)) ∧ ∑' m, Nw φ (logW z i m) ≤ 1 := by
  have h0 : ∀ x, |(0 : Lib.Taylor.Slot N → ℝ) x| ≤ φ x := fun x => by simpa using hφ x
  obtain ⟨hs, hle, -⟩ := gK_spec (k := Lib.SUChart.Mat N) hφ h0 ((Lib.OneStep.loopL z i).map letter)
  have hq : Real.exp (((Lib.OneStep.loopL z i).map letter).map (Nw φ)).sum - 1 ≤ 1 / 3 := by
    rw [List.map_map]
    exact (sub_le_sub_right (Real.exp_le_exp.2 hσ) 1).trans exp_quarter
  obtain ⟨s, le, -⟩ := logK_spec (k := Lib.SUChart.Mat N) hφ h0 hs (hle.trans hq) (by norm_num)
    (gK_zero _) (gK_spec hφ h0 _).2.2
  exact ⟨s, le.trans (by norm_num)⟩

theorem logSeries_eq (V : Lib.SUChart.Mat N) : logSeries V = ∑' j, lc j • (V - 1) ^ (j + 1) := by
  unfold logSeries
  congr 1
  funext j
  rw [Lib.OneStep.real_smul_mat]
  congr 1
  simp [lc]

/-- The expansion of the logarithm of the holonomy, and the size of `hol - 1`. -/
theorem hol_log (B : Field ℤ (Lie N)) {φ : Lib.Taylor.Slot N → ℝ} (hφ : ∀ x, 0 ≤ φ x)
    (hB : ∀ x, |Lib.Taylor.coord B x| ≤ φ x) (z : Pt ℤ) (i : Dir) (hσ : sigL φ z i ≤ 1 / 4) :
    HasSum (fun m => ev (Lib.Taylor.coord B) (logW z i m))
        (logSeries ((loopHol (expField B) 0 z i : SU N) : Lib.SUChart.Mat N)) ∧
      ‖((loopHol (expField B) 0 z i : SU N) : Lib.SUChart.Mat N) - 1‖ ≤ Real.exp (sigL φ z i) - 1 := by
  obtain ⟨hs, hle, hsum⟩ := gK_spec (k := Lib.SUChart.Mat N) hφ hB ((Lib.OneStep.loopL z i).map letter)
  simp only [List.map_map, Function.comp_def] at hle hsum
  have hq : Real.exp (sigL φ z i) - 1 ≤ 1 / 2 :=
    (sub_le_sub_right (Real.exp_le_exp.2 hσ) 1).trans (exp_quarter.trans (by norm_num))
  have hle' : ∑' m, Nw φ (hW z i m) ≤ Real.exp (sigL φ z i) - 1 := hle
  obtain ⟨-, -, hlog⟩ := logK_spec (k := Lib.SUChart.Mat N) hφ hB hs hle' hq (gK_zero _) hsum
  have e := (hol_mat B z i).symm
  have hsum2 : HasSum (fun m => ev (Lib.Taylor.coord B) (hW z i m))
      (((loopHol (expField B) 0 z i : SU N) : Lib.SUChart.Mat N) - 1) := by
    rw [← e]; exact hsum
  refine ⟨?_, ?_⟩
  · rw [logSeries_eq, ← e]
    exact hlog
  · exact (norm_tsum_ev_le hB hs hsum2).trans hle'

end YMFlow.M2.Proofs.TreePolyN
