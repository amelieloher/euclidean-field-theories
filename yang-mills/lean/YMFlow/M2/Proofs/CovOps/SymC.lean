module

public import YMFlow.M2.Proofs.CovOps.Coer
public import YMFlow.Paper.Defs.AppB
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import YMFlow.M2.Statements.OneLoop
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.LinearAlgebra.Matrix.PosDef
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Taylor.Taylor28
import YMFlow.Lib.Torus.RL1

/-!
# x.covops, helper: the lower bound for the symbol of `𝒞⁻¹` at `t = 0`
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder

namespace YMFlow.M2.Proofs.CovOps

open YMFlow YMFlow.LocalTerms

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem cov_summable {ι κ : Type} [Fintype ι] [Fintype κ] {adE : Matrix ι ι ℝ} {adE' : Matrix κ κ ℝ}
    {O : TKernel ι κ} {Oz : Pt ℤ → Fin 3 → Matrix ι κ ℝ} (h : O.IsCovariantWith adE adE' Oz) (n : Fin 3)
    (i : ι) (j : κ) : Summable fun z => |Oz z n i j| := by
  obtain ⟨c, C, hc, hC⟩ := h.2.1
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => hC z n i j) ((Lib.Series.summable_exp_pt hc).mul_left C)

/-- **The symbol of `𝒞⁻¹` at `t = 0` is at least `c₀`.** -/
theorem CinvOp_symbol (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (W0 : LocalAction N c Cj) (X : Lie N)
    (hX : ‖X‖ = 1) (Kinf : Kern) (hK : ∀ e e' X Y, W0.hessian e e' X Y = Kinf e e' * inner ℝ X Y) {c₀ : ℝ}
    (hM : ∀ (s : Finset (Link ℤ)) (A : Field ℤ ℝ), (∀ e ∉ s, A e = 0) → (∀ e, inTree K.b e → A e = 0) →
      c₀ * ∑ e ∈ s, A e ^ 2 ≤ ∑ e ∈ s, ∑ e' ∈ s, A e * Mker K.params Kinf e e' * A e')
    (Pz : Pt ℤ → Fin 3 → Matrix (FreeIdx K.b N) (FreeIdx K.b N) ℝ)
    (hP : (CinvOp K W0 X).IsCovariantWith (M2.adFree X K.b) (M2.adFree X K.b) Pz) (k : Dir → ℝ) :
    (tSymbol Pz 0 k - (c₀ : ℂ) • (1 : Matrix (FreeIdx K.b N) (FreeIdx K.b N) ℂ)).PosSemidef := by
  classical
  have hb := Lib.Misc.K_b_pos K
  set P : Pt ℤ → Matrix (FreeIdx K.b N) (FreeIdx K.b N) ℝ := fun z =>
    Pz z 0 - if z = 0 then c₀ • (1 : Matrix (FreeIdx K.b N) (FreeIdx K.b N) ℝ) else 0 with hPdef
  have hsum := cov_summable hP 0
  have hd : ∀ i j, Summable fun z : Pt ℤ => if z = 0 then (c₀ • (1 : Matrix (FreeIdx K.b N) (FreeIdx K.b N) ℝ)) i j
      else 0 := fun i j => (hasSum_ite_eq (0 : Pt ℤ) _).summable
  have hPe : ∀ z i j, P z i j = Pz z 0 i j -
      if z = 0 then (c₀ • (1 : Matrix (FreeIdx K.b N) (FreeIdx K.b N) ℝ)) i j else 0 := by
    intro z i j
    simp only [hPdef, Matrix.sub_apply]
    split_ifs <;> rfl
  have hsP : ∀ i j, Summable fun z => |P z i j| := fun i j => by
    simp only [hPe]
    exact ((hsum i j).of_abs.sub (hd i j)).abs
  have hsym : ∀ z i j, P (-z) i j = P z j i := by
    intro z i j
    have h1 : Pz (-z) 0 i j = Pz z 0 j i := by
      rw [← Lib.Taylor.cov_zero hP 0 (-z), ← Lib.Taylor.cov_zero hP (-z) z, zero_add, neg_add_cancel]
      exact congrFun (congrFun (congrFun (congrFun (congrFun (CinvOp_adj K W0 X) 0) 0) (-z)) i) j |>.symm
    rw [hPe, hPe, h1]
    simp only [neg_eq_zero, Matrix.smul_apply, Matrix.one_apply, eq_comm (a := i)]
  have hpos : ∀ S v, 0 ≤ Lib.Torus.frm P S v v := by
    refine Lib.Torus.frm_free_nonneg K.b hb (fun e e' => Mker K.params Kinf e e' - if e = e' then c₀ else 0) P ?_ ?_
    · intro x x' i j
      rw [hPe, ← Lib.Taylor.cov_zero hP x (x' - x), add_sub_cancel, CinvOp_zero K hI W0 X hX Kinf hK]
      by_cases hl : i.1.2.2 = j.1.2.2
      · rw [if_pos hl, if_pos hl]
        simp only [link_inj K.b hb x x' i.1 j.1 hl, sub_eq_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero, Subtype.ext_iff, eq_comm (a := x'), ite_and]
      · have : i ≠ j := fun h => hl (by rw [h])
        rw [if_neg hl, if_neg hl]
        simp [this]
    · intro s A h0 hf
      have h := hM s A h0 hf
      have e : ∑ e ∈ s, ∑ e' ∈ s, A e * (Mker K.params Kinf e e' - if e = e' then c₀ else 0) * A e' =
          ∑ e ∈ s, ∑ e' ∈ s, A e * Mker K.params Kinf e e' * A e' - c₀ * ∑ e ∈ s, A e ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e he => ?_
        simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, ite_mul, mul_zero, zero_mul,
          Finset.sum_ite_eq, if_pos he]
        ring
      rw [e]
      linarith
  have hS := Lib.Torus.symbol_psd P hsP hsym hpos k
  have e : Lib.Torus.symP P k = tSymbol Pz 0 k - (c₀ : ℂ) • (1 : Matrix (FreeIdx K.b N) (FreeIdx K.b N) ℂ) := by
    ext i j
    have e1 : ∀ z, ((P z i j : ℝ) : ℂ) * ewave k z = ((Pz z 0 i j : ℝ) : ℂ) * ewave k z -
        if z = 0 then (c₀ : ℂ) * (1 : Matrix (FreeIdx K.b N) (FreeIdx K.b N) ℂ) i j else 0 := by
      intro z
      rw [hPe]
      by_cases hz : z = 0
      · subst hz
        rw [if_pos rfl, if_pos rfl, Lib.OneStep.ewave_zero]
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
      · rw [if_neg hz, if_neg hz]; simp
    have h1 : Summable fun z => ((Pz z 0 i j : ℝ) : ℂ) * ewave k z := by
      refine Summable.of_norm ((hsum i j).congr fun z => ?_)
      rw [norm_mul, Lib.Misc.norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs]
    simp only [Lib.Torus.symP, e1]
    rw [h1.tsum_sub (hasSum_ite_eq (0 : Pt ℤ) _).summable, tsum_ite_eq]
    rfl
  rw [← e]
  exact hS

end YMFlow.M2.Proofs.CovOps
