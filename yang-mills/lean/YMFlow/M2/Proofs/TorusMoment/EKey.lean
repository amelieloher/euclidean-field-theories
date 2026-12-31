module
public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import YMFlow.Defs.LocalTerms
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Laws
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Projection
public import YMFlow.Paper.Defs.HS
public import YMFlow.Defs.Admissible
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Data.ZMod.ValMinAbs
import YMFlow.Lib.SUChart.SUChart03
import YMFlow.Lib.SUChart.SUChart04
import YMFlow.Lib.Taylor.Taylor02
public import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.Torus.Torus01

/-!
# The second moment of the Hessian of a small `E_X` vanishes

For `10 diam X ≤ P` and `ξ` in the Lie algebra,
`Σ_{t,y} |y_1 - t_1|²_P D²E_X(0)[ξδ_{(t,2)}, ξδ_{(y,2)}] = 0`: expand `(v - u)²` in the lifted
coordinates; the mixed term vanishes because the field `u_1 ξ` is affine (part (iii) of the admissible
data); the other two vanish because `ξ 1_{dir 2} = ∇(x_2 ξ)` on `X`, and the gauge transformation
`exp(s x_2 ξ)` commutes with every field `q ξ`, so `E_X(exp(tB + s ξ1_{dir 2})) = E_X(exp(tB))`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TorusMoment

open YMFlow

variable {N : ℕ} {L : ℕ+}

/-! ## A vanishing mixed derivative -/

theorem hess_zero_of_indep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : E → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ 0) (B C : E) (h : ∀ t s : ℝ, ψ (t • B + s • C) = ψ (t • B)) :
    iteratedFDeriv ℝ 2 ψ 0 ![B, C] = 0 ∧ iteratedFDeriv ℝ 2 ψ 0 ![C, B] = 0 := by
  let Lm : ℝ × ℝ →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight B + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight C
  let S : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ B
  let g : ℝ → ℝ := ψ ∘ S
  have hcomp : ψ ∘ Lm = g ∘ ContinuousLinearMap.fst ℝ ℝ ℝ := by
    funext p
    simp only [Function.comp_apply, Lm, g, S, add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.toSpanSingleton_apply]
    exact h p.1 p.2
  have hψ' : ContDiffAt ℝ (2 : ℕ) ψ (Lm 0) := by rw [map_zero]; exact hψ
  have hψS : ContDiffAt ℝ (2 : ℕ) ψ (S 0) := by rw [map_zero]; exact hψ
  have hg : ContDiffAt ℝ (2 : ℕ) g ((ContinuousLinearMap.fst ℝ ℝ ℝ) (0 : ℝ × ℝ)) := by
    rw [map_zero]
    have := hψS.comp (0 : ℝ) S.contDiff.contDiffAt
    exact this
  have e1 := Lib.Taylor.iteratedFDeriv_comp_clm_at Lm hψ' le_rfl
  have e2 := Lib.Taylor.iteratedFDeriv_comp_clm_at (ContinuousLinearMap.fst ℝ ℝ ℝ) hg le_rfl
  rw [← hcomp, e1, map_zero, map_zero] at e2
  have key : ∀ v w : ℝ × ℝ, iteratedFDeriv ℝ 2 ψ 0 ![Lm v, Lm w] =
      iteratedFDeriv ℝ 2 g 0 ![v.1, w.1] := by
    intro v w
    have := congrArg (fun T => T ![v, w]) e2
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply] at this
    convert this using 2 <;> funext i <;> fin_cases i <;> rfl
  have hB : Lm (1, 0) = B := by simp [Lm]
  have hC : Lm (0, 1) = C := by simp [Lm]
  refine ⟨?_, ?_⟩
  · rw [← hB, ← hC, key]
    exact (iteratedFDeriv ℝ 2 g 0).map_coord_zero (1 : Fin 2) (by simp)
  · rw [← hB, ← hC, key]
    exact (iteratedFDeriv ℝ 2 g 0).map_coord_zero (0 : Fin 2) (by simp)

/-! ## The Hessian of `E_X` in the exponential chart -/

variable {c C α : ℝ} {Cj : ℕ → ℝ} {H : Field (Torus L) (SU N) → ℝ}

/-- `D²(E_X ∘ exp)(0)`. -/
def hessE (d : AdmissibleData N c C Cj L α H) (X : Finset (Link (Torus L))) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Field (Torus L) (Lie N)) ℝ :=
  iteratedFDeriv ℝ 2 (fun A : Field (Torus L) (Lie N) => d.E X (expField A)) 0

theorem hessE_eq_derivX (d : AdmissibleData N c C Cj L α H) (X : Finset (Link (Torus L)))
    (B B' : Field (Torus L) (Lie N)) :
    hessE d X ![B, B'] = derivX (d.E X) X 1 2 ![Lib.Taylor.restrX X B, Lib.Taylor.restrX X B'] := by
  have e1 : (fun A : Field (Torus L) (Lie N) => d.E X (expField A)) = chart (d.E X) X 1 ∘ Lib.Taylor.restrX X := by
    funext A; exact Lib.Taylor.comp_expField_eq (d.E_dep X) A
  have h0 : ContDiffAt ℝ (2 : ℕ) (chart (d.E X) X 1) (Lib.Taylor.restrX X (0 : Field (Torus L) (Lie N))) := by
    rw [map_zero]; exact ((d.E_smooth X) 1).of_le (by norm_num)
  unfold hessE
  rw [e1, Lib.Taylor.iteratedFDeriv_comp_clm_at (Lib.Taylor.restrX X) h0 le_rfl, map_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  unfold derivX
  congr 1
  funext i; fin_cases i <;> rfl

theorem E_indep_link (d : AdmissibleData N c C Cj L α H) (X : Finset (Link (Torus L)))
    (e : Link (Torus L)) (he : e ∉ X) (ξ : Lie N) (B : Field (Torus L) (Lie N)) (t s : ℝ) :
    d.E X (expField (t • B + s • atLink e ξ)) = d.E X (expField (t • B)) := by
  refine d.E_dep X _ _ fun f hf => ?_
  have hfe : f ≠ e := fun h => he (h ▸ Finset.mem_coe.1 hf)
  simp [expField, atLink, hfe]

theorem hessE_notMem (d : AdmissibleData N c C Cj L α H) (X : Finset (Link (Torus L)))
    (e : Link (Torus L)) (he : e ∉ X) (ξ : Lie N) (B : Field (Torus L) (Lie N)) :
    hessE d X ![B, atLink e ξ] = 0 ∧ hessE d X ![atLink e ξ, B] = 0 :=
  hess_zero_of_indep (Lib.Taylor.contDiffAt_E d X) B (atLink e ξ) (E_indep_link d X e he ξ B)

/-! ## The gauge transformation `exp(s x_2 ξ)` -/

/-- The field `p(x) ξ` on the links `(x,2)`, zero on the other links. -/
def fieldOf (ξ : Lie N) (p : Pt (Torus L) → ℝ) : Field (Torus L) (Lie N) :=
  fun f => (if f.2 = (1 : Dir) then p f.1 else 0) • ξ

theorem fieldOf_eq_sum (ξ : Lie N) (p : Pt (Torus L) → ℝ) :
    fieldOf ξ p = ∑ t : Pt (Torus L), p t • atLink ((t, (1 : Dir)) : Link (Torus L)) ξ := by
  funext f
  rw [Finset.sum_apply]
  unfold fieldOf
  simp only [Pi.smul_apply, atLink, Pi.single_apply]
  by_cases h : f.2 = 1
  · rw [if_pos h, Finset.sum_eq_single f.1]
    · rw [if_pos (Prod.ext rfl h : f = (f.1, (1 : Dir)))]
    · intro b _ hb
      rw [if_neg (fun h' => hb (congrArg Prod.fst h').symm), smul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [if_neg h, zero_smul]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    rw [if_neg (fun h' => h (by rw [h'])), smul_zero]

theorem pdist_le_sdiam {X : Finset (Link (Torus L))} {e e₀ : Link (Torus L)} (he : e ∈ X)
    (he₀ : e₀ ∈ X) : pdist e.1 e₀.1 ≤ sdiam X := by
  unfold sdiam
  exact Finset.le_sup (f := fun ee : Link (Torus L) × Link (Torus L) => ldist ee.1 ee.2)
    (Finset.mem_product.2 ⟨he, he₀⟩ : (e, e₀) ∈ X ×ˢ X)

theorem lift_step {X : Finset (Link (Torus L))} {e₀ e : Link (Torus L)} (hP : 4 ≤ (L : ℕ))
    (hX : 10 * sdiam X ≤ (L : ℕ)) (he₀ : e₀ ∈ X) (he : e ∈ X) :
    ((Lib.Torus.liftBase e₀.1 e.tgt 1 : ℤ) : ℝ) - ((Lib.Torus.liftBase e₀.1 e.1 1 : ℤ) : ℝ) =
      if e.2 = (1 : Dir) then 1 else 0 := by
  have h := Lib.Torus.liftBase_add_unit e₀.1 e.1 e.2 (sdiam X) hX hP (pdist_le_sdiam he he₀)
  unfold Link.tgt
  rw [h]
  simp only [Pi.add_apply, Int.cast_add, add_sub_cancel_left, unit, Pi.single_apply]
  by_cases h1 : e.2 = 1
  · rw [if_pos h1, if_pos h1.symm]; simp
  · rw [if_neg h1, if_neg (Ne.symm h1)]; simp

/-- **The gauge trick**: `E_X(exp(t q ξ + s ξ1_{dir 2})) = E_X(exp(t q ξ))`. -/
theorem E_gauge_shift (d : AdmissibleData N c C Cj L α H) (X : Finset (Link (Torus L)))
    (hP : 4 ≤ (L : ℕ)) (hX : 10 * sdiam X ≤ (L : ℕ)) {e₀ : Link (Torus L)} (he₀ : e₀ ∈ X)
    (ξ : Lie N) (p : Pt (Torus L) → ℝ) (t s : ℝ) :
    d.E X (expField (t • fieldOf ξ p + s • fieldOf ξ (fun _ => 1))) =
      d.E X (expField (t • fieldOf ξ p)) := by
  let φ : Pt (Torus L) → ℝ := fun x => ((Lib.Torus.liftBase e₀.1 x 1 : ℤ) : ℝ)
  let g : Gauge (Torus L) N := fun x => expSU ((-(s * φ x)) • ξ)
  rw [← d.E_gauge X g (expField (t • fieldOf ξ p))]
  refine d.E_dep X _ _ fun e he => ?_
  have he' : e ∈ X := Finset.mem_coe.1 he
  have hst := lift_step hP hX he₀ he'
  simp only [gaugeAct, expField, g, Pi.add_apply, Pi.smul_apply, fieldOf, Lib.SUChart.expSU_inv,
    smul_smul, ← add_smul, Lib.SUChart.expSU_mul_smul]
  congr 2
  simp only [φ]
  split_ifs with h1
  · rw [if_pos h1] at hst
    linear_combination (-s) * hst
  · rw [if_neg h1] at hst
    linear_combination (-s) * hst

end YMFlow.M2.Proofs.TorusMoment
