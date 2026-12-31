module

public import YMFlow.M2.Proofs.Remainder.EvAll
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
public import YMFlow.Lib.SUChart.SUChart03
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Projection
public import YMFlow.Paper.Defs.HS
public import YMFlow.Defs.Admissible
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import YMFlow.M1.Defs.Common
public import YMFlow.Defs.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.Defs.Measure
public import Mathlib.Analysis.Matrix.Normed
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.FlowData
public import YMFlow.M1.Defs.Fourier
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.PJ3
import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.OneStep.OneStep09
import YMFlow.Lib.Taylor.Taylor28
import YMFlow.Lib.Torus.Torus01

/-!
# The functions `g_i` of the terms of `𝓡_m`

`𝓡_m`'s term `i` is `g_i(exp(sA))`, `s = β^{-1/2}`, with `g_i = β a'_Y ∘ θ_x`, `κ E_X((·^σ) ∘ φ)` or
`-β^{1-h} a^{(h)}_Y ∘ θ_x`. Each `g_i` is gauge invariant (for the E-block: on the links of `X` the
transformed field is the field transformed by the torus gauge `z ↦ g(lift z + y)`, as the lifts of the
links of `X` near `e₀` are consistent, `diam X ≤ L/10`, `L ≥ 4`), depends on a finite set and is `C⁶`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The functions `g_i`. -/
def remG (F : Flow K) (m : ℕ) (hm : F.Def m) {c' : ℝ} {Cj' : ℕ → ℝ} (q : ℕ)
    (W : Fin (q + 1) → LocalAction N c' Cj') : F.RemIdx m q → Field ℤ (SU N) → ℝ
  | Sum.inl t => fun V => F.βs m * F.Wterm m hm t.2 (translate t.1 V)
  | Sum.inr (Sum.inl i) => Lib.Misc.eG F m hm i
  | Sum.inr (Sum.inr (h, t)) => fun V => -(F.βs m ^ ((1 : ℝ) - h) * (W h).a t.2 (translate t.1 V))

/-- The supports of the `g_i`. -/
def remZ (F : Flow K) (m : ℕ) (q : ℕ) : F.RemIdx m q → Finset (Link ℤ)
  | Sum.inl t => shiftLinks t.1 t.2
  | Sum.inr (Sum.inl i) => Lib.Misc.eT F m i
  | Sum.inr (Sum.inr (_, t)) => shiftLinks t.1 t.2

theorem remTerm_eq (F : Flow K) (m : ℕ) (hm : F.Def m) {c' : ℝ} {Cj' : ℕ → ℝ} (q : ℕ)
    (W : Fin (q + 1) → LocalAction N c' Cj') (i : F.RemIdx m q) (A : Field ℤ (Lie N)) :
    F.remTerm m hm q W i A = remG F m hm q W i (expField (F.βs m ^ (-(1 : ℝ) / 2) • A)) := by
  rcases i with t | i | ⟨h, t⟩
  · rfl
  · exact Lib.Misc.remTerm_inl_inr F m hm q W i A
  · rfl

theorem gaugeInv_translate {f : Field ℤ (SU N) → ℝ} (hf : GaugeInv f) (κ : ℝ) (x : Pt ℤ) :
    GaugeInv fun V => κ * f (translate x V) := by
  intro g U
  simp only [Lib.Misc.translate_gaugeAct_Remainder]
  rw [hf]

/-- The E-terms are gauge invariant. -/
theorem eG_gauge (F : Flow K) (m : ℕ) (hm : F.Def m) (i : Lib.Misc.EIdx F m) : GaugeInv (Lib.Misc.eG F m hm i) := by
  intro g V
  obtain ⟨⟨σ, X⟩, e₀, y⟩ := i
  by_cases h : e₀ ∈ X.1
  swap
  · rw [Lib.Misc.eG_eq_zero F m hm _ h]
  simp only [Lib.Misc.eG, Lib.Misc.Gfun]
  congr 1
  rw [Lib.LatticeSym.pull_gaugeAct]
  set W := (σ.toSym : Sym ℤ).pull V
  set g' : Gauge ℤ N := fun x => g (Lib.LatticeSym.ap σ x)
  set hg : Gauge (Torus (F.side m)) N := fun z => g' (Lib.Torus.liftBase e₀.1 z + y)
  rw [← (F.adm m hm).E_gauge X.1 hg (W ∘ Lib.Misc.phiL e₀ y)]
  apply (F.adm m hm).E_dep X.1
  intro e he
  have hd : pdist e.1 e₀.1 ≤ sdiam X.1 :=
    Finset.le_sup (f := fun ee : Link (Torus (F.side m)) × Link (Torus (F.side m)) => ldist ee.1 ee.2)
      (Finset.mem_product.2 ⟨Finset.mem_coe.1 he, h⟩ : (e, e₀) ∈ X.1 ×ˢ X.1)
  have hl := Lib.Torus.liftBase_add_unit e₀.1 e.1 e.2 (sdiam X.1) X.2.2 (Lib.Misc.side_ge_four F m) hd
  simp only [Function.comp_apply, gaugeAct, hg, Link.tgt, hl, Lib.Misc.phiL]
  have e1 : (liftNear e₀ e).1 = Lib.Torus.liftBase e₀.1 e.1 := rfl
  rw [e1, add_right_comm]

theorem remG_gauge (F : Flow K) (m : ℕ) (hm : F.Def m) {c' : ℝ} {Cj' : ℕ → ℝ} (q : ℕ)
    (W : Fin (q + 1) → LocalAction N c' Cj') (i : F.RemIdx m q) : GaugeInv (remG F m hm q W i) := by
  rcases i with t | i | ⟨h, t⟩
  · have := gaugeInv_translate ((wLT F m hm).gauge t.2) (F.βs m) t.1
    rwa [wLT_a] at this
  · exact eG_gauge F m hm i
  · have := gaugeInv_translate ((W h).gauge t.2) (-(F.βs m ^ ((1 : ℝ) - h))) t.1
    refine (?_ : GaugeInv fun V => -(F.βs m ^ ((1 : ℝ) - h) * (W h).a t.2 (translate t.1 V)))
    simpa only [neg_mul] using this

theorem isCk_const_mul {k : WithTop ℕ∞} {f : Field ℤ (SU N) → ℝ} {Z : Finset (Link ℤ)}
    (hf : IsCk k f Z) (κ : ℝ) : IsCk k (fun V => κ * f V) Z :=
  fun U => (contDiffAt_const (c := κ)).mul (hf U)

theorem isCk_six_of_top {f : Field ℤ (SU N) → ℝ} {Z : Finset (Link ℤ)}
    (hf : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) f Z) : IsCk 6 f Z :=
  fun U => (hf U).of_le (WithTop.coe_le_coe.2 le_top)

theorem remG_dep (F : Flow K) (m : ℕ) (hm : F.Def m) {c' : ℝ} {Cj' : ℕ → ℝ} (q : ℕ)
    (W : Fin (q + 1) → LocalAction N c' Cj') (i : F.RemIdx m q) :
    DependsOn (remG F m hm q W i) (remZ F m q i : Set (Link ℤ)) := by
  rcases i with t | i | ⟨h, t⟩
  · have := Lib.Taylor.dependsOn_const_mul (Lib.OneStep.dependsOn_translate t.1 ((wLT F m hm).dep t.2)) (F.βs m)
    rwa [wLT_a] at this
  · exact Lib.Misc.eG_dep F m hm i
  · have := Lib.Taylor.dependsOn_const_mul (Lib.OneStep.dependsOn_translate t.1 ((W h).dep t.2))
      (-(F.βs m ^ ((1 : ℝ) - h)))
    refine (?_ : DependsOn (fun V => -(F.βs m ^ ((1 : ℝ) - h) * (W h).a t.2 (translate t.1 V)))
      (shiftLinks t.1 t.2 : Set (Link ℤ)))
    simpa only [neg_mul] using this

theorem remG_ck (F : Flow K) (m : ℕ) (hm : F.Def m) {c' : ℝ} {Cj' : ℕ → ℝ} (q : ℕ)
    (W : Fin (q + 1) → LocalAction N c' Cj') (i : F.RemIdx m q) :
    IsCk 6 (remG F m hm q W i) (remZ F m q i) := by
  rcases i with t | i | ⟨h, t⟩
  · have := isCk_const_mul (isCk_six_of_top (Lib.OneStep.isCk_translate t.1 ((wLT F m hm).dep t.2)
      ((wLT F m hm).smooth t.2))) (F.βs m)
    rwa [wLT_a] at this
  · exact fun U => Lib.Misc.eG_smooth F m hm i U
  · have := isCk_const_mul (isCk_six_of_top (Lib.OneStep.isCk_translate t.1 ((W h).dep t.2)
      ((W h).smooth t.2))) (-(F.βs m ^ ((1 : ℝ) - h)))
    refine (?_ : IsCk 6 (fun V => -(F.βs m ^ ((1 : ℝ) - h) * (W h).a t.2 (translate t.1 V)))
      (shiftLinks t.1 t.2))
    simpa only [neg_mul] using this

end YMFlow.M2.Proofs.Remainder
