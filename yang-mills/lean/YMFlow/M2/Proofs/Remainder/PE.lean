module
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import YMFlow.Defs.Deriv
public import YMFlow.Defs.Symmetry
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Defs.Lattice
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Tactic.Ring
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import YMFlow.Paper.Defs.S9
public import YMFlow.M2.Proofs.Remainder.EvLocal
public import YMFlow.Lib.OneStep.XU1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exponential
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs07
import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.OneStep.XS1
import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.OneStep.OneStep05
import YMFlow.Lib.OneStep.OneStep06
import YMFlow.Lib.OneStep.OneStep12
public import YMFlow.Defs.LocalTerms
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.M1.Defs.Nodes
import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.Misc.PJ3
import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus08
import YMFlow.Lib.Torus.Torus11

/-!
# `Ē_m` at a periodic field is the finite sum of the E-terms of `𝓡_m` over a fundamental domain

At the periodic extension of a torus field the E-term `(σ, X, e₀, x)` (`x ∈ Λ`, lifted) reads
`(384 |X| L⁴)⁻¹ E_X(θ_{x - e₀} U^σ)`; the sum over `x` is the sum over the translates, the sum over the
anchors `e₀ ∈ X` cancels `|X|`, and `E_∅ = 0`. So the sum is `Ē_m(U)` (09:23-25).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem projLink_phiL {L : ℕ+} (e₀ : Link (Torus L)) (y : Pt ℤ) (e : Link (Torus L)) :
    projLink L (Lib.Misc.phiL e₀ y e) = (e.1 - e₀.1 + proj L y, e.2) := by
  unfold Lib.Misc.phiL projLink
  refine Prod.ext ?_ rfl
  simp only [Lib.Misc.proj_add]
  congr 1
  funext k
  exact Lib.Torus.cast_liftBase e₀.1 e.1 k

theorem pull_periodic_comp_phiL {L : ℕ+} (σ : PointSym) (V : Field (Torus L) (SU N))
    (e₀ : Link (Torus L)) (x : Pt (Torus L)) :
    ((σ.toSym : Sym ℤ).pull (periodic L V)) ∘ Lib.Misc.phiL e₀ (liftPt x) =
      translate (x - e₀.1) ((σ.toSym : Sym (Torus L)).pull V) := by
  rw [← Lib.Torus.periodic_pull]
  funext e
  simp only [Function.comp_apply, periodic, projLink_phiL, Lib.Torus.proj_liftPt, translate]
  congr 2
  abel

variable (F : Flow K) (m : ℕ) (hm : F.Def m)

/-- The fundamental domain of the E-block. -/
abbrev EDom : Type :=
  (PointSym × {X : Finset (Link (Torus (F.side m))) // F.Retained m X}) ×
    (Link (Torus (F.side m)) × Pt (Torus (F.side m)))

theorem E_empty (U : Field (Torus (F.side m)) (SU N)) : (F.adm m hm).E ∅ U = 0 := by
  rw [(F.adm m hm).E_dep ∅ U 1 (by simp), (F.adm m hm).E_flat]

theorem sum_eCoef (σX : PointSym × {X : Finset (Link (Torus (F.side m))) // F.Retained m X})
    (y : Pt ℤ) (T : ℝ) (hT : σX.2.1 = ∅ → T = 0) :
    ∑ e₀ : Link (Torus (F.side m)), Lib.Misc.eCoef F m (σX, (e₀, y)) * T =
      ((Fintype.card PointSym : ℝ) * ((F.side m : ℕ) : ℝ) ^ 4)⁻¹ * T := by
  classical
  simp only [Lib.Misc.eCoef, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  by_cases h : σX.2.1 = ∅
  · rw [hT h]; simp
  · have hc : (σX.2.1.card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h)).ne'
    have hp : (Fintype.card PointSym : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have hL : (((F.side m : ℕ) : ℝ) ^ 4) ≠ 0 := by positivity
    field_simp

variable {c' : ℝ} {Cj' : ℕ → ℝ} (q : ℕ) (W : Fin (q + 1) → LocalAction N c' Cj')

theorem remTerm_E_periodic (k : EDom F m) (A : Field (Torus (F.side m)) (Lie N)) :
    F.remTerm m hm q W (Sum.inr (Sum.inl (k.1, (k.2.1, liftPt k.2.2)))) (periodic (F.side m) A) =
      Lib.Misc.eCoef F m (k.1, (k.2.1, liftPt k.2.2)) * (F.adm m hm).E k.1.2.1
        (translate (k.2.2 - k.2.1.1) ((k.1.1.toSym : Sym (Torus (F.side m))).pull
          (expField (F.βs m ^ (-(1 : ℝ) / 2) • A)))) := by
  rw [Lib.Misc.remTerm_inl_inr]
  unfold Lib.Misc.eG Lib.Misc.Gfun
  congr 2
  exact pull_periodic_comp_phiL k.1.1 (expField (F.βs m ^ (-(1 : ℝ) / 2) • A)) k.2.1 k.2.2

/-- **`Ē_m(exp(sA))` is the sum of the E-terms over the fundamental domain, at `per A`.** -/
theorem Ebar_eq_sum (A : Field (Torus (F.side m)) (Lie N)) :
    F.Ebar m hm (expField (F.βs m ^ (-(1 : ℝ) / 2) • A)) =
      ∑ k : EDom F m, F.remTerm m hm q W (Sum.inr (Sum.inl (k.1, (k.2.1, liftPt k.2.2))))
        (periodic (F.side m) A) := by
  classical
  simp only [remTerm_E_periodic]
  rw [Fintype.sum_prod_type]
  set U := expField (F.βs m ^ (-(1 : ℝ) / 2) • A)
  set κ := ((Fintype.card PointSym : ℝ) * ((F.side m : ℕ) : ℝ) ^ 4)⁻¹
  set T : PointSym × {X : Finset (Link (Torus (F.side m))) // F.Retained m X} → ℝ := fun σX =>
    ∑ t : Pt (Torus (F.side m)), (F.adm m hm).E σX.2.1
      (translate t ((σX.1.toSym : Sym (Torus (F.side m))).pull U))
  have hT : ∀ σX, σX.2.1 = ∅ → T σX = 0 := fun σX h => by
    simp only [T, h, E_empty, Finset.sum_const_zero]
  have h1 : ∀ σX : PointSym × {X : Finset (Link (Torus (F.side m))) // F.Retained m X},
      ∑ p : Link (Torus (F.side m)) × Pt (Torus (F.side m)),
        Lib.Misc.eCoef F m (σX, (p.1, liftPt p.2)) * (F.adm m hm).E σX.2.1
          (translate (p.2 - p.1.1) ((σX.1.toSym : Sym (Torus (F.side m))).pull U)) = κ * T σX := by
    intro σX
    rw [Fintype.sum_prod_type]
    have h2 : ∀ e₀ : Link (Torus (F.side m)), ∑ x : Pt (Torus (F.side m)),
        Lib.Misc.eCoef F m (σX, (e₀, liftPt x)) * (F.adm m hm).E σX.2.1
          (translate (x - e₀.1) ((σX.1.toSym : Sym (Torus (F.side m))).pull U)) =
        Lib.Misc.eCoef F m (σX, (e₀, 0)) * T σX := by
      intro e₀
      have hy : ∀ x : Pt (Torus (F.side m)), Lib.Misc.eCoef F m (σX, (e₀, liftPt x)) = Lib.Misc.eCoef F m (σX, (e₀, 0)) :=
        fun x => rfl
      simp only [hy]
      rw [← Finset.mul_sum]
      congr 1
      exact Equiv.sum_comp (Equiv.subRight e₀.1) (fun t => (F.adm m hm).E σX.2.1
          (translate t ((σX.1.toSym : Sym (Torus (F.side m))).pull U)))
    simp only [h2]
    exact sum_eCoef F m σX 0 (T σX) (hT σX)
  simp only [h1]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  unfold Flow.Ebar
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [T]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact Finset.sum_subtype (Finset.univ.filter (F.Retained m)) (by simp)
    (fun X => (F.adm m hm).E X (translate t ((σ.toSym : Sym (Torus (F.side m))).pull U)))

end YMFlow.M2.Proofs.Remainder
