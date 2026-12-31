module

public import YMFlow.M2.Proofs.CritField.Lat.Fix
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
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.Lib.SUChart.SUChart03
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import YMFlow.Paper.Defs.Formal
public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M1.Defs.Torus
public import YMFlow.Lib.Torus.Torus07
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical02
public import YMFlow.Lib.Critical.Critical03
import YMFlow.Lib.Critical.Critical05
public import YMFlow.Lib.Critical.Critical06
import YMFlow.Lib.Critical.Critical07
import YMFlow.Lib.Critical.Critical09
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc27
import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor10
import YMFlow.Lib.Taylor.Taylor30
import YMFlow.Lib.Torus.Torus04

/-!
# The terms of the family at the flat field

The first derivatives vanish (gauge invariance of the `a_X`; `ρ ≥ 0` for the block average terms) and the second
derivative of the term of the coarse link `f` is `T(f,e)T(f,e')` with the coefficients `T` of the linear average.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter

namespace YMFlow.M2.Proofs.CritField

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : Lib.Critical.SUFacts N c₁} {D : Lib.Critical.JetC K h} {L : Lib.Critical.Lat R Rc}

/-! ## The terms of the action -/

/-! ## The terms of the block average -/

/-- The coefficient `T(f,e)` of the linear average. -/
def QT (K : Construction N ε) (L : Lib.Critical.Lat R Rc) (f : Link Rc) (e : L.Fr) : ℝ :=
  TbarM K.b K.r K.R₀ K.ψ (fun g => if L.rdQ f g = e.1 then (1 : ℝ) else 0) ((0 : Pt ℤ), f.2)

theorem Tbar_single (f : Link Rc) (e : L.Fr) (X : Lie N) :
    Tbar K.b K.r K.R₀ K.ψ (extendZero (Lib.Taylor.XB K) (L.rdF (S := Lib.Taylor.XB K) (L.rdQ f) (lp.single ∞ e X)))
      ((0 : Pt ℤ), f.2) = QT K L f e • X := by
  rw [Lib.Misc.Tbar_local K f.2 _ (fun g => (if L.rdQ f g = e.1 then (1 : ℝ) else 0) • X) fun g hg => ?_]
  · rw [← TbarM_eq_Tbar, TbarM_smul]
    rfl
  · rw [Lib.Taylor.extendZero_mem _ hg, L.rdF_apply]
    by_cases ht : L.tree (L.rdQ f g)
    · rw [L.extF_tree _ ht, if_neg fun h' => e.2 (by rw [← h']; exact ht), zero_smul]
    · rw [L.extF_free _ ⟨_, ht⟩]
      by_cases h' : L.rdQ f g = e.1
      · have : (⟨L.rdQ f g, ht⟩ : L.Fr) = e := Subtype.ext h'
        rw [this, lp.single_apply_self, if_pos h', one_smul]
      · rw [lp.single_apply_ne (E := fun _ : L.Fr => Lie N) ∞ e X fun h2 => h' (congrArg Subtype.val h2), if_neg h',
          zero_smul]

/-- Polarisation of a second derivative which is a square. -/
theorem hess_polar {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (u v : E) (T : E → V) (hT : T (u + v) = T u + T v)
    (hq : ∀ w, w = u ∨ w = v ∨ w = u + v → iteratedFDeriv ℝ 2 f 0 ![w, w] = ‖T w‖ ^ 2) :
    iteratedFDeriv ℝ 2 f 0 ![u, v] = inner ℝ (T u) (T v) := by
  have h1 := hq u (Or.inl rfl)
  have h2 := hq v (Or.inr (Or.inl rfl))
  have h3 := hq (u + v) (Or.inr (Or.inr rfl))
  rw [← Lib.Taylor.hess_eq_iter] at h1 h2 h3 ⊢
  have hs : fderiv ℝ (fderiv ℝ f) 0 v u = fderiv ℝ (fderiv ℝ f) 0 u v :=
    (hf.isSymmSndFDerivAt (by simp)).eq v u
  simp only [map_add, add_apply] at h3
  rw [hT, norm_add_sq_real, h1, h2, hs] at h3
  linarith

/-- **The second derivatives of the terms of the block average.** -/
theorem D2_inr (f : Link Rc) (e e' : L.Fr) (X Y : Lie N) :
    (Lib.Critical.latFam K W D.KJ D.CQ L).D2 (.inr f) 0 (Lib.Critical.ιe (L.YP N) e' Y) (Lib.Critical.ιe (L.YP N) e X) =
      QT K L f e * QT K L f e' * inner ℝ Y X := by
  have hN : 0 < N := by have := K.two_le_N; omega
  rw [Lib.Critical.D2_jA (.inr f) (Lib.Critical.rH K L f) (Lib.Torus.Hq_contDiffAt K f.2) (Lib.Critical.tau_inr_jA f)]
  let T : Lib.Taylor.Cc K × Lie N → Lie N := fun w => Tbar K.b K.r K.R₀ K.ψ (extendZero (Lib.Taylor.XB K) w.1) ((0 : Pt ℤ), f.2)
  have hadd : ∀ a b : Lib.Taylor.Cc K × Lie N, T (a + b) = T a + T b := fun a b => by
    show Tbar _ _ _ _ (extendZero (Lib.Taylor.XB K) (a.1 + b.1)) _ = _
    have : extendZero (Lib.Taylor.XB K) (a.1 + b.1) = extendZero (Lib.Taylor.XB K) a.1 + extendZero (Lib.Taylor.XB K) b.1 := by
      funext g
      by_cases hg : g ∈ Lib.Taylor.XB K <;> simp [extendZero, hg]
    rw [this, ← TbarM_eq_Tbar, Lib.Misc.TbarM_add]
    rfl
  have h1 := hess_polar ((Lib.Torus.Hq_contDiffAt K f.2).of_le (by norm_num)) (Lib.Critical.rH K L f (lp.single ∞ e' Y))
    (Lib.Critical.rH K L f (lp.single ∞ e X)) T (hadd _ _) fun w hw => by
      have h2 : w = (w.1, 0) := by
                     rcases hw with rfl | rfl | rfl
                     · rfl
                     · rfl
                     · exact Prod.ext rfl (add_zero (0 : Lie N))
      rw [h2]
      exact Lib.Taylor.Hq_hess_zero K hN f.2 w.1
  rw [h1]
  have h3 : ∀ (e : L.Fr) (X : Lie N), T (Lib.Critical.rH K L f (lp.single ∞ e X)) = QT K L f e • X := fun e X =>
    Tbar_single f e X
  rw [h3, h3, real_inner_smul_left, real_inner_smul_right]
  ring

/-! ## The assumptions of `FlatData` -/

/-- The second derivative at the flat field from the part of the action. -/
theorem hk_zero {k : L.Fr → L.Fr → ℝ}
    (hk : ∀ (e e' : L.Fr) (X Y : Lie N), ∑' p, (Lib.Critical.latFam K W D.KJ D.CQ L).D2 (.inl p) 0 (Lib.Critical.ιe (L.YP N) e' Y)
      (Lib.Critical.ιe (L.YP N) e X) = k e e' * inner ℝ Y X) (e e' : L.Fr) (X Y : Lie N) :
    inner ℝ ((Lib.Critical.latFam K W D.KJ D.CQ L).hk 0 e e' Y) X =
      (k e e' + ∑' f, QT K L f e * QT K L f e') * inner ℝ Y X := by
  have hT := Lib.Critical.latFam_good K W D L
  have hs := hT.summable_D2_ιe (Lib.Critical.latFam_decay K W D L) (Lib.Critical.zero_mem D L) e e' X Y
  rw [hT.inner_hk (Lib.Critical.zero_mem D L), add_mul, ← hk e e' X Y, ← tsum_mul_right]
  refine (Summable.tsum_sum (hs.comp_injective Sum.inl_injective) (hs.comp_injective Sum.inr_injective)).trans ?_
  congr 1
  exact tsum_congr fun f => D2_inr f e e' X Y

end YMFlow.M2.Proofs.CritField
