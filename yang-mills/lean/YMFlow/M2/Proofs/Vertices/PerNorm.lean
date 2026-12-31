module
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Statements.Laws
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Projection
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.M2.Statements.Heat
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Paper.Defs.S8Heat
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import YMFlow.Paper.Defs.S8
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Defs.GaussStep
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import YMFlow.Lib.Torus.Torus10
import YMFlow.Lib.LatticeSym.LatticeSym03
import YMFlow.Lib.Taylor.Taylor10

/-!
# Vertices: positions on the torus and on `ℤ⁴`

The torus distance of the projections is at most the distance in `ℤ⁴`; the positions of the slots of `ℤ⁴` move by
`L_f v` under the periods.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Vertices

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {Lc Lf : ℕ+}

theorem posT_of_liftOf (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) (Q : FineZ K.b ⊕ Link ℤ)
    (P : FreeT K.b Lf ⊕ Link (Torus Lc)) (h : Lib.Torus.LiftOf K.b Lc Lf Q P) :
    posT K.b Lc Lf P = proj Lf (posZ K.b Q) := by
  rcases Q with x' | c' <;> rcases P with x | c <;> simp only [Lib.Torus.LiftOf, Sum.map_inl, Sum.map_inr,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, id] at h
  · show x.1.1 = proj Lf x'.1.1
    rw [← h]; rfl
  · show coarsePosT K.b Lf c.1 = proj Lf (coarseZ K.b c'.1)
    rw [← h]
    funext k
    simp only [coarsePosT, projLink, proj, coarseZ]
    rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast
    rw [ZMod.val_intCast]
    refine ⟨c'.1 k / (Lc : ℕ), ?_⟩
    rw [hL]
    push_cast
    have := Int.emod_add_mul_ediv (c'.1 k) ((Lc : ℕ) : ℤ)
    linear_combination (-(K.b : ℤ)) * this

theorem posDiam_T_le (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) {d : ℕ}
    (es : Fin d → FreeT K.b Lf ⊕ Link (Torus Lc)) (es' : Fin d → FineZ K.b ⊕ Link ℤ)
    (h : ∀ k, Lib.Torus.LiftOf K.b Lc Lf (es' k) (es k)) :
    posDiam (posT K.b Lc Lf) es ≤ posDiam (posZ K.b) es' := by
  unfold posDiam
  refine Finset.sup_le fun st _ => ?_
  rw [posT_of_liftOf K hL _ _ (h st.1), posT_of_liftOf K hL _ _ (h st.2)]
  exact (Lib.LatticeSym.pdist_proj_le _ _ _).trans (Finset.le_sup (f := fun st : Fin d × Fin d =>
    pdist (posZ K.b (es' st.1)) (posZ K.b (es' st.2))) (Finset.mem_univ st))

theorem posZ_slotShift (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) (v : Pt ℤ) (p : FineZ K.b ⊕ Link ℤ) :
    posZ K.b (Lib.Torus.slotShift K.b Lc Lf ⟨Lc, hL⟩ v p) = posZ K.b p + ((Lf : ℕ) : ℤ) • v := by
  rcases p with x | c
  · rfl
  · funext k
    show (K.b : ℤ) * (c.1 k + ((Lc : ℕ) : ℤ) * v k) = (K.b : ℤ) * c.1 k + ((Lf : ℕ) : ℤ) * v k
    rw [hL]; push_cast; ring

theorem posDiam_shift (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) (v : Pt ℤ) {d : ℕ}
    (es : Fin d → FineZ K.b ⊕ Link ℤ) :
    posDiam (posZ K.b) (fun k => Lib.Torus.slotShift K.b Lc Lf ⟨Lc, hL⟩ v (es k)) = posDiam (posZ K.b) es := by
  unfold posDiam
  congr 1
  funext st
  rw [posZ_slotShift K hL, posZ_slotShift K hL, Lib.Taylor.pdist_add_right]

theorem perInv_apply (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) {d : ℕ}
    (F : MKern (FineZ K.b) (Link ℤ) N d) (hF : PerInv K.b Lc Lf F) (v : Pt ℤ)
    (s : Fin d → MSlot (FineZ K.b) (Link ℤ) N) :
    F (fun k => (Lib.Torus.slotShift K.b Lc Lf ⟨Lc, hL⟩ v (s k).1, (s k).2)) = F s :=
  hF v s _ fun k => ⟨rfl, by rcases (s k).1 with x | c <;> rfl⟩

end YMFlow.M2.Proofs.Vertices
