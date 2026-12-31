module

public import YMFlow.M1.Proofs.Sbar.FamAff
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.Torus.Torus08
import YMFlow.Lib.Torus.Torus11

@[expose] public section

noncomputable section

namespace YMFlow.M1.Sbar

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {L : ℕ+}

section
variable {c C : ℝ} {Cj : ℕ → ℝ} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
  (d : AdmissibleData N c C Cj L α H)

theorem E_empty (V : Field (Torus L) (SU N)) : d.E ∅ V = 0 := by
  have := d.E_dep ∅ V 1 (fun e he => by simp at he)
  rw [this]
  exact d.E_flat ∅

theorem tsum_eY (V : Field ℤ (SU N)) :
    ∑' Y : Finset (Link ℤ), eY d.E α Y V = Lib.OneStep.fac L * ∑ p ∈ idx L α, tm d.E p V := by
  have h1 : ∀ Y : Finset (Link ℤ), eY d.E α Y V =
      Lib.OneStep.fac L * ∑ p ∈ idx L α, if Y = key p then tm d.E p V else 0 := by
    intro Y
    unfold eY
    rw [Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [eq_comm]
  simp_rw [h1]
  rw [tsum_mul_left]
  congr 1
  rw [Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl fun p _ => ?_
    exact (hasSum_ite_eq (key p) (tm d.E p V)).tsum_eq
  · intro p _
    exact (hasSum_ite_eq (key p) (tm d.E p V)).summable

theorem sum_tm_x (p : PointSym × Finset (Link (Torus L))) (U : Field (Torus L) (SU N)) :
    ∑ x : Pt (Torus L), tm d.E p (translate (liftPt x) (periodic L U)) =
      ∑ t : Pt (Torus L), d.E p.2 (translate t ((p.1.toSym : Sym (Torus L)).pull U)) := by
  have h1 : ∀ x : Pt (Torus L), tm d.E p (translate (liftPt x) (periodic L U)) =
      d.E p.2 (translate (Lib.Torus.apEquiv L p.1 x - (anc p.2).1) ((p.1.toSym : Sym (Torus L)).pull U)) := by
    intro x
    unfold tm
    rw [Lib.Torus.pull_translate_periodic]
    exact et_torusTerm d.E p.2 _ _
  simp_rw [h1]
  exact Equiv.sum_comp ((Lib.Torus.apEquiv L p.1).trans (Equiv.subRight (anc p.2).1))
    (fun t => d.E p.2 (translate t ((p.1.toSym : Sym (Torus L)).pull U)))

theorem torus_sum (U : Field (Torus L) (SU N)) :
    Lib.OneStep.fac L * ∑ t : Pt (Torus L), ∑ σ : PointSym, ∑ X ∈ Finset.univ.filter (Lib.OneStep.Ret L α),
                    d.E X (translate t ((σ.toSym : Sym (Torus L)).pull U)) =
      ∑ x : Pt (Torus L), ∑' Y : Finset (Link ℤ),
                    torusTerm (eY d.E α Y) x U := by
  have h1 : ∀ x : Pt (Torus L), ∑' Y : Finset (Link ℤ), torusTerm (eY d.E α Y) x U =
      Lib.OneStep.fac L * ∑ p ∈ idx L α, tm d.E p (translate (liftPt x) (periodic L U)) := fun x =>
    tsum_eY d _
  simp_rw [h1]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Pt (Torus L)))) (t := idx L α)]
  simp_rw [sum_tm_x d]
  unfold idx
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases hr : Lib.OneStep.Ret L α X
  · by_cases hn : X.Nonempty
    · simp [hr, hn]
    · have : X = ∅ := Finset.not_nonempty_iff_eq_empty.1 hn
      subst this
      simp [E_empty]
  · simp [hr]

end

end YMFlow.M1.Sbar
