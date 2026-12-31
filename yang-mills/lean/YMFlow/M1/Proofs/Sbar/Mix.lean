module

public import YMFlow.M1.Proofs.Sbar.Reduce2
public import YMFlow.M1.Proofs.Sbar.PartA
public import YMFlow.M1.Statements.Basics
public import YMFlow.Lib.OneStep.OneStep04
import YMFlow.Lib.Resolvent.Resolvent04
import YMFlow.Lib.Taylor.Taylor09

@[expose] public section

noncomputable section

namespace YMFlow.M1.Sbar

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {L : ℕ+}

section
variable {c C : ℝ} {Cj : ℕ → ℝ} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
  (d : AdmissibleData N c C Cj L α H)

theorem Gfun_isCk (j : ℕ) (hj : j ≤ 6) :
    IsCk (j : WithTop ℕ∞) (Lib.OneStep.Gfun d) (Finset.univ : Finset (Link (Torus L))) := by
  intro U
  have h : chart (Lib.OneStep.Gfun d) Finset.univ U = fun a => Lib.OneStep.fac L *
      ∑ q ∈ (Finset.univ : Finset (Pt (Torus L) × PointSym)) ×ˢ Lib.OneStep.Om L α,
        chart (fun V => d.E q.2 ((Lib.OneStep.Th L q.1).pull V)) Finset.univ U a := by
    funext a
    simp [chart, Lib.OneStep.Gfun]
  rw [h]
  refine contDiffAt_const.mul (ContDiffAt.sum fun q _ => ?_)
  have hdep := d.E_dep q.2
  have := Lib.Resolvent.isCk_restrict (Finset.subset_univ _) (Lib.Taylor.dependsOn_pull' (Lib.OneStep.Th L q.1) hdep)
    (Lib.Taylor.isCk_pull' (Lib.OneStep.Th L q.1) hdep (d.E_smooth q.2))
  exact (this U).of_le (by exact_mod_cast hj)

theorem Gfun_dependsOn : DependsOn (Lib.OneStep.Gfun d) ((Finset.univ : Finset (Link (Torus L))) : Set (Link (Torus L))) := by
  intro U U' h
  have : U = U' := funext fun e => h e (Finset.mem_coe.2 (Finset.mem_univ e))
  rw [this]

end

end YMFlow.M1.Sbar
