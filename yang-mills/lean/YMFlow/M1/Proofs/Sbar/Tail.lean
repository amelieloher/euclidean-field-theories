module

public import YMFlow.M1.Proofs.Sbar.MixG
public import YMFlow.M1.Proofs.Sbar.Real
public import YMFlow.M1.Proofs.Sbar.Bound2
public import YMFlow.Lib.OneStep.OneStep04

@[expose] public section

noncomputable section

namespace YMFlow.M1.Sbar

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {L : ℕ+}

section
variable {c C : ℝ} {Cj : ℕ → ℝ} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
  (d : AdmissibleData N c C Cj L α H)

theorem tail_gen (f : Link (Torus L)) (i : ℕ) (hi : i ≤ 6) (r : ℝ) (hr0 : 0 ≤ r)
    (hr : ∀ X ∈ Lib.OneStep.Om L α, f ∈ X →
      1 ≤ r * (Real.exp (c * sdiam X / Real.log α ^ 2) * d.τ ^ i)) :
    ∑ X ∈ (Lib.OneStep.Om L α).filter (fun X => f ∈ X), supDeriv (d.E X) X i ≤
      ENNReal.ofReal (r * α ^ (-1 - c)) := by
  calc ∑ X ∈ (Lib.OneStep.Om L α).filter (fun X => f ∈ X), supDeriv (d.E X) X i
      ≤ ∑ X ∈ (Lib.OneStep.Om L α).filter (fun X => f ∈ X), ENNReal.ofReal r *
          (ENNReal.ofReal (Real.exp (c * sdiam X / Real.log α ^ 2) * d.τ ^ i) * supDeriv (d.E X) X i) := by
        refine Finset.sum_le_sum fun X hX => ?_
        obtain ⟨hX1, hX2⟩ := Finset.mem_filter.1 hX
        have h1 : 1 ≤ ENNReal.ofReal r * ENNReal.ofReal (Real.exp (c * sdiam X / Real.log α ^ 2) * d.τ ^ i) := by
          rw [← ENNReal.ofReal_mul hr0]
          exact ENNReal.one_le_ofReal.2 (hr X hX1 hX2)
        calc supDeriv (d.E X) X i = 1 * supDeriv (d.E X) X i := (one_mul _).symm
          _ ≤ (ENNReal.ofReal r * ENNReal.ofReal (Real.exp (c * sdiam X / Real.log α ^ 2) * d.τ ^ i)) *
              supDeriv (d.E X) X i := by gcongr
          _ = _ := by ring
    _ = ENNReal.ofReal r * ∑ X ∈ (Lib.OneStep.Om L α).filter (fun X => f ∈ X),
          ENNReal.ofReal (Real.exp (c * sdiam X / Real.log α ^ 2) * d.τ ^ i) * supDeriv (d.E X) X i := by
        rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal r * ∑ X ∈ Finset.univ.filter (fun X : Finset (Link (Torus L)) => f ∈ X),
          ENNReal.ofReal (Real.exp (c * sdiam X / Real.log α ^ 2) * d.τ ^ i) * supDeriv (d.E X) X i := by
        gcongr
        exact Finset.subset_univ _
    _ ≤ ENNReal.ofReal r * ENNReal.ofReal (α ^ (-1 - c)) := by
        gcongr
        exact d.E_bound f i hi
    _ = _ := (ENNReal.ofReal_mul hr0).symm

end

end YMFlow.M1.Sbar
