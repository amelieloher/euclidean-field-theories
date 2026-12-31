module

public import YMFlow.M2.Statements.Main
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.Taylor.Taylor23

/-!
# BackstepM, helper: the degree of `𝒮_{m'}[s,ϱ]P`, and the case `N < 2`

`(P∘𝒲)_k` has degree at most `d + k` (l.treepoly (i)) and `⟨f⟩^{(m')}_j` raises the degree by at most
`j` (x.formalz, 12:125), so `𝒮_{m'}[s,ϱ]P` has degree at most `d + n` (12:131-135). For `N < 2` the Lie
algebra is zero: every kernel of positive degree lives on an empty type.
-/

public section

namespace YMFlow.M2.Proofs.BackstepM

open YMFlow M2

variable {N : ℕ} {ε : ℝ} {K' : Construction N ε}

theorem isEmpty_lieIdx (hN : N < 2) : IsEmpty (LieIdx N) := by
  have h : Module.finrank ℝ (Lie N) = 0 := by
    rw [YMFlow.Lib.SUChart.finrank_lie]
    interval_cases N <;> rfl
  unfold LieIdx
  rw [h]
  exact Fin.isEmpty'

/-- For `N < 2` every polynomial is constant. -/
theorem degLE_of_lt_two (hN : N < 2) (P : ZPoly N) (D : ℕ) : P.DegLE D := by
  intro l hl
  haveI := isEmpty_lieIdx hN
  funext s
  exact ((IsEmpty.false (s ⟨0, by omega⟩).2)).elim

/-- The degree of `(P∘𝒲)_k`, also for `N < 2`. -/
theorem compWPoly_degLE (hTP : TreePolyN.Stmt N) {ν : ℝ} (hν : 0 < ν) {d : ℕ} (k : ℕ)
    {P : ZPoly N} (hd : P.DegLE d) (hS : P.IsSymm) (hP : ZPoly.wnorm ν P ≠ ⊤) :
    (compWPoly P k).DegLE (d + k) := by
  by_cases hN : N < 2
  · exact degLE_of_lt_two hN _ _
  · obtain ⟨C, -, hC⟩ := (hTP (by omega)).1 ν hν d k
    exact (hC P hd hS hP).2.1

/-- **The degree of `𝒮_{m'}[s,ϱ]P`** (12:131-135): at most `d + n`. -/
theorem stepMap_degLE (hTP : TreePolyN.Stmt N) (hFZ : FormalZ.PartAlg (N := N) (ε := ε) K')
    {c : ℝ} {Cj : ℕ → ℝ} (H : HaarChart N) (n : ℕ) (W : ℕ → Fin (n + 1) → LocalAction N c Cj)
    (m' : ℕ) (s ϱ : ℝ) {ν : ℝ} (hν : 0 < ν) {d : ℕ} {P : ZPoly N} (hd : P.DegLE d)
    (hS : P.IsSymm) (hP : ZPoly.wnorm ν P ≠ ⊤) :
    (stepMap K' H n W m' s ϱ P).DegLE (d + n) := by
  intro D hD
  funext x
  simp only [stepMap, Pi.zero_apply]
  refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun j hj => ?_
  have hk' := Finset.mem_range.1 hk
  have hj' := Finset.mem_range.1 hj
  have h1 := compWPoly_degLE hTP hν k hd hS hP
  have h2 := (hFZ c Cj n W H m' (compWPoly P k) (d + k) j).1 h1
  rw [h2 D (by omega)]
  simp

end YMFlow.M2.Proofs.BackstepM
