module

public import YMFlow.M1.Proofs.Sbar.Mix
public import YMFlow.Lib.OneStep.OneStep04

@[expose] public section

noncomputable section

namespace YMFlow.M1.Sbar

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ}

/-- The mixed derivatives of `Gfun` (Statement 2.9 applied to the omitted sum). -/
theorem mixed_G (hMix : _root_.YMFlow.Mixed.Stmt N) (j : ℕ) (hj1 : 1 ≤ j) (hj6 : j ≤ 6) :
    ∃ Cm : ℝ, 0 < Cm ∧ ∀ (L : ℕ+) (c C : ℝ) (Cj : ℕ → ℝ) (α : ℝ)
      (H : Field (Torus L) (SU N) → ℝ) (d : AdmissibleData N c C Cj L α H) (B : ℝ), 0 ≤ B →
      (∀ (f : Link (Torus L)) (i' : ℕ), i' ≤ 6 →
        ∑ X ∈ (Lib.OneStep.Om L α).filter (fun X => f ∈ X), supDeriv (d.E X) X i' ≤ ENNReal.ofReal B) →
      ∀ (es : Fin j → Link (Torus L)) (As : Fin j → Field (Torus L) (Lie N)),
        (∀ i, IsUnitFieldAt (es i) (As i)) → ∀ U : Field (Torus L) (SU N),
        |mixedDeriv (Lib.OneStep.Gfun d) As U| ≤ Cm * (j * B) := by
  obtain ⟨Cm, hCm, hBound, -, -⟩ := hMix j hj1
  refine ⟨Cm, hCm, fun L c C Cj α H d B hB0 hB es As hAs U => ?_⟩
  refine hBound (Torus L) Finset.univ (Lib.OneStep.Gfun d) (Gfun_dependsOn d) (Gfun_isCk d j hj6) es As hAs U
    (j * B) ?_
  intro i hi hij At hAt1 hAt0
  exact deriv_G_le d i j hi hij hj6 es At hAt1 hAt0 U B hB0 hB

end YMFlow.M1.Sbar
