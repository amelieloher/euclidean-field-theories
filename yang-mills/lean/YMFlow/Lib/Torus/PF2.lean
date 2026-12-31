module

public import YMFlow.M2.Statements.Linear
public import YMFlow.Lib.Torus.PF1

/-!
# YMFlow.Lib.Torus.PF2

Shared with M4-M6 QuadApprox, moved unchanged except for the namespace,
from `YMFlow.M456.Proofs.LinearSolution` (`LinearSolution/Consts.lean`): `kdata_of_body`, the clauses `KData` from
the `Body` of l.km.
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Torus

section

open MeasureTheory Matrix Polynomial YMFlow.Lib.Torus YMFlow.Lib.Misc

theorem kdata_of_body {c ν C : ℝ} {Kk : Kern} {G : (Dir → ℝ) → Matrix Dir Dir ℂ} (hc : 0 < c)
    (hν : 0 < ν) (hC : 0 < C) (hB : M2.KmAll.Body c ν C Kk G) (hop : Kk.opNormL2 ≠ ⊤) :
    KData Kk c C c⁻¹ := by
  obtain ⟨hG, hcl, -, hsym, ⟨Kc, Kh, -, -, hbd, -, hreal⟩, -, -, -, hint, hdom⟩ := hB
  refine ⟨hc, hC.le, kgood_of_inClass hc hν hcl, hop, fun k hk hk0 => ?_, hint⟩
  have hs : hsq k ≠ 0 := (hsq_pos hk hk0).ne'
  obtain ⟨e1, e2, -, e4⟩ := hG k hs
  obtain ⟨-, d2, d3⟩ := hdom k hk hk0
  obtain ⟨s1, s2, -⟩ := hsym k
  have hm : mnorm (Kk.symbolK k) ≤ C := by
    rw [← (hreal k).1]
    exact (hbd _ fun α => by simp only [realK, Complex.ofReal_im, abs_zero]; positivity).2
  exact ⟨G k, ⟨hvec_ne_zero hk hk0, hc, symbolK_herm hcl.isSymm hcl.transInv k, d2, d3, e1, e2, e4,
    s1, s2, hm⟩⟩

end

end YMFlow.Lib.Torus
