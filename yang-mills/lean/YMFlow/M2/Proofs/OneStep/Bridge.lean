module

public import YMFlow.M2.Statements.Flow
import YMFlow.Lib.Misc.Misc12

/-!
# p.onestep, the jets of Step 1 (09:467-471)

The polynomials `P_j` of the function `Ψ` of p.comparison are, in Lean, the forms of the heat recursion
(`PjDerivZ`, built from `heatOut`). Step 1 of the proof of p.onestep needs that their coefficients are those
of the expansion of `Σ_h (β')^{1-h} W_{m+1,h}(exp(β_m^{-1/2}B))` (p.perturbative (iii), x.jetform). This file
derives that identity from l.output (`Output.PartSeries`: every block average is the series of the heat
recursion), p.perturbative (iii) (a block average with the reproduced coefficients, a field of `PertFlow`) and
x.jetform (`PartCoeff`).
-/

public section

namespace YMFlow.M2.Proofs.OneStep

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- **The heat recursion has the jets of the next actions** (Step 1 of p.onestep, 09:467-471, "By
Proposition p.perturbative(iii) the two functions … have the same expansion"): for `1 ≤ j ≤ 2q+1` and
the degrees `d` of `P_j`, the coordinate kernel of `G'` of weight `j` and degree `d` (`heatOut`, with
`K = D²W_{m,0}(1)` and the forms `D^lW_{m,h}(1)`) is the jet combination of the forms `D^lW_{m+1,h}(1)` with
the numbers `a_{m,h}`. From l.output (the block average is the series of the heat recursion, and it is
unique), p.perturbative (iii) and x.jetform. -/
theorem heatOut_eq_jetComb (hOut : Output.PartSeries N ε K) (hJ : JetForm.PartCoeff N)
    (Fd : PertFlow K q) (m : ℕ) (H : HaarChart N) {j d : ℕ} (hj : 1 ≤ j) (hjq : j ≤ 2 * q + 1)
    (hd1 : 1 ≤ d) (hd2 : d ≤ j + 2) (hpar : (j + 2 - d) % 2 = 0) (s : Fin d → Link ℤ × LieIdx N) :
    heatOut (gammaZ K (Fd.W m 0).kernel) (jZ K (Fd.W m 0).kernel)
        (seedZ K H q (actionForms (Fd.W m))) j d s =
      jetComb q (Fd.a m) (actionForms (Fd.W (m + 1))) j d (fun i => (s i).1)
        (fun i => lieBasis N (s i).2) := by
  obtain ⟨C, hC⟩ := Fd.isFlow.2.2.2.2.2.1
  obtain ⟨P, hBA, hP⟩ := Fd.isFlow.2.2.2.2.1 m
  have huniq := (hOut q Fd.c Fd.Cj (Fd.W m) ⟨C, hC m⟩ H).2.2 P hBA
  have h1 := hP j hjq d (fun i => (s i).1) (fun i => lieBasis N (s i).2)
  rw [hJ, huniq] at h1
  rw [← h1]
  have hw : d + 2 * ((j + 2 - d) / 2) - 2 = j := by omega
  unfold seriesForms GprimeZ
  rw [if_pos ⟨hd1, hd2, hpar⟩, if_neg (by omega), if_neg (by omega), hw, YMFlow.Lib.Misc.toForm_basis]

end YMFlow.M2.Proofs.OneStep
