module

public import YMFlow.M3.Proofs.Reduction.Dr

/-!
# l.reduction, helper: the lemma for one unit vector

For one `X` with `IsFundSol`: the absolute convergence, and for every `k` one constant for all Haar charts.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- **l.reduction for one unit vector.** -/
theorem fixedX (hW : M3.Ward.Stmt N ε K) (hP : M3.PolyGen.Stmt N ε K) (hPl : M3.Planes.Stmt N ε K) {q : ℕ}
    (hq : 2 ≤ q) (Fd : M2.PertFlow K q) {χ : ℝ → ℝ} (hχ : IsCutoff χ) (G : ℝ → TKer N (Link ℤ) (Link ℤ))
    (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (X : Lie N) (hX : ‖X‖ = 1) (hF : IsFundSol (Fd.Winf 0).toLocalTerms X G S) :
    let W0 := (Fd.Winf 0).toLocalTerms
    let Sp := oneLatticePhi W0 X
    let chiG := fun R => (GdotKer X).cutoff linkSites linkSites (chiR χ R)
    let chiN := fun R => (NdotKer X).cutoff ptSites linkSites (chiR χ R)
    let red := fun R : ℝ =>
      functionalPsi W0 X (fun x => -2 * chiBr χ R 1 x) (G R) (nOf X (S R)) 2 +
        functionalPsiVar W0 X (chiR χ R) (G R) (nOf X (S R)) (GdotKer X) (NdotKer X) 2 -
        functionalPsiVar W0 X (fun _ => 1) (G R) (nOf X (S R)) (chiG R) (chiN R) 2 +
        functionalPsiVar W0 X (fun _ => 1) (G R) (nOf X (S R)) (GchiKer χ X R) (NchiKer W0 χ X R) 2
    (∀ R : ℝ, 2 ≤ R →
      Sp.PsiAbsConv (fun x => -2 * chiBr χ R 1 x) (G R).labFF (nOf X (S R)).labGF ∧
      Sp.PsiVarAbsConv (chiR χ R) (G R).labFF (nOf X (S R)).labGF (GdotKer X).labFF (NdotKer X).labGF ∧
      Sp.PsiVarAbsConv (fun _ => 1) (G R).labFF (nOf X (S R)).labGF (chiG R).labFF (chiN R).labGF ∧
      Sp.PsiVarAbsConv (fun _ => 1) (G R).labFF (nOf X (S R)).labGF (GchiKer χ X R).labFF
        (NchiKer W0 χ X R).labGF) ∧
    ∀ k : ℕ, ∃ Ck : ℝ, ∀ H : HaarChart N, ∃ D : ℝ → ℝ,
      (∀ R : ℝ, 2 ≤ R → HasDerivWithinAt (fun r => functionalF W0 (Fd.Winf 1).toLocalTerms H X χ
        (Real.exp r) (G (Real.exp r)) (nOf X (S (Real.exp r))) 2) (D R) (Set.Ici (Real.log 2)) (Real.log R)) ∧
      ∀ R : ℝ, 2 ≤ R → |D R - red R| ≤ Ck * R ^ (-(k : ℝ)) := by
  intro W0 Sp chiG chiN red
  have hPg := hP q (by omega) Fd X hX
  refine ⟨fun R hR => part1 (Fd.Winf 1).toLocalTerms hF hχ hPg.1 hR, fun k => ?_⟩
  obtain ⟨Ck, hCk⟩ := est (Fd.Winf 1).toLocalTerms hF hχ hPg.1 hPg.2.2.1 k
  refine ⟨Ck, fun H => ⟨fun R =>
    (VI.dL (vOne W0 (Fd.Winf 1).toLocalTerms H X) (Lib.Ward.tl (G R).labFF) (Lib.Ward.tl (GdotKer X).labFF) (Lib.Ward.tl (nOf X (S R)).labGF)
        (Lib.Ward.tl (NdotKer X).labGF) +
      VI.PsiT (vOne W0 (Fd.Winf 1).toLocalTerms H X) (fun x => -2 * chiBr χ R 1 x) (Lib.Ward.tl (G R).labFF)
        (Lib.Ward.tl (nOf X (S R)).labGF) +
      VI.PsiVT (vOne W0 (Fd.Winf 1).toLocalTerms H X) (chiR χ R) (Lib.Ward.tl (G R).labFF) (Lib.Ward.tl (GdotKer X).labFF)
        (Lib.Ward.tl (nOf X (S R)).labGF) (Lib.Ward.tl (NdotKer X).labGF)) 2,
    fun R hR => deriv_F (Fd.Winf 1).toLocalTerms hF hχ H hR, fun R hR => ?_⟩⟩
  obtain ⟨hin, hfv⟩ := fv_zero hW hP hPl hq Fd hχ hX hF H hR
  exact (congrArg abs (red_eq (Fd.Winf 1).toLocalTerms hF hχ hPg.1 H hR hin hfv)).le.trans (hCk H R hR)

end YMFlow.M3.Proofs.Reduction
