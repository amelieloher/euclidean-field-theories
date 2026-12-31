module

public import YMFlow.M3.Proofs.Reduction.Mc
public import YMFlow.M3.Proofs.Reduction.Asm
public import YMFlow.M3.Proofs.Reduction.Brg
public import YMFlow.M3.Statements.Slope
public import YMFlow.M3.Statements.Joint

/-!
# l.reduction, helper: the variation by `(χ_R𝒢̇ - 𝒢^χ, χ_R𝒩̇ - 𝒩^χ)` vanishes

`χ_R𝒢̇ - 𝒢^χ = χ_R(𝒢̇ + 𝒟ℳ̇ + ℳ̇*𝒟*) - 𝒟(χ_Rℳ̇) - (χ_Rℳ̇)*𝒟*` and `χ_R𝒩̇ - 𝒩^χ = χ_R𝒩̇ + (χ_Rℳ̇)𝒦`
(`chiG_sub`, `chiN_sub`): the variation splits into the one of l.planes, which vanishes, and the gauge variation by
`χ_Rℳ̇` of l.ward, which is the trace of the tadpole against `wardBg`, zero since the tadpole of a pair vanishes
(`fv_zero`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ}

section Alg

variable {S S' S'' : Type}

theorem cutoff_adj {dS : SiteData S} {dS' : SiteData S'} {ψ : (Dir → ℝ) → ℝ} (hψ : ∀ y, ψ (-y) = ψ y)
    (F : TKer N S S') : (F.cutoff dS dS' ψ).adj = F.adj.cutoff dS' dS ψ := by
  funext n s' s
  simp only [TKer.adj, TKer.cutoff, Matrix.transpose_smul]
  rw [← hψ, neg_sub]

theorem cutoff_add {dS : SiteData S} {dS' : SiteData S'} {ψ : (Dir → ℝ) → ℝ} (F G : TKer N S S') :
    (F + G).cutoff dS dS' ψ = F.cutoff dS dS' ψ + G.cutoff dS dS' ψ := by
  funext n s s'; simp [TKer.cutoff, smul_add]

end Alg

/-- `χ_R𝒢̇ - 𝒢^χ = χ_R(𝒢̇ + 𝒟ℳ̇ + ℳ̇*𝒟*) - 𝒟(χ_Rℳ̇) - (χ_Rℳ̇)*𝒟*`. -/
theorem chiG_sub (χ : ℝ → ℝ) (X : Lie N) (R : ℝ) :
    (GdotKer X).cutoff linkSites linkSites (chiR χ R) - GchiKer χ X R =
      (GdotKer X + (Dker0 X).mul (MdotKer X) + (MdotKer X).adj.mul (Dker0 X).adj).cutoff linkSites linkSites
        (chiR χ R) +
      (-((Dker0 X).mul ((MdotKer X).cutoff ptSites linkSites (chiR χ R))) -
        ((MdotKer X).cutoff ptSites linkSites (chiR χ R)).adj.mul (Dker0 X).adj) := by
  have h1 := Lib.SUChart.adj_mul_Kernels (Dker0 X) ((MdotKer X).cutoff ptSites linkSites (chiR χ R))
  have h2 : (((Dker0 X).mul (MdotKer X)).cutoff linkSites linkSites (chiR χ R)).adj =
      ((MdotKer X).adj.mul (Dker0 X).adj).cutoff linkSites linkSites (chiR χ R) := by
    rw [cutoff_adj (chiR_neg χ R), Lib.SUChart.adj_mul_Kernels]
  simp only [GchiKer, Lib.SUChart.adj_sub, h1, h2, cutoff_add]
  abel

/-- `χ_R𝒩̇ - 𝒩^χ = χ_R𝒩̇ + (χ_Rℳ̇)𝒦`. -/
theorem chiN_sub {c' : ℝ} {Cj' : ℕ → ℝ} (W0 : LocalTerms N c' Cj') (χ : ℝ → ℝ) (X : Lie N) (R : ℝ) :
    (NdotKer X).cutoff ptSites linkSites (chiR χ R) - NchiKer W0 χ X R =
      (NdotKer X).cutoff ptSites linkSites (chiR χ R) +
        ((MdotKer X).cutoff ptSites linkSites (chiR χ R)).mul (Kker W0 X) := by
  rw [NchiKer, sub_neg_eq_add]

theorem coefProd_zero_left (g : Fin 3 → ℝ) (n : ℕ) : coefProd ![(0 : Fin 3 → ℝ), g] n = 0 := by
  simp [coefProd, Fin.prod_univ_two]

variable {ε : ℝ} {K : Construction N ε}

/-- **The variation by `(χ_R𝒢̇ - 𝒢^χ, χ_R𝒩̇ - 𝒩^χ)` vanishes** at `t²` (l.planes, l.ward, l.polygen). -/
theorem fv_zero (hW : M3.Ward.Stmt N ε K) (hP : M3.PolyGen.Stmt N ε K) (hPl : M3.Planes.Stmt N ε K) {q : ℕ}
    (hq : 2 ≤ q) (Fd : M2.PertFlow K q) {χ : ℝ → ℝ} (hχ : IsCutoff χ) {G : ℝ → TKer N (Link ℤ) (Link ℤ)}
    {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} {X : Lie N} (hX : ‖X‖ = 1) (hF : IsFundSol (Fd.Winf 0).toLocalTerms X G S)
    (H : HaarChart N) {R : ℝ} (hR : 2 ≤ R) :
    VI.Inner (Fd.Winf 0).toLocalTerms (Fd.Winf 1).toLocalTerms H X (G R) (nOf X (S R)) ∧
    VI.FV (vOne (Fd.Winf 0).toLocalTerms (Fd.Winf 1).toLocalTerms H X) (Lib.Ward.tl (G R).labFF)
      (Lib.Ward.tl ((GdotKer X).cutoff linkSites linkSites (chiR χ R) - GchiKer χ X R).labFF) (Lib.Ward.tl (nOf X (S R)).labGF)
      (Lib.Ward.tl ((NdotKer X).cutoff ptSites linkSites (chiR χ R) - NchiKer (Fd.Winf 0).toLocalTerms χ X R).labGF) 2 =
      0 := by
  have hpair := Lib.Ward.isPair_fund hF (Fd.Winf 1).toLocalTerms hR
  obtain ⟨hT, -, -, -, hWd, -⟩ := hW q hq Fd X hX H
  obtain ⟨hA, -, hM⟩ := hWd (G R) (nOf X (S R)) hpair
  have hin := VI.inner_of _ _ H X (G R) (nOf X (S R)) hA
  have hPg := hP q (by omega) Fd X hX
  obtain ⟨hv, he⟩ := (hM _ (pairSymm_Mc hχ R hPg.1)).2.2.2.2 (rapid_Mc hχ (by linarith))
  obtain ⟨hv2, hp2⟩ := hPl q hq Fd X hX H χ hχ G S hF R hR
  refine ⟨hin, ?_⟩
  obtain ⟨s1, s3⟩ := VI.sm_of_varAbs (dG := (GdotKer X + (Dker0 X).mul (MdotKer X) +
    (MdotKer X).adj.mul (Dker0 X).adj).cutoff linkSites linkSites (chiR χ R))
    (dN := (NdotKer X).cutoff ptSites linkSites (chiR χ R)) hin hv2
  obtain ⟨s2, s4⟩ := VI.sm_of_varAbs (dG := -((Dker0 X).mul ((MdotKer X).cutoff ptSites linkSites (chiR χ R))) -
    ((MdotKer X).cutoff ptSites linkSites (chiR χ R)).adj.mul (Dker0 X).adj)
    (dN := ((MdotKer X).cutoff ptSites linkSites (chiR χ R)).mul (Kker (Fd.Winf 0).toLocalTerms X)) hin hv
  have e1 : Lib.Ward.tl ((GdotKer X).cutoff linkSites linkSites (chiR χ R) - GchiKer χ X R).labFF =
      fun i j => Lib.Ward.tl ((GdotKer X + (Dker0 X).mul (MdotKer X) + (MdotKer X).adj.mul (Dker0 X).adj).cutoff linkSites
        linkSites (chiR χ R)).labFF i j +
        Lib.Ward.tl (-((Dker0 X).mul ((MdotKer X).cutoff ptSites linkSites (chiR χ R))) -
          ((MdotKer X).cutoff ptSites linkSites (chiR χ R)).adj.mul (Dker0 X).adj).labFF i j := by
    rw [chiG_sub]; rfl
  have e2 : Lib.Ward.tl ((NdotKer X).cutoff ptSites linkSites (chiR χ R) - NchiKer (Fd.Winf 0).toLocalTerms χ X R).labGF =
      fun i j => Lib.Ward.tl ((NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF i j +
        Lib.Ward.tl (((MdotKer X).cutoff ptSites linkSites (chiR χ R)).mul (Kker (Fd.Winf 0).toLocalTerms X)).labGF i j := by
    rw [chiN_sub]; rfl
  rw [e1, e2, VI.fv_add s1 s2 s3 s4, Lib.Ward.T3.add_apply, ← VI.var_eq hin _ _ s1 s3, ← VI.var_eq hin _ _ s2 s4]
  refine (congrArg₂ (· + ·) hp2 ((he 2).trans ((tsum_congr fun c => ?_).trans tsum_zero))).trans (add_zero 0)
  have h0 : (fun m => (oneLattice (Fd.Winf 0).toLocalTerms (Fd.Winf 1).toLocalTerms H X).tadpole (G R).lab
      (nOf X (S R)).lab ((oneLattice (Fd.Winf 0).toLocalTerms (Fd.Winf 1).toLocalTerms H X).cell c) m) = 0 :=
    funext fun m => hT _ _ hpair _ m
  rw [h0]
  exact coefProd_zero_left _ _

end YMFlow.M3.Proofs.Reduction
