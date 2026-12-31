module

public import YMFlow.M3.Proofs.Annulus.GNchi
public import YMFlow.M3.Proofs.Annulus.VarCubic
public import YMFlow.M3.Proofs.Annulus.CubicMain
public import YMFlow.M3.Proofs.Annulus.Assemble

/-!
# l.annulus, helper: the right side of (e.reduction) as a sum of graphs (B:828-834, B:952-955)

`redW` is `redF` for any `W0`; `red_split`: with the summability of l.reduction, `redW` is
`-(1/12)(cubic main + Σ_b varied cubic) + ½(ghost main + dot differences + the three ghosts of 𝒩^χ, 𝒢^χ)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart MeasureTheory
open YMFlow.Lib.Ward (T3 tT)

variable {N : ℕ} {χ : ℝ → ℝ} {c' : ℝ} {Cj' : ℕ → ℝ}

/-- `redF` for a general `W0`. -/
def redW (W0 : LocalTerms N c' Cj') (χ : ℝ → ℝ) (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ))
    (X : Lie N) (R : ℝ) : ℝ :=
  functionalPsi W0 X (fun x => -2 * chiBr χ R 1 x) (G R) (M3.nOf X (S R)) 2 +
    functionalPsiVar W0 X (chiR χ R) (G R) (M3.nOf X (S R)) (GdotKer X) (M3.NdotKer X) 2 -
    functionalPsiVar W0 X (fun _ => 1) (G R) (M3.nOf X (S R)) ((GdotKer X).cutoff linkSites linkSites (chiR χ R))
      ((M3.NdotKer X).cutoff ptSites linkSites (chiR χ R)) 2 +
    functionalPsiVar W0 X (fun _ => 1) (G R) (M3.nOf X (S R)) (GchiKer χ X R) (NchiKer W0 χ X R) 2

lemma redF_eq {ε : ℝ} {K : Construction N ε} {q : ℕ} (Fd : M2.PertFlow K q) (χ : ℝ → ℝ)
    (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (X : Lie N) (R : ℝ) :
    redF Fd χ G S X R = redW (Fd.Winf 0).toLocalTerms χ G S X R := rfl

/-- The summability of l.reduction at `R`. -/
def ConvR (W0 : LocalTerms N c' Cj') (χ : ℝ → ℝ) (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ))
    (X : Lie N) (R : ℝ) : Prop :=
  (oneLatticePhi W0 X).PsiAbsConv (fun x => -2 * chiBr χ R 1 x) (G R).labFF (M3.nOf X (S R)).labGF ∧
  (oneLatticePhi W0 X).PsiVarAbsConv (chiR χ R) (G R).labFF (M3.nOf X (S R)).labGF (GdotKer X).labFF
    (M3.NdotKer X).labGF ∧
  (oneLatticePhi W0 X).PsiVarAbsConv (fun _ => 1) (G R).labFF (M3.nOf X (S R)).labGF
    ((GdotKer X).cutoff linkSites linkSites (chiR χ R)).labFF ((M3.NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF ∧
  (oneLatticePhi W0 X).PsiVarAbsConv (fun _ => 1) (G R).labFF (M3.nOf X (S R)).labGF (GchiKer χ X R).labFF
    (NchiKer W0 χ X R).labGF

section Lst

variable (W : LocalTerms N c' Cj') (X : Lie N) (ψ : (Dir → ℝ) → ℝ) (A B : TKer N (Link ℤ) (Link ℤ)) (n : Fin 3)
  (p : (Dir × LieIdx N) × (Fin 5 → FLab N))

lemma cs0 : (oneLatticePhi W X).cubicSummand ψ A.labFF B.labFF B.labFF n p = xSummand W X ψ (fun _ => lst 0 A B) n p := by
  rw [← cubicSummand_lst, lst_self, lst_ne (by decide : (1 : Fin 3) ≠ 0), lst_ne (by decide : (2 : Fin 3) ≠ 0)]

lemma cs1 : (oneLatticePhi W X).cubicSummand ψ B.labFF A.labFF B.labFF n p = xSummand W X ψ (fun _ => lst 1 A B) n p := by
  rw [← cubicSummand_lst, lst_self, lst_ne (by decide : (0 : Fin 3) ≠ 1), lst_ne (by decide : (2 : Fin 3) ≠ 1)]

lemma cs2 : (oneLatticePhi W X).cubicSummand ψ B.labFF B.labFF A.labFF n p = xSummand W X ψ (fun _ => lst 2 A B) n p := by
  rw [← cubicSummand_lst, lst_self, lst_ne (by decide : (0 : Fin 3) ≠ 2), lst_ne (by decide : (1 : Fin 3) ≠ 2)]

end Lst

/-- The varied cubic graph at the place `b`. -/
def Vb (W0 : LocalTerms N c' Cj') (χ : ℝ → ℝ) (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (X : Lie N) (R : ℝ) (b : Fin 3) : ℝ :=
  ∑' p, xSummand W0 X (fun _ => 1) (fun x => lst b (Vk χ X R x) (G R)) 2 p

/-- **`redW` as a sum of graphs.** -/
theorem red_split (W0 : LocalTerms N c' Cj') (χ : ℝ → ℝ) (G : ℝ → TKer N (Link ℤ) (Link ℤ))
    (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (X : Lie N) (R : ℝ) (hc : ConvR W0 χ G S X R) :
    redW W0 χ G S X R =
      -(1 / 12) * ∑' p, xSummand W0 X (psi1 χ R) (fun _ _ => G R) 2 p +
      (1 / 2) * (oneLatticeG X).ghostGraph (psi1 χ R) (M3.nOf X (S R)).labGF (M3.nOf X (S R)).labGF (G R).labFF 2 -
      (1 / 12) * (Vb W0 χ G X R 0 + Vb W0 χ G X R 1 + Vb W0 χ G X R 2) +
      (1 / 2) * ((oneLatticeG X).ghostGraph (chiR χ R) (M3.NdotKer X).labGF (M3.nOf X (S R)).labGF (G R).labFF 2 -
        (oneLatticeG X).ghostGraph (fun _ => 1) ((M3.NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF
          (M3.nOf X (S R)).labGF (G R).labFF 2) +
      (1 / 2) * ((oneLatticeG X).ghostGraph (chiR χ R) (M3.nOf X (S R)).labGF (M3.NdotKer X).labGF (G R).labFF 2 -
        (oneLatticeG X).ghostGraph (fun _ => 1) (M3.nOf X (S R)).labGF
          ((M3.NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF (G R).labFF 2) +
      (1 / 2) * ((oneLatticeG X).ghostGraph (fun _ => 1) (NchiKer W0 χ X R).labGF (M3.nOf X (S R)).labGF
          (G R).labFF 2 +
        (oneLatticeG X).ghostGraph (fun _ => 1) (M3.nOf X (S R)).labGF (NchiKer W0 χ X R).labGF (G R).labFF 2) +
      (1 / 2) * (oneLatticeG X).ghostGraph (fun _ => 1) (M3.nOf X (S R)).labGF (M3.nOf X (S R)).labGF
        (GchiKer χ X R).labFF 2 := by
  obtain ⟨-, h1, h2, h3⟩ := hc
  have hV : ∀ b : Fin 3, Vb W0 χ G X R b =
      ∑' p, xSummand W0 X (chiR χ R) (fun _ => lst b (GdotKer X) (G R)) 2 p -
        ∑' p, xSummand W0 X (fun _ => 1) (fun _ => lst b ((GdotKer X).cutoff linkSites linkSites (chiR χ R)) (G R)) 2 p +
        ∑' p, xSummand W0 X (fun _ => 1) (fun _ => lst b (GchiKer χ X R) (G R)) 2 p := by
    intro b
    fin_cases b
    · exact (var_tsum W0 X χ R 0 (G R) 2
        (((h1 2).1).congr fun p => by rw [cs0]) (((h2 2).1).congr fun p => by rw [cs0])
        (((h3 2).1).congr fun p => by rw [cs0])).2
    · exact (var_tsum W0 X χ R 1 (G R) 2
        (((h1 2).2.1).congr fun p => by rw [cs1]) (((h2 2).2.1).congr fun p => by rw [cs1])
        (((h3 2).2.1).congr fun p => by rw [cs1])).2
    · exact (var_tsum W0 X χ R 2 (G R) 2
        (((h1 2).2.2.1).congr fun p => by rw [cs2]) (((h2 2).2.2.1).congr fun p => by rw [cs2])
        (((h3 2).2.2.1).congr fun p => by rw [cs2])).2
  have hc0 : ∀ ψ A B, (oneLatticePhi W0 X).cubicGraph ψ A.labFF B.labFF B.labFF 2 =
      ∑' p, xSummand W0 X ψ (fun _ => lst 0 A B) 2 p := fun ψ A B => tsum_congr fun p => cs0 W0 X ψ A B 2 p
  have hc1 : ∀ ψ A B, (oneLatticePhi W0 X).cubicGraph ψ B.labFF A.labFF B.labFF 2 =
      ∑' p, xSummand W0 X ψ (fun _ => lst 1 A B) 2 p := fun ψ A B => tsum_congr fun p => cs1 W0 X ψ A B 2 p
  have hc2 : ∀ ψ A B, (oneLatticePhi W0 X).cubicGraph ψ B.labFF B.labFF A.labFF 2 =
      ∑' p, xSummand W0 X ψ (fun _ => lst 2 A B) 2 p := fun ψ A B => tsum_congr fun p => cs2 W0 X ψ A B 2 p
  have hm : (oneLatticePhi W0 X).cubicGraph (psi1 χ R) (G R).labFF (G R).labFF (G R).labFF 2 =
      ∑' p, xSummand W0 X (psi1 χ R) (fun _ _ => G R) 2 p := by
    refine tsum_congr fun p => ?_
    rw [cubicSummand_eq]
    congr 2
    funext _ k
    fin_cases k <;> rfl
  have hg := ghost_cutoff_G X (chiR χ R) (M3.nOf X (S R)) (M3.nOf X (S R)) (GdotKer X) 2
  have e : redW W0 χ G S X R =
      (-(1 / 12) * (oneLatticePhi W0 X).cubicGraph (psi1 χ R) (G R).labFF (G R).labFF (G R).labFF 2 +
        (1 / 2) * (oneLatticeG X).ghostGraph (psi1 χ R) (M3.nOf X (S R)).labGF (M3.nOf X (S R)).labGF
          (G R).labFF 2) +
      (-(1 / 12) * ((oneLatticePhi W0 X).cubicGraph (chiR χ R) (GdotKer X).labFF (G R).labFF (G R).labFF 2 +
          (oneLatticePhi W0 X).cubicGraph (chiR χ R) (G R).labFF (GdotKer X).labFF (G R).labFF 2 +
          (oneLatticePhi W0 X).cubicGraph (chiR χ R) (G R).labFF (G R).labFF (GdotKer X).labFF 2) +
        (1 / 2) * ((oneLatticeG X).ghostGraph (chiR χ R) (M3.NdotKer X).labGF (M3.nOf X (S R)).labGF (G R).labFF 2 +
          (oneLatticeG X).ghostGraph (chiR χ R) (M3.nOf X (S R)).labGF (M3.NdotKer X).labGF (G R).labFF 2 +
          (oneLatticeG X).ghostGraph (chiR χ R) (M3.nOf X (S R)).labGF (M3.nOf X (S R)).labGF
            (GdotKer X).labFF 2)) -
      (-(1 / 12) * ((oneLatticePhi W0 X).cubicGraph (fun _ => 1)
            ((GdotKer X).cutoff linkSites linkSites (chiR χ R)).labFF (G R).labFF (G R).labFF 2 +
          (oneLatticePhi W0 X).cubicGraph (fun _ => 1) (G R).labFF
            ((GdotKer X).cutoff linkSites linkSites (chiR χ R)).labFF (G R).labFF 2 +
          (oneLatticePhi W0 X).cubicGraph (fun _ => 1) (G R).labFF (G R).labFF
            ((GdotKer X).cutoff linkSites linkSites (chiR χ R)).labFF 2) +
        (1 / 2) * ((oneLatticeG X).ghostGraph (fun _ => 1)
            ((M3.NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF (M3.nOf X (S R)).labGF (G R).labFF 2 +
          (oneLatticeG X).ghostGraph (fun _ => 1) (M3.nOf X (S R)).labGF
            ((M3.NdotKer X).cutoff ptSites linkSites (chiR χ R)).labGF (G R).labFF 2 +
          (oneLatticeG X).ghostGraph (fun _ => 1) (M3.nOf X (S R)).labGF (M3.nOf X (S R)).labGF
            ((GdotKer X).cutoff linkSites linkSites (chiR χ R)).labFF 2)) +
      (-(1 / 12) * ((oneLatticePhi W0 X).cubicGraph (fun _ => 1) (GchiKer χ X R).labFF (G R).labFF (G R).labFF 2 +
          (oneLatticePhi W0 X).cubicGraph (fun _ => 1) (G R).labFF (GchiKer χ X R).labFF (G R).labFF 2 +
          (oneLatticePhi W0 X).cubicGraph (fun _ => 1) (G R).labFF (G R).labFF (GchiKer χ X R).labFF 2) +
        (1 / 2) * ((oneLatticeG X).ghostGraph (fun _ => 1) (NchiKer W0 χ X R).labGF (M3.nOf X (S R)).labGF
            (G R).labFF 2 +
          (oneLatticeG X).ghostGraph (fun _ => 1) (M3.nOf X (S R)).labGF (NchiKer W0 χ X R).labGF (G R).labFF 2 +
          (oneLatticeG X).ghostGraph (fun _ => 1) (M3.nOf X (S R)).labGF (M3.nOf X (S R)).labGF
            (GchiKer χ X R).labFF 2)) := rfl
  rw [e, hm, hc0, hc1, hc2, hc0, hc1, hc2, hc0, hc1, hc2, hV 0, hV 1, hV 2, hg]
  ring

end YMFlow.M3.Proofs.Annulus
