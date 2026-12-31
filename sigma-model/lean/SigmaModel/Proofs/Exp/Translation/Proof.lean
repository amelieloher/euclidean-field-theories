module

public import SigmaModel.Proofs.Exp.Translation.Factors
public import SigmaModel.Proofs.Exp.Translation.Integral

/-! WeightTranslation, L1092–L1093 and L1752. -/

public section

open scoped Matrix Classical

namespace SigmaModel

private theorem weightTranslation_core : WeightTranslation.Stmt := by
  intro n Cl hn hCl
  unfold Uniformly
  refine ⟨0, 1, 1, ?_⟩
  intro L hL σ a
  refine ⟨1, le_rfl, fun W _ => ⟨1, le_rfl, fun Kc _ => ⟨1, le_rfl, ?_⟩⟩⟩
  intro P hP
  refine ⟨1, ?_⟩
  intro H hH k hk D hD 𝕜 _ X r δ κ hData hR hT hT' hFK C a
  rcases X with ⟨D', T, T', F, K⟩
  change D' = D at hData
  change T = Periods.plane at hT
  change T' = Periods.plane at hT'
  subst D'
  subst T
  subst T'
  have h := ExpTranslation.TranslationData.of_regular hD
  refine ⟨ExpTranslation.valid_shift (D := D) (F := F) (K := K) a C, fun hc => ⟨?_, ?_⟩⟩
  · intro l hl o
    exact ⟨ExpTranslation.supp_shift (F := F) (K := K) h.grid a hc l hl,
      ExpTranslation.anchor_shift (F := F) (K := K) h.grid a C hc l hl o⟩
  · exact ExpTranslation.weight_shift (F := F) (K := K) h a C hc (by omega)
      (ExpTranslation.integrand_shift (F := F) (K := K) h a hFK C hc)

theorem WeightTranslation.proof : WeightTranslation.Stmt := weightTranslation_core

end SigmaModel



