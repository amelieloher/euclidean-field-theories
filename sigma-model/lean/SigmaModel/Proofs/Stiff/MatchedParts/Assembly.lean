module

public import SigmaModel.Statements.Stiff.MatchedParts
public import SigmaModel.Statements.Stiff.RegularAssembly

/-!
# MatchedChangeField from its two halves, P2:L2829–2851
Only the choice of the constants.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred

namespace SigmaModel

theorem matchedChangeField_of (hV : MatchedChangeValue.Stmt) (hD : MatchedChangeDecay.Stmt) :
    MatchedChangeField.Stmt := by
  intro d hd φ hφ c B a vh hc hB ha hvh trunc
  obtain ⟨r₁, hr₁, hV⟩ := hV d hd φ hφ c B a vh hc hB ha hvh trunc
  obtain ⟨r₂, hr₂, hD⟩ := hD d hd φ hφ c B a vh hc hB ha hvh trunc
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  refine ⟨min r₁ r₂, hr, fun η csp hη hηr hcsp => ?_⟩
  obtain ⟨L₁, hL₁, hV⟩ := hV _ hr (min_le_left _ _) η csp hη hηr hcsp
  obtain ⟨L₂, -, hD⟩ := hD _ hr (min_le_right _ _) η csp hη hηr hcsp
  refine ⟨max L₁ L₂, by omega, fun L hL h8 M M' p Cc ac hM hM' hp hCc hac => ?_⟩
  obtain ⟨τ₁, σ₁, C₁, hτ₁, hσ₁, hσ₁1, hC₁, hV⟩ :=
    hV L (by omega) h8 M M' p Cc ac hM hM' hp hCc hac
  obtain ⟨τ₂, σ₂, C₂, hτ₂, hσ₂, -, hC₂, hD⟩ :=
    hD L (by omega) h8 M M' p Cc ac hM hM' hp hCc hac
  refine ⟨min τ₁ τ₂, min σ₁ σ₂, max C₁ C₂, lt_min hτ₁ hτ₂, lt_min hσ₁ hσ₂,
    (min_le_left _ _).trans_lt hσ₁1, hC₁.trans_le (le_max_left _ _),
    fun tests ht hrad j Ader Ch ch hCh hch => ?_⟩
  obtain ⟨b₁, hb₁, hV⟩ := hV tests ht (hrad.mono (min_le_left _ _) (min_le_left _ _))
    j Ader Ch ch hCh hch
  obtain ⟨b₂, -, hD⟩ := hD tests ht (hrad.mono (min_le_right _ _) (min_le_right _ _))
    j Ader Ch ch hCh hch
  refine ⟨max b₁ b₂, hb₁.trans (le_max_left _ _), ?_⟩
  intro g g' D D' s₀ same hb hs₀ hpair A A' s m hA hs hm P hP i i' hi fr hfr V V' hVV
  obtain ⟨hne, hcard, hval⟩ := hV g g' D D' s₀ same ((le_max_left _ _).trans hb) hs₀ hpair
    A A' s m hA hs hm P hP i i' hi fr hfr V V' hVV
  have hdec := hD g g' D D' s₀ same ((le_max_right _ _).trans hb) hs₀ hpair
    A A' s m hA hs hm P hP i i' hi fr hfr V V' hVV
  refine ⟨hne, hcard.trans ?_, fun z hz => ⟨(hval z hz).trans ?_, fun grid x l hl =>
    (hdec z hz grid x l hl).trans ?_⟩⟩
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_right _ _

end SigmaModel
