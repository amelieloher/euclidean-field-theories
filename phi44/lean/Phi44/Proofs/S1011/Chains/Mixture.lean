module

public import Phi44.Statements.S1011.TwoChains

/-! Convex combinations of the chain energies (paper line 3451). -/

open scoped Matrix

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N] {K : AdmConstants} {ε : ℝ}

/-- Each endpoint allowed by (H1) is an even mixture. -/
public theorem chains_energy_mixture {H : TorusField N → ℝ}
    (hH : IsChainEnergy K b m N ε H) :
    IsMixture K b m N ε H ∧ ∀ φ, H (-φ) = H φ := by
  rcases hH with ⟨ε', hε', hAd⟩ | ⟨ν, hν, t, ht, c, hc⟩
  · have hm := IsMixtureComponent.shifted H ε' 0 0 hε' hAd
    have hh : IsMixtureComponent K b m N ε H := by simpa using hm
    refine ⟨⟨0, ?_⟩, hAd.1.2.1.2.1⟩
    rw [show (fun φ => H φ + 0) = H from funext fun φ => add_zero (H φ)]
    exact subset_convexHull ℝ {G | IsMixtureComponent K b m N ε G} hh
  · constructor
    · refine ⟨-c, ?_⟩
      simp_rw [hc, add_neg_cancel_right]
      exact subset_convexHull ℝ _ (IsMixtureComponent.reference ν t hν ht)
    · intro φ
      rw [hc (-φ), hc φ, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

/-- Convex combinations preserve membership in the mixture class and evenness. -/
public theorem chains_mixture_interpolate {A B : TorusField N → ℝ}
    (hA : IsMixture K b m N ε A) (hB : IsMixture K b m N ε B)
    (heA : ∀ φ, A (-φ) = A φ) (heB : ∀ φ, B (-φ) = B φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IsMixture K b m N ε (fun φ => s * A φ + (1 - s) * B φ) ∧
      ∀ φ, s * A (-φ) + (1 - s) * B (-φ) = s * A φ + (1 - s) * B φ := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  refine ⟨⟨s * a + (1 - s) * b₀, ?_⟩, fun φ => by rw [heA φ, heB φ]⟩
  have hh := (convex_convexHull ℝ {G | IsMixtureComponent K b m N ε G}) ha hb₀
    hs.1 (sub_nonneg.mpr hs.2) (add_sub_cancel _ _)
  convert hh using 1
  funext φ
  change s * A φ + (1 - s) * B φ + (s * a + (1 - s) * b₀) =
    s * (A φ + a) + (1 - s) * (B φ + b₀)
  ring

end Phi44.Proofs
