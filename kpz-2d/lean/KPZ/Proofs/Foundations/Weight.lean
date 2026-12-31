module

public import KPZ.Statements.Transform
import KPZ.Proofs.Foundations.Weight.Mass
import KPZ.Proofs.Foundations.Weight.Profile

/-!
# Weights and masses under shifts, reversal and change of units

`WeightTransform` and `MassTransform` (Sections 8.1 and 8.3, and the proof of Lemma 8.3).

* `Weight/Lattice`: the lattice `lℤ²`, periodisation, reduction modulo `l`, change of units.
* `Weight/Profile`: the pull-back `h ↦ c · h ∘ S` of the profile of the transformed path is the
  profile of the path, so the weights agree at every sample point (`WeightTransform`).
* `Weight/Isometry`: joint measurability of the image noise (the isometry argument of
`Foundations.MapNoise`, `KPZ.mapNoise_isWhiteNoise`).
* `Weight/Transport`: change of variables for masses and sampled laws along a measurable map of
  paths (`Kernel.map`, `Measure.compProd_map`, `lintegral_map`).
* `Weight/Mass`: the three maps, with `KPZ.bridgeTransform` and `KPZ.spaceTimeMaps`.

The weight of the clamped path equals that of the shifted path on the active set, since the
profile sees the path only there.
-/

public section

namespace KPZ

theorem weightTransform : WeightTransform.Stmt := by
  intro η d v l hd hv hl Ω _ ξ I hI hb X ω
  exact ⟨fun s₀ g => WeightAux.weight_shift η ξ ω hd hv hl hI hb X s₀ g,
    WeightAux.weight_reverse η ξ ω hd hv hl hI hb X,
    fun a ha => WeightAux.weight_unit η ξ ω ha hd hv hl hI hb X⟩

theorem massTransform : MassTransform.Stmt := by
  intro η d v l hd hv hl Ω _ P ξ hξ I hI _ s t hst ν _ G hG
  exact ⟨fun s₀ z α => WeightAux.mass_shift η hd hv hl hξ hI hst P ν hG s₀ z α,
    WeightAux.mass_reverse η hd hv hl hξ hI hst P ν hG,
    fun a ha => WeightAux.mass_unit η ha hd hv hl hξ hI hst P ν hG⟩

end KPZ
