module

public import SigmaModel.Proofs.Bg.Oper.Spectrum.BorelOperators

/-!
# Polarised resolvent pairing

`SpectrumResolventPairing` represents the scalar spectral integrals by a
sesquilinear pairing and gives its vector-specific bound (L217–L226).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg

open Spectrum

/-- Polarised scalar spectral integration (L217–L226). -/
theorem SpectrumResolventPairing.proof : SpectrumResolventPairing.Stmt := by
  classical
  intro E _ _ _ R ν hR hn hν
  let S := CompactSpectrum.ofMeasures hR hn ν hν
  let B (m : ResolventInterval → ℂ) (f g : E) : ℂ :=
    if hm : IsIntervalSymbol m then ⟪f, S.borelOperator hm g⟫_ℂ else 0
  refine ⟨B, fun m hm hb => ?_⟩
  have hs : IsIntervalSymbol m := ⟨hm, hb⟩
  simp only [B, dite_eq_left hs]
  refine ⟨fun f => S.borelOperator_diagonal f hs, ?_, ?_, fun f g => ?_⟩
  · intro f g k
    exact ⟨inner_add_left .., by rw [map_add, inner_add_right]⟩
  · intro a f g
    constructor
    · rw [inner_smul_left, RCLike.star_def, mul_comm]
    · rw [map_smul, inner_smul_right]
  · change ‖⟪f, S.borelOperator hs g⟫_ℂ‖ ≤
      ‖f‖ * Real.sqrt (∫ x, ‖m x‖ ^ 2 ∂S.measure g)
    rw [S.borelOperator_apply, ← S.norm_sq_borelVector g hs, Real.sqrt_sq (norm_nonneg _)]
    exact norm_inner_le_norm _ _

end SigmaModel.Bg
