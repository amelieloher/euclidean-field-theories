module

public import SigmaModel.Proofs.Compact.Profiles.PassProfile
public import SigmaModel.Proofs.Compact.Profiles.Wall

/-! # CompactTestParametersExist (P2:L984–986, L1099–1101). -/

public section

namespace SigmaModel
open Compact CompactProfiles

theorem CompactTestParametersExist.proof : CompactTestParametersExist.Stmt := by
  intro h k ζ τ ν T rate σ ε δ rcut mesh hh hk hζ hζ' hτ hτ' hν hT hr hr'
    hσ hε hδ hm
  obtain ⟨pen⟩ := CompactPassProfileExists.proof 1 2 (by norm_num)
  obtain ⟨cut⟩ := CompactPassProfileExists.proof 1 2 (by norm_num)
  obtain ⟨chordCut⟩ := CompactPassProfileExists.proof ε (2 * ε) (by linarith)
  obtain ⟨noiseCut⟩ := CompactPassProfileExists.proof ν (2 * ν) (by linarith)
  obtain ⟨wall, hs, hmono, hconv, hzero, c, hc⟩ :=
    wall_exists (a := σ ^ 2 / 2) (b := σ ^ 2) (c := 2 * σ ^ 2)
      (by nlinarith) (by nlinarith)
  let d : Tests := ⟨pen, h, k, ζ, τ, ν, T, rate, σ, rcut, ε, mesh, δ,
    chordCut, cut, noiseCut, wall⟩
  have hv : d.Valid := by
    refine ⟨hh, hk, hζ, hζ', hτ, hτ', hν, hT, hr, hr', hσ, hε, hm, hδ,
      hs, hmono, hconv, hzero, σ ^ 2, by nlinarith, 0, c, ?_⟩
    intro u hu
    change wall u = (2 * σ ^ 2 - u)⁻¹ + 0 * u + c
    simpa using hc u hu
  exact ⟨d, hv, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end SigmaModel
