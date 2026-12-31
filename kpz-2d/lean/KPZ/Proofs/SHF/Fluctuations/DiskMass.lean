module

public import KPZ.Statements.SHF.Fluctuations
import KPZ.Proofs.SHF.Fluctuations.DiskMass.PartOne
import KPZ.Proofs.SHF.Fluctuations.DiskMass.PartTwo

/-!
# Lemma 6.2 of the SHF paper: the mass of a disk

Source: `paper-shf/sections/06-fluctuations.tex:86-148` (Lemma 6.2 `l.disk` and its proof).

Part (i) is `DiskMassProof.diskMass_partOne` and part (ii) is `DiskMassProof.diskMass_partTwo`;
this file only merges their constants.
-/

public section

namespace KPZ.SHF

open DiskMassProof

/-- **Lemma 6.2 (`l.disk`)**: the `L^p` bounds (i) and the high values (ii) of the logarithm of
the mass of a disk. -/
theorem diskMass : DiskMass.Stmt := by
  intro η
  obtain ⟨Cp, hCp, h1⟩ := diskMass_partOne η
  obtain ⟨C, hC, h2⟩ := diskMass_partTwo η
  refine ⟨C, hC, Cp, hCp, fun d hd => ?_⟩
  obtain ⟨T₁, Cpd, hCpd, h1d⟩ := h1 d hd
  obtain ⟨T₂, Cd, hCd, h2d⟩ := h2 d hd
  refine ⟨max T₁ T₂, Cd, hCd, Cpd, hCpd, ?_⟩
  intro v hv hv1 Ω _ P _ ξ hξ T hT
  have hT₁ : T₁ ≤ T := (le_max_left _ _).trans hT
  have hT₂ : T₂ ≤ T := (le_max_right _ _).trans hT
  refine ⟨fun p hp => ?_, h2d v hv hv1 Ω P ξ hξ T hT₂⟩
  obtain ⟨ha, -, hb⟩ := h1d v hv hv1 Ω P ξ hξ T hT₁ p hp
  exact ⟨ha, hb⟩

end KPZ.SHF
