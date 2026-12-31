module

public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Proofs.Compact.Profiles.PassProfile

/-! # Profile choices in RegularSizeEstimate (P2:L2465–2489).
The auxiliary smooth potentials use cutoff extensions. The literal integral and
the step input do not read those extensions. -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Stiff

/-- Change the extensions used in the auxiliary Euclidean potential. -/
@[expose] def withProfiles {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2))
    (penCut : PassProfile (2*D.tests.σ^2) (4*D.tests.σ^2)) (wallCut : PassProfile 1 2) :
    ConditionalData g d :=
  { D with trunc, radial, penCut, wallCut }

theorem withProfiles_input {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2))
    (penCut : PassProfile (2*D.tests.σ^2) (4*D.tests.σ^2)) (wallCut : PassProfile 1 2)
    (c B a csp M' p Cc ac Ch ch vh : ℝ) (M Ader : ℕ → ℝ) (j : ℕ) :
    (withProfiles D trunc radial penCut wallCut).Input c B a csp M' p Cc ac Ch ch vh M Ader j ↔
      D.Input c B a csp M' p Cc ac Ch ch vh M Ader j :=
  Iff.rfl

theorem withProfiles_output {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2))
    (penCut : PassProfile (2*D.tests.σ^2) (4*D.tests.σ^2)) (wallCut : PassProfile 1 2)
    (θ : ℝ) :
    (withProfiles D trunc radial penCut wallCut).output θ = D.output θ := by
  unfold withProfiles ConditionalData.output
  rfl

theorem withProfiles_outputRegular {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (trunc : PassProfile (1/32) (1/16)) (radial : PassProfile (1/4) (1/2))
    (penCut : PassProfile (2*D.tests.σ^2) (4*D.tests.σ^2)) (wallCut : PassProfile 1 2)
    (θ : ℝ) :
    (withProfiles D trunc radial penCut wallCut).outputRegular θ ↔ D.outputRegular θ :=
  Iff.rfl

/-- The auxiliary profiles can be fixed before choosing a spatial rate. Only
the penalty extension depends on the test radii. -/
theorem auxiliary_profiles :
    Nonempty (PassProfile (1/32) (1/16) × PassProfile (1/4) (1/2) × PassProfile 1 2) ∧
      ∀ σ : ℝ, 0 < σ → Nonempty (PassProfile (2*σ^2) (4*σ^2)) := by
  obtain ⟨trunc⟩ := CompactPassProfileExists.proof (1/32) (1/16) (by norm_num)
  obtain ⟨radial⟩ := CompactPassProfileExists.proof (1/4) (1/2) (by norm_num)
  obtain ⟨wall⟩ := CompactPassProfileExists.proof 1 2 (by norm_num)
  refine ⟨⟨trunc, radial, wall⟩, fun σ hσ => ?_⟩
  exact CompactPassProfileExists.proof _ _ (by nlinarith [sq_pos_of_pos hσ])

end SigmaModel.RegularSizeEstimate
