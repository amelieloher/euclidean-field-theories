module

public import SigmaModel.Statements.Step.Contract
public import SigmaModel.Proofs.Tools.JetLe.Basic
public import SigmaModel.Proofs.Step.FormalContraction.Adapted

/-! The zero bulk families used in the short-orbit statement are admitted regular
step inputs (L1760–L1764, L1799–L1804). -/

public section

namespace SigmaModel.Orbit

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]

theorem zero_term_regular (T : Periods G) {r M : ℕ} (hM : 0 < M) (u s : ℝ) :
    (0 : TermFamily 𝕜 n G).IsRegular T r M u s 0 where
  scale_pos := hM
  supp _ _ _ h := absurd rfl h
  isLocal _ _ _ _ _ _ := rfl
  invariant _ _ _ _ _ := rfl
  smooth _ _ _ _ _ _ _ := contDiffAt_const
  bound := ⟨fun _ _ _ => 0, fun _ _ _ => Tools.jetLe_zero, fun _ _ => by simp⟩

theorem zero_weight_regular (T : Periods G) {M : ℕ} (hM : 0 < M) (u s : ℝ) :
    (0 : WeightFamily 𝕜 n G).IsRegular T M u s 0 where
  scale_pos := hM
  measurable _ _ := measurable_const
  isLocal _ _ _ _ _ := rfl
  active _ _ _ h := absurd rfl h
  invariant _ _ _ _ := rfl
  bound := ⟨fun _ _ => 0, fun _ _ _ => by simp, fun _ _ => by simp⟩

/-- Any period-length threshold is automatic on the plane. -/
theorem onPlane_zero_regular (X : StepData) {r : ℕ} (hr : r ≤ 8)
    (hM : 0 < X.M) (K : ℝ) (disk : Bool) :
    (X.onPlane (𝕜 := 𝕜) (n := n) ⟨0, 0, 0⟩).IsRegular r K 0 0 disk where
  coarse := FormalContraction.plane_coarse X.g
  long := fun z hz h => (hz h).elim
  order := hr
  smooth := zero_term_regular Periods.plane hM _ _
  cover := zero_weight_regular Periods.plane hM _ _
  small := ⟨le_rfl, by positivity⟩
  small' := ⟨le_rfl, by cases disk <;> exact (Real.exp_pos _).le⟩

end SigmaModel.Orbit
