module

public import SigmaModel.Proofs.Step.LowExpansion.MatrixBlocks
public import SigmaModel.Statements.Step.Low
public import SigmaModel.Proofs.Step.LowExpansion.CutFormal
public import SigmaModel.Proofs.Step.LowExpansion.HighParts

/-! The two ordinary factors with the concrete plane finite-set instances (L2038–L2040). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical

theorem lowExpo_plane {n : ℕ} (X₀ : StepData) (V : Config Lattice n)
    (Y : Lattice) (B : Finset Lattice)
    (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ) (j : Fin 2) :
    let X : StepOn ℝ n Lattice Lattice := X₀.onPlane ⟨0,0,0⟩
    let st := X.calmState B V Z
    X.lowExpo st j Y = (if j = 0 then X.locExp st Y else 0) +
      ∑ P ∈ (Periods.plane.ball X₀.M' Y).powerset.filter (fun P =>
        wide X.g X.T' X.M 20 (insert Y P) ⊆ Periods.plane.ball X₀.M' Y),
        (X.matExp st j.castSucc Y P + X.polyExp st (j+1) Y P) := by
  dsimp only
  unfold StepOn.lowExpo
  congr 1
  apply Finset.sum_congr
  · ext P
    simp only [Finset.mem_filter]
    have hb : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).T'.ball
        (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).M' Y =
          Periods.plane.ball X₀.M' Y := rfl
    rw [hb]
    constructor <;> rintro ⟨hP,hW⟩
    · refine ⟨hP,?_⟩
      intro z hz
      apply hW
      simpa only [wide,Finset.mem_biUnion,Finset.mem_insert] using hz
    · refine ⟨hP,?_⟩
      intro z hz
      apply hW
      simpa only [wide,Finset.mem_biUnion,Finset.mem_insert] using hz
  · intro P _
    rfl

/-- The displacement cutoff changes only the old polynomial component of the numerator. -/
theorem cut_numerator_fields (I : FormalInput Lattice Lattice) (T : ℝ) {n : ℕ}
    (φ : Leg Lattice Lattice → Amb n) (Y : Lattice) (t : ℝ) :
    FormalInput.pathNumerator (cutFormal I T) φ Y t =
      t^2 * (∑' x, I.siteWeight Y x • FormalInput.pathArea I φ x t) -
      (∑' f, I.bondWeight Y f • (FormalInput.pathCross I φ f t +
        FormalInput.pathDefect I φ f t)) -
      (∑' r, I.normalWeight Y r • FormalInput.pathNormal I φ r t) -
      FormalInput.pathOld (cutFormal I T) φ Y t -
      (1/2:ℝ) • (∑' r, I.rowWeight Y r • FormalInput.pathSquares I φ r t) +
      (1/2:ℝ) • (t^2 * ∑' x, I.siteWeight Y x • FormalInput.pathTrace I φ x t) -
      (1/2:ℝ) • (∑' x, I.siteWeight Y x •
        (FormalInput.pathTangent I φ (FormalInput.pathChart I φ) x t -
          FormalInput.pathTangent I φ (FormalInput.pathMean I φ) x t)) := by
  rfl

theorem cut_high_fields (I : FormalInput Lattice Lattice) (T : ℝ) {n : ℕ}
    (φ : Leg Lattice Lattice → Amb n) (Y : Lattice) (t : ℝ) :
    FormalInput.highNumerator (cutFormal I T) φ Y t =
      -(1/4:ℝ) * t^2 * (∑' x, I.siteWeight Y x • FormalInput.traceHigh I φ x t) -
      FormalInput.oldHigh (cutFormal I T) φ Y t +
      (1/2:ℝ) * (∑' x, I.siteWeight Y x •
        (FormalInput.tangentHigh I φ (FormalInput.pathChart I φ) x t -
          FormalInput.tangentHigh I φ (FormalInput.pathMean I φ) x t)) := by
  rfl

end SigmaModel.LowExpansionAux
