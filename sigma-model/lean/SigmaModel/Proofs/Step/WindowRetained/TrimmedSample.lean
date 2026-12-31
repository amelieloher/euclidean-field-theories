module

public import SigmaModel.Proofs.Step.WindowRetained.SamplePathJets
public import SigmaModel.Proofs.Exp.IntegralBase.PhysicalLocal

/-! Outside a singleton's attachment set its physical sample may be replaced by the
parent spin. This gives uniformly smooth chart reads on the active branch,
LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical IntegralBase GaussianCoordinates

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G') (B P : Finset G')

/-- The trimmed sample retains precisely the free coordinates read by the factor. -/
@[expose] noncomputable def trimmedSample (V : Config G' n)
    (Z : X.free B ∅ × Fin n → ℝ) : Config G n :=
  fun x => if x ∈ (X.free B ∅).filter (fun x =>
    X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 10 P) then
    (X.calmState B V Z).q x else X.parent V x

theorem unmarked_physicalSites (k : TermKind) (o : G') (R : Finset G') (j : Fin 3) :
    physicalSites X B {StepLabel.term k o R j} ∪ X.fixed B ∅ =
      (X.free B ∅).filter (fun x => X.T.blockOf X.g X.T' x ∈
        wide X.g X.T' X.M 10 (insert o R)) := by
  classical
  have hf : ({StepLabel.term k o R j} : Finset (StepLabel G G')).filter
      hasAttachment = {StepLabel.term k o R j} := by
    apply Finset.filter_eq_self.mpr
    intro l hl
    rw [Finset.mem_singleton.mp hl]
    trivial
  simp [physicalSites, StepOn.patternOf, StepLabel.marks, markSites, attachmentSites,
    hf, StepOn.fixed, StepOn.Near, IsNear, StepOn.place]

/-- Replacing the unread spins by parents preserves the masked factor. -/
theorem trimmed_factor_eq (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (havg : X.O.avg = X.g.avg)
    (hM : 2 * (cutRange X.M : ℝ) + X.g.side + 1 ≤ X.M)
    (hR : 0 < X.S.rStar) (hu : 0 < X.u)
    (hm : X.S.rStar * Real.log (2 / X.u) + 1 ≤ X.M)
    (hsym : X.sym = Finset.univ ∨ X.sym = turnCodes)
    {r : ℕ} {δ κ : ℝ} (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hK : X.K.IsRegular X.T X.M X.u 32 κ)
    (k : TermKind) (o : G') (R : Finset G') (j : Fin 3)
    (hs : X.supp (.term k o R j) ⊆ B) (V : Config G' n)
    (Z : X.free B ∅ × Fin n → ℝ) :
    X.factor ⟨B,∅,V,trimmedSample X B (insert o R) V Z⟩ (.term k o R j) =
      X.factor (X.calmState B V Z) (.term k o R j) := by
  let l : StepLabel G G' := .term k o R j
  let C : Finset (StepLabel G G') := {l}
  let s := X.calmState B V Z
  have hp : s.m = StepOn.patternOf C := by simp [s,StepOn.calmState,C,l,
    StepOn.patternOf,StepLabel.marks]
  have hB : ∀ a ∈ C, X.supp a ⊆ s.B := by simpa [s,StepOn.calmState,C,l] using hs
  have hq : AgreePhysical X C s (trimmedSample X B (insert o R) V Z) := by
    intro x hx
    change x ∈ physicalSites X B {StepLabel.term k o R j} ∪ X.fixed B ∅ at hx
    rw [unmarked_physicalSites] at hx
    exact ite_eq_left hx
  exact nonchart_factor_q_congr X C s _ hg hc hp hB hq havg hM hR hu hm hsym hF hK l
    (Finset.mem_singleton_self _) (by intro; simp [l])

/-- On the active chart all trimmed spins have polynomial parameter jets: the remaining
sites are simply parent spins. -/
theorem trimmed_sample_path_jet (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {𝕜 G G' D : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
      [NormedAddCommGroup D] [NormedSpace ℝ D]
      (X : StepOn 𝕜 n G G') (B P : Finset G') (V : D → Config G' n)
      (Z : X.free B ∅ × Fin n → ℝ) (a : D) (R : ℝ),
      1 ≤ R →
      (∀ x ∈ X.sites B, LiftFlatScore.JetAt 8 (fun t => (X.parent (V t) x : Amb n)) a R) →
      (∀ x : X.free B ∅, X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 10 P →
        ‖sampleCoord X B (V a) Z x‖ ≤ 1 / 3 ∧
        LiftFlatScore.JetAt 8 (fun t => sampleCoord X B (V t) Z x) a R) →
      ∀ x ∈ X.sites B, LiftFlatScore.JetAt 8
        (fun t => (trimmedSample X B P (V t) Z x : Amb n)) a (C * R ^ 8) := by
  obtain ⟨C,hC,hspin⟩ := sampled_spin_path_jet n
  refine ⟨C,hC,?_⟩
  intro 𝕜 G G' D _ _ _ _ _ X B P V Z a R hR hp hcoord x hx
  by_cases hx' : x ∈ (X.free B ∅).filter (fun x =>
    X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 10 P)
  · obtain ⟨hf,hw⟩ := Finset.mem_filter.mp hx'
    simp only [trimmedSample, ite_eq_left hx']
    exact hspin X B V a Z ⟨x,hf⟩ R hR (hcoord ⟨x,hf⟩ hw).1
      (hp x hx) (hcoord ⟨x,hf⟩ hw).2
  · simp only [trimmedSample, ite_eq_right hx']
    exact (hp x hx).mono ((le_self_pow₀ hR (by norm_num)).trans
      (le_mul_of_one_le_left (by positivity) hC))

/-- All trimmed spins meet a common two-thirds chord bound at the base point of
the small-coordinate branch. -/
theorem trimmed_sample_chord (V : Config G' n) (Z : X.free B ∅ × Fin n → ℝ)
    (hsmall : ∀ x : X.free B ∅, X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 10 P →
      ‖sampleCoord X B V Z x‖ ≤ 1 / 3) (x : G) :
    ‖(trimmedSample X B P V Z x : Amb n) - X.parent V x‖ ≤ 2 / 3 := by
  by_cases hx : x ∈ (X.free B ∅).filter (fun x =>
    X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 10 P)
  · rw [trimmedSample, ite_eq_left hx]
    obtain ⟨hf,hp⟩ := Finset.mem_filter.mp hx
    let y : X.free B ∅ := ⟨x,hf⟩
    rw [show (X.calmState B V Z).q x = chartSpin (X.parent V x) (sampleCoord X B V Z y)
      from sample_chart_eq X B V Z y]
    have h := hsmall y hp
    have he : tangL (X.parent V x : Amb n) (sampleCoord X B V Z y) =
        sampleCoord X B V Z y := tang_eq_self (X.parent V x)
      ⟨_, sampleCoord_tangent X B V Z y⟩
    exact (DensityTransferBound.chartSpin_chord_le _ (by rw [he]; linarith)).trans
      (by rw [he]; linarith)
  · simp [trimmedSample,hx]
    norm_num

end SigmaModel.WindowRetained
