module

public import SigmaModel.Proofs.Exp.IntegralBase.MotionLocal
public import SigmaModel.Proofs.Exp.IntegralBase.Guard
public import SigmaModel.Proofs.Exp.IntegralBase.Freeze
public import SigmaModel.Proofs.Exp.IntegralBase.ReadLocal
public import SigmaModel.Proofs.Exp.IntegralBase.SampleLocal
public import SigmaModel.Proofs.Exp.IntegralBase.Pattern

/-! Preparing the marginal integral in SelectionIntegralBase, L1487–L1514. -/

public section

namespace SigmaModel.IntegralBase

open Classical Filter Set
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (C : Finset (StepLabel G G')) (base : Config G' n) (choice : G' → Option Lattice)
    (a b : ℝ)

local notation "B" => X.selections.support C
local notation "m" => StepOn.patternOf C
local notation "E" => X.selections.graph X.T' C

@[expose] noncomputable def localIntegrand (V : Config G' n) (q : Config G n) : 𝕜 :=
  let W := freezeConfig B base V
  (graphGuard X.T' E a b W : 𝕜) * X.integrand B C W choice q

theorem localIntegrand_output_local (q : Config G n) :
    DependsOn (fun V => localIntegrand X C base choice a b V q) (B : Set G') := by
  intro V W h
  have h' : freezeConfig B base V = freezeConfig B base W := by
    classical
    funext y
    by_cases hy : y ∈ B
    · simp [freezeConfig,hy,h y hy]
    · simp [freezeConfig,hy]
  simp only [localIntegrand,h']

theorem localIntegrand_input_local
    (hlocal : ∀ V, DependsOn (X.integrand B C V choice)
      ((readSites X B C ∪ X.fixed B m : Finset G) : Set G)) (V : Config G' n) :
    DependsOn (localIntegrand X C base choice a b V)
      ((readSites X B C ∪ X.fixed B m : Finset G) : Set G) := by
  intro q q' h
  simp only [localIntegrand,hlocal _ h]

theorem localIntegrand_small (hu : 0 < X.u) (hK : 0 < X.Kc)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (V : Config G' n) (q : Config G n)
    (h : localIntegrand X C base choice a b V q ≠ 0) :
    ∀ x ∈ physicalSites X B C, X.turnSq V q x ≤ (3*X.Kc*X.u)^2 := by
  intro x hx
  have hp : x ∈ X.free B m := read_subset_free X B C (physical_subset_read X B C hx)
  have hblock := parent_on_region X hg hc B V (freezeConfig B base V)
    (freeze_agrees B base V) x (Finset.mem_filter.mp hp).1
  have hh : X.integrand B C (freezeConfig B base V) choice q ≠ 0 := by
    intro hz
    exact h (by simp [localIntegrand,hz])
  simpa only [StepOn.turnSq,hblock] using integrand_physical_small X B C
    (freezeConfig B base V) choice q hu hK hh x hx

theorem move_freeze_read (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (V : Config G' n) (q : Config G n) {j : ℕ} (A : Fin j → G' → Skew n) (z : Fin j → ℝ)
    (hlocal : DependsOn (X.integrand B C V choice)
      ((readSites X B C ∪ X.fixed B m : Finset G) : Set G)) :
    X.integrand B C V choice (X.moveInput (physicalSites X B C ∪ X.fixed B m) A z q) =
      X.integrand B C V choice (X.moveInput (physicalSites X B C ∪ X.fixed B m)
        (freezeDirections B A) z q) := by
  classical
  apply hlocal
  intro x hx
  by_cases hheld : x ∈ physicalSites X B C ∪ X.fixed B m
  · simp [StepOn.moveInput,hheld]
  · have hf : x ∈ X.free B m := by
      rcases Finset.mem_union.mp hx with hr | hf
      · exact read_subset_free X B C hr
      · exact (hheld (Finset.mem_union_right _ hf)).elim
    have hp : X.T.blockOf X.g X.T' x ∈ B := (sites_iff_block X hg hc B x).1
      (Finset.mem_filter.mp hf).1
    simp [StepOn.moveInput,hheld,rotateSpins,freezeDirections,hp]

theorem localIntegrand_motion (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hlocal : ∀ V, DependsOn (X.integrand B C V choice)
      ((readSites X B C ∪ X.fixed B m : Finset G) : Set G))
    (V : Config G' n) (q : Config G n) {j : ℕ} (A : Fin j → G' → Skew n) :
    let W := freezeConfig B base V
    let A' := freezeDirections B A
    let s : StepState n G G' := ⟨B,m,W,q⟩
    (fun z => localIntegrand X C base choice a b (rotateSpins A z V)
      (X.moveInput (physicalSites X B C ∪ X.fixed B m) A z q)) =
      fun z => (graphGuard X.T' E a b (rotateSpins A' z W) : 𝕜) *
        X.integrand B C (rotateSpins A' z W) choice (X.moveInput (heldSites X s C) A' z q) := by
  intro W A' s
  funext z
  simp only [localIntegrand,freeze_rotate]
  rw [move_freeze_read X C choice hg hc _ q A z (hlocal _)]
  rfl

end SigmaModel.IntegralBase

