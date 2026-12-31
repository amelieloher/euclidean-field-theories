module

public import SigmaModel.Proofs.Exp.WeightFactor.TransferOuter
public import SigmaModel.Proofs.Exp.WeightFactor.LocalTestsAny
public import SigmaModel.Proofs.Exp.WeightFactor.JetProduct

/-! # Localized difference on the common read region (L7080–L7092). -/

public section

namespace SigmaModel.WeightFactor

open Classical Filter IntegralBase
open scoped Matrix Topology

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {X Y : StepOn 𝕜 n G G'} (h : Common X Y) (C : Finset (StepLabel G G'))
    (base : Config G' n) (choice : G' → Option Lattice) (a b : ℝ)

local notation "B" => Y.selections.support C
local notation "m" => StepOn.patternOf C
local notation "E" => Y.selections.graph Y.T' C

include h in
theorem Common.support_eq : X.selections.support C = Y.selections.support C := by
  rw [h.same]
  rfl

@[expose] noncomputable def mixedTest (V : Config G' n) (q : Config G n) : 𝕜 :=
  localIntegrand X C base choice a b V q-localIntegrand Y C base choice a b V q

include h

theorem mixed_pull {j : ℕ} (A : Fin j → G' → Skew n) (V : Config G' n) (q : Config G n) :
    pullTest Y C (mixedTest (X := X) (Y := Y) C base choice a b) A V q =
      fun z => localPull X C base choice a b A V q z-localPull Y C base choice a b A V q z := by
  funext z
  unfold pullTest mixedTest localPull
  rw [h.support_eq C,h.physicalSites,h.fixed,h.moveInput]

/-- The difference test satisfies the same localization, smoothness and boundedness conditions. -/
theorem mixed_lawTest {r : ℕ} (hX : LocalTests X C base choice a b r)
    (hY : LocalTests Y C base choice a b r) :
    LawTest Y C r (mixedTest (X := X) (Y := Y) C base choice a b) := by
  have hB := h.support_eq C
  have hu : X.u' = Y.u' := by rw [h.same]
  refine ⟨?_,hX.measurable.sub hY.measurable,?_,?_,?_,?_⟩
  · intro q V W hVW
    have hX' := hX.outLocal q
    rw [hB] at hX'
    exact congrArg₂ (·-·) (hX' hVW) (hY.outLocal q hVW)
  · intro V q q' hqq
    have hX' := hX.inLocal V
    rw [hB,h.readSites,h.fixed] at hX'
    exact congrArg₂ (·-·) (hX' hqq) (hY.inLocal V hqq)
  · intro V q hw x hx
    by_cases hX₀ : localIntegrand X C base choice a b V q = 0
    · exact hY.small V q (by
        intro hY₀
        exact hw (by simp [mixedTest,hX₀,hY₀])) x hx
    · have hX' := hX.small V q hX₀
      rw [hB,h.physicalSites,h.turnSq] at hX'
      have hu₀ : X.u = Y.u := by rw [h.same]
      have hK : X.Kc = Y.Kc := by rw [h.same]
      rw [hu₀,hK] at hX'
      exact hX' x hx
  · intro V _ q j A
    rw [mixed_pull h]
    exact (hX.smooth V q j A).sub (hY.smooth V q j A)
  · obtain ⟨M,hM⟩ := hX.bounded
    obtain ⟨N,hN⟩ := hY.bounded
    refine ⟨M+N,fun V _ q j hj A hA => ?_⟩
    have hA' : UnitDirections X A := by simpa only [UnitDirections,hu] using hA
    rw [mixed_pull h]
    change ‖iteratedFDeriv ℝ j (localPull X C base choice a b A V q -
      localPull Y C base choice a b A V q) 0 _‖ ≤ _
    rw [iteratedFDeriv_sub_apply ((hX.smooth V q j A).of_le (by exact_mod_cast hj))
      ((hY.smooth V q j A).of_le (by exact_mod_cast hj))]
    exact (norm_sub_le _ _).trans (add_le_add (hM V q j hj A hA') (hN V q j hj A hA))

/-- In a graph guard's unit germ, the localized difference equals the unguarded moving test. -/
theorem mixed_pull_short {j : ℕ} (A : Fin j → G' → Skew n) (V : Config G' n)
    (q : Config G n) (hab : a < b) (ha : ∀ e ∈ E, ‖Y.T'.diff V e‖^2 < a)
    (hg : Y.g.IsLawful) (hc : Y.T.IsCoarse Y.g Y.T')
    (hX : ∀ W, DependsOn (X.integrand (X.selections.support C) C W choice)
      ((readSites X (X.selections.support C) C ∪ X.fixed (X.selections.support C) m :
        Finset G) : Set G))
    (hY : ∀ W, DependsOn (Y.integrand B C W choice)
      ((readSites Y B C ∪ Y.fixed B m : Finset G) : Set G)) :
    let W := freezeConfig B base V
    let A' := freezeDirections B A
    let s : StepState n G G' := ⟨B,m,W,q⟩
    pullTest Y C (mixedTest (X := X) (Y := Y) C base choice a b) A V q =ᶠ[nhds 0]
      fun z => X.integrand B C (rotateSpins A' z W) choice
        (Y.moveInput (heldSites Y s C) A' z q) -
      Y.integrand B C (rotateSpins A' z W) choice
        (Y.moveInput (heldSites Y s C) A' z q) := by
  intro W A' s
  have hgX : X.g.IsLawful := by rw [← show X.g = Y.g by rw [h.same]] at hg; exact hg
  have hcX : X.T.IsCoarse X.g X.T' := by
    rw [h.same] at hc
    exact hc
  have hB := h.support_eq C
  have hT : X.T' = Y.T' := by rw [h.same]
  have hmX := localIntegrand_motion X C base choice a b hgX hcX hX V q A
  have hmY := localIntegrand_motion Y C base choice a b hg hc hY V q A
  have hA₀ : ∀ e ∈ E, ‖Y.T'.diff W e‖^2 < a := by
    intro e he
    rw [freeze_graph_diff Y C base V e he]
    exact ha e he
  rw [mixed_pull h]
  change (fun z => localPull X C base choice a b A V q z -
      localPull Y C base choice a b A V q z) =ᶠ[nhds 0] _
  simp only [localPull]
  filter_upwards [guard_one_germ Y.T' E hab W hA₀ A'] with z hz
  have h₁ := congrFun hmX z
  have h₂ := congrFun hmY z
  rw [h₁,h₂]
  simp only [hB,h.heldSites,h.moveInput]
  rw [h.graph,hT]
  simp only [W,A',s] at hz ⊢
  simp only [hz,RCLike.ofReal_one,one_mul]

end SigmaModel.WeightFactor
