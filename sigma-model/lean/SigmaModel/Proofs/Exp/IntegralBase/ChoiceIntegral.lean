module

public import SigmaModel.Proofs.Exp.IntegralBase.Marginal
public import SigmaModel.Proofs.Exp.IntegralBase.GuardChoice
public import SigmaModel.Proofs.Exp.IntegralBase.SumJets

/-! Removing the localizer and summing the auxiliary draws, L1481–L1491. -/

public section

namespace SigmaModel.IntegralBase

open Classical MeasureTheory Filter

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (C : Finset (StepLabel G G')) (V : Config G' n)

local notation "B" => X.selections.support C
local notation "m" => StepOn.patternOf C
local notation "E" => X.selections.graph X.T' C
local notation "choices" => (X.drawn B m → Option X.g.block)

theorem choice_mem (σ : choices) :
    ∀ Y k, X.choice B m σ Y = some k → k ∈ X.g.block := by
  intro Y k hk
  unfold StepOn.choice at hk
  split at hk
  · rename_i hY
    cases hσ : σ ⟨Y,hY⟩ with
    | none => simp [hσ] at hk
    | some t =>
      have he : t.val = k := by simpa [hσ] using hk
      exact he ▸ t.property
  · simp at hk

theorem guard_freeze (base W : Config G' n) (a b : ℝ) :
    graphGuard X.T' E a b (freezeConfig B base W) = graphGuard X.T' E a b W :=
  Finset.prod_congr rfl fun e he => congrArg _ (freeze_graph_diff X C base W e he)

theorem weight_from_marginals (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hWeightLocal : DependsOn (X.selections.weight C) (B : Set G'))
    (hlocal : ∀ (σ : choices) W, DependsOn (X.integrand B C W (X.choice B m σ))
      ((readSites X B C ∪ X.fixed B m : Finset G) : Set G))
    {a b U : ℝ} (hab : a < b) (hb : b < (4*X.u')^2) (hu' : 0 < X.u')
    (haV : ∀ e ∈ E, ‖X.T'.diff V e‖^2 < a) (r : ℕ)
    (hdraw : ∀ σ : choices, JetAt r X.u'
      (fun W => ∫ η, marginal X C V (X.choice B m σ) a b η W ∂productUnif (X.fixed B m) n) V U) :
    JetAt r X.u' (X.selections.weight C) V (Fintype.card choices * U) := by
  let f := fun (σ : choices) (W : Config G' n) =>
    ∫ η, marginal X C V (X.choice B m σ) a b η W ∂productUnif (X.fixed B m) n
  have hsum := jetAt_sum X.u' V (Finset.univ : Finset choices) f U (fun σ _ => hdraw σ)
  have heq (j : ℕ) (A : Fin j → G' → Skew n) :
      (fun z => X.selections.weight C (rotateSpins A z V)) =ᶠ[nhds 0]
        fun z => ∑ σ : choices, f σ (rotateSpins A z V) := by
    filter_upwards [graph_short_germ X.T' E V A a haV,guard_one_germ X.T' E hab V haV A]
      with z hz hguard
    let W := rotateSpins A z V
    let W' := freezeConfig B V W
    have h := fun e he => (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
      ((hz e he).trans (hab.trans hb))
    have hgood := freeze_good X C V W (X.goodOutput_of_shortGraph h)
    have he : X.selections.weight C W = X.selections.weight C W' :=
      hWeightLocal (fun x hx => (freeze_agrees B V W x hx).symm)
    rw [he]
    have hg' : graphGuard X.T' E a b W' = 1 := (guard_freeze X C V W a b).trans hguard
    change X.weightIn B C W' = ∑ σ : choices, f σ W
    unfold StepOn.weightIn
    rw [ite_eq_left hgood]
    apply Finset.sum_congr rfl
    intro σ hσ
    unfold f
    apply integral_congr_ae
    filter_upwards with η
    rw [marginal_frozen X C V (X.choice B m σ) a b hg hc (hlocal σ)]
    change _ = (graphGuard X.T' E a b W' : 𝕜) * _
    rw [hg',RCLike.ofReal_one,one_mul]
  refine ⟨fun j A => (hsum.1 j A).congr_of_eventuallyEq (heq j A),fun j hj A hA => ?_⟩
  rw [((heq j A).iteratedFDeriv ℝ j).eq_of_nhds]
  simpa using hsum.2 j hj A hA

end SigmaModel.IntegralBase

