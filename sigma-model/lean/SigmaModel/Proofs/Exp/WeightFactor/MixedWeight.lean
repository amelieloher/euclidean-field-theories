module

public import SigmaModel.Proofs.Exp.WeightFactor.MixedLocal
public import SigmaModel.Proofs.Exp.WeightFactor.ValueIntegral
public import SigmaModel.Proofs.Exp.IntegralBase.SumJets
import SigmaModel.Proofs.Exp.Invariant.Sample
import SigmaModel.Proofs.Exp.IntegralBase.GuardChoice
import SigmaModel.Proofs.Exp.IntegralBase.ChoiceIntegral

/-! # Common-law mixed weight as a finite sum of difference tests (L7080–L7092). -/

public section

namespace SigmaModel.WeightFactor

open Classical MeasureTheory Filter IntegralBase
open scoped Matrix Topology

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {X Y : StepOn 𝕜 n G G'} (C : Finset (StepLabel G G'))

local notation "B" => Y.selections.support C
local notation "m" => StepOn.patternOf C
local notation "E" => Y.selections.graph Y.T' C
local notation "choices" => (Y.drawn B m → Option Y.g.block)
local notation "f" => (fun V => X.weightWith Y C V-Y.selections.weight C V)

private theorem self_weight : Y.selections.weight C = Y.weightWith Y C := rfl

private theorem mixedWeight_good (V : Config G' n) (hV : Y.GoodOutput C V) :
    X.weightWith Y C V = ∑ σ : choices, ∫ η, ∫ Z,
      X.integrand B C V (Y.choice B m σ) (Y.sample B m V η Z) ∂Y.noise n B m
        ∂productUnif (Y.fixed B m) n := by
  unfold StepOn.weightWith
  exact ite_eq_left hV

private theorem mixedWeight_bad (V : Config G' n) (hV : ¬Y.GoodOutput C V) :
    X.weightWith Y C V = 0 := by
  unfold StepOn.weightWith
  exact ite_eq_right hV

/-- The two weights both vanish outside their shared output test. -/
theorem mixed_difference_bad (V : Config G' n) (hV : ¬Y.GoodOutput C V) :
    X.weightWith Y C V-Y.selections.weight C V = 0 := by
  rw [self_weight C,mixedWeight_bad C V hV,mixedWeight_bad C V hV,sub_self]

/-- The weight difference is the integral of the pointwise difference on the common law. -/
theorem mixed_difference_integral (hn : 0 < n) (V : Config G' n) (hV : Y.GoodOutput C V)
    (hX : X.WeightWithIntegrable Y C) (hY : Y.WeightWithIntegrable Y C) :
    X.weightWith Y C V-Y.selections.weight C V = ∑ σ : choices, ∫ η, ∫ Z,
      (X.integrand B C V (Y.choice B m σ) (Y.sample B m V η Z) -
       Y.integrand B C V (Y.choice B m σ) (Y.sample B m V η Z)) ∂Y.noise n B m
        ∂productUnif (Y.fixed B m) n := by
  rw [self_weight C,mixedWeight_good C V hV,mixedWeight_good C V hV]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  let μ := productUnif (Y.fixed B m) n
  let ν := Y.noise n B m
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure μ := by dsimp [μ,productUnif]; infer_instance
  let : IsProbabilityMeasure ν := ExpInvariant.probability_noise Y B m
  let F := fun p : Config (Y.fixed B m) n × (Y.free B m × Fin n → ℝ) =>
    X.integrand B C V (Y.choice B m σ) (Y.sample B m V p.1 p.2)
  let G := fun p : Config (Y.fixed B m) n × (Y.free B m × Fin n → ℝ) =>
    Y.integrand B C V (Y.choice B m σ) (Y.sample B m V p.1 p.2)
  have hF : Integrable F (μ.prod ν) := hX V hV σ
  have hG : Integrable G (μ.prod ν) := hY V hV σ
  rw [← integral_prod F hF,← integral_prod G hG,← integral_sub hF hG]
  exact integral_prod (F-G) (hF.sub hG)

/-- Locality of a selection integrated with the common sampling law. -/
theorem mixedWeight_local (hg : Y.g.IsLawful) (hc : Y.T.IsCoarse Y.g Y.T')
    (hout : ∀ σ : choices, ∀ q, DependsOn (fun V => X.integrand B C V (Y.choice B m σ) q)
      (B : Set G'))
    (hin : ∀ σ : choices, ∀ V, DependsOn (X.integrand B C V (Y.choice B m σ))
      ((readSites Y B C ∪ Y.fixed B m : Finset G) : Set G)) :
    DependsOn (X.weightWith Y C) (B : Set G') := by
  intro V W hVW
  have he : Y.GoodOutput C V ↔ Y.GoodOutput C W := by
    constructor <;> intro hgood l hl e he hm
    all_goals
      have hb := graph_on_support Y C e (Finset.mem_biUnion.mpr ⟨l,hl,he⟩)
      have hd := diff_output_congr Y B V W (fun y hy => (hVW y hy).symm) e hb
      first | rw [hd]; exact hgood l hl e he hm | rw [← hd]; exact hgood l hl e he hm
  by_cases hV : Y.GoodOutput C V
  · rw [mixedWeight_good C V hV,mixedWeight_good C W (he.mp hV)]
    apply Finset.sum_congr rfl
    intro σ _
    apply integral_congr_ae
    filter_upwards with η
    apply integral_congr_ae
    filter_upwards with Z
    have hqq : ∀ x ∈ ((readSites Y B C ∪ Y.fixed B m : Finset G) : Set G),
        Y.sample B m V η Z x = Y.sample B m W η Z x := by
      intro x hx
      have hx' : x ∈ Y.sites B := by
        rcases Finset.mem_union.mp hx with hx | hx
        · exact (Finset.mem_filter.mp (read_subset_free Y B C hx)).1
        · exact (Finset.mem_filter.mp hx).1
      exact (sample_on_region Y hg hc B m V W (fun y hy => (hVW y hy).symm) η Z x hx').symm
    exact (hout σ _ hVW).trans (hin σ W hqq)
  · rw [mixedWeight_bad C V hV,mixedWeight_bad C W (mt he.mpr hV)]

/-- Locality of the common-law difference on the selection region. -/
theorem mixed_difference_local (hg : Y.g.IsLawful) (hc : Y.T.IsCoarse Y.g Y.T')
    (houtX : ∀ σ : choices, ∀ q, DependsOn (fun V => X.integrand B C V (Y.choice B m σ) q)
      (B : Set G'))
    (houtY : ∀ σ : choices, ∀ q, DependsOn (fun V => Y.integrand B C V (Y.choice B m σ) q)
      (B : Set G'))
    (hinX : ∀ σ : choices, ∀ V, DependsOn (X.integrand B C V (Y.choice B m σ))
      ((readSites Y B C ∪ Y.fixed B m : Finset G) : Set G))
    (hinY : ∀ σ : choices, ∀ V, DependsOn (Y.integrand B C V (Y.choice B m σ))
      ((readSites Y B C ∪ Y.fixed B m : Finset G) : Set G)) :
    DependsOn f (B : Set G') := by
  rw [self_weight C]
  intro V W hVW
  exact congrArg₂ (·-·) (mixedWeight_local C hg hc houtX hinX hVW)
    (mixedWeight_local (X := Y) C hg hc houtY hinY hVW)

/-- Sum of local difference jets gives the actual mixed-weight jet on a short graph. -/
theorem mixed_from_tests (hn : 0 < n) (h : Common X Y) (base : Config G' n) {a b U : ℝ}
    (hab : a < b) (hb : b < (4*Y.u')^2) (hu : 0 < Y.u')
    (ha : ∀ e ∈ E, ‖Y.T'.diff base e‖^2 < a) (r : ℕ)
    (hX : X.WeightWithIntegrable Y C) (hY : Y.WeightWithIntegrable Y C)
    (houtX : ∀ σ : choices, ∀ q, DependsOn (fun V => X.integrand B C V (Y.choice B m σ) q)
      (B : Set G'))
    (houtY : ∀ σ : choices, ∀ q, DependsOn (fun V => Y.integrand B C V (Y.choice B m σ) q)
      (B : Set G'))
    (hdraw : ∀ σ : choices, JetAt r Y.u'
      (fun V => ∫ η, integrateTest Y C
        (mixedTest (X := X) (Y := Y) C base (Y.choice B m σ) a b) η V
          ∂productUnif (Y.fixed B m) n) base U) :
    JetAt r Y.u' f base ((Fintype.card choices : ℝ)*U) := by
  let g := fun (σ : choices) V => ∫ η, integrateTest Y C
    (mixedTest (X := X) (Y := Y) C base (Y.choice B m σ) a b) η V
      ∂productUnif (Y.fixed B m) n
  have hsum := jetAt_sum Y.u' base (Finset.univ : Finset choices) g U (fun σ _ => hdraw σ)
  have heq (j : ℕ) (A : Fin j → G' → Skew n) :
      (fun z => f (rotateSpins A z base)) =ᶠ[nhds 0]
      fun z => ∑ σ : choices, g σ (rotateSpins A z base) := by
    filter_upwards [graph_short_germ Y.T' E base A a ha,guard_one_germ Y.T' E hab base ha A]
      with z hz hguard
    let V := rotateSpins A z base
    let W := freezeConfig B base V
    have hshort : ∀ e ∈ E, ‖Y.T'.diff V e‖ < 4*Y.u' := fun e he =>
      (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp ((hz e he).trans (hab.trans hb))
    change X.weightWith Y C V-Y.selections.weight C V = _
    rw [mixed_difference_integral C hn V (Y.goodOutput_of_shortGraph hshort) hX hY]
    apply Finset.sum_congr rfl
    intro σ _
    unfold g integrateTest mixedTest localIntegrand
    have hB := h.support_eq C
    have hT : X.T' = Y.T' := by rw [h.same]
    rw [hB,h.graph,hT]
    have hG : graphGuard Y.T' E a b (freezeConfig B base (rotateSpins A z base)) = 1 :=
      (guard_freeze Y C base V a b).trans hguard
    simp only [hG,RCLike.ofReal_one,one_mul]
    apply integral_congr_ae
    filter_upwards with η
    apply integral_congr_ae
    filter_upwards with Z
    have hVW : ∀ x ∈ (B : Set G'), V x = W x :=
      fun x hx => (freeze_agrees B base V x hx).symm
    exact congrArg₂ (·-·) (houtX σ _ hVW) (houtY σ _ hVW)
  refine ⟨fun j A => (hsum.1 j A).congr_of_eventuallyEq (heq j A),fun j hj A hA => ?_⟩
  rw [((heq j A).iteratedFDeriv ℝ j).eq_of_nhds]
  simpa using hsum.2 j hj A hA

end SigmaModel.WeightFactor


