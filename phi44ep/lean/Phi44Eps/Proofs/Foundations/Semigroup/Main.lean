module

public import Phi44Eps.Statements.Foundations.P1b.Dynamics
import Phi44Eps.Proofs.Foundations.FormDomain.WeakGradient
import Phi44Eps.Proofs.Foundations.Semigroup.Limit
import Phi44Eps.Proofs.Foundations.Semigroup.Resolvent

/-!
# The semigroup of the closed gradient form

Proof of `Phi44Eps.DiffusionSemigroupProperties.Stmt` (paper, lines 5673, 5814, 5820, 5831, 6126–6177). The gradient is closable since it commutes with mollification on the form domain. The literal limit
`diffusionSemigroup` is the semigroup of the Yosida approximation of the resolvents.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace

namespace Phi44Eps.Proofs

private theorem eq_zero_of_inFormDomain_zero {X : Type} [Fintype X] [DecidableEq X] {U : (X → ℝ) → ℝ} (hU : Continuous U) [IsProbabilityMeasure (gibbsMeasure U)]
    (V : Lp (EuclideanSpace ℝ X) 2 (gibbsMeasure U)) (h : InFormDomain (gibbsMeasure U) 0 V) : V = 0 := by
  have h₀ : FormDomain.HasFormGradient (gibbsMeasure U) (fun _ => 0) V := (FormDomain.hasFormGradient_coe h).congr (Lp.coeFn_zero _ _ _) EventuallyEq.rfl
  have hm (j : ℕ) : FormDomain.moll j (fun _ : X → ℝ => (0 : ℝ)) = fun _ => 0 := by
    funext p
    rw [FormDomain.moll_eq_swap]
    simp
  have hx (x : X) : ∀ᵐ φ ∂gibbsMeasure U, (V φ).ofLp x = 0 := by
    have hL := FormDomain.locallyIntegrable_of_memLp hU (FormDomain.memLp_component (Lp.memLp V) x)
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [FormDomain.moll_ae_tendsto hL] with p hp
    refine tendsto_nhds_unique hp (tendsto_const_nhds.congr fun j => ?_)
    rw [← h₀.fderiv_moll hU j p x, hm]
    simp
  refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
  filter_upwards [ae_all_iff.2 hx] with φ hφ
  ext x
  exact hφ x

private theorem iterate_eq {X : Type} [Fintype X] [DecidableEq X] (B : Matrix X X ℝ) (μ : Measure (X → ℝ)) (κ : ℝ) (k : ℕ) (f : Lp ℝ 2 μ) :
    (diffusionResolvent B μ κ)^[k] f = (Semigroup.resolventCLM B μ κ ^ k) f :=
  (congrFun (FunLike.coe_pow_eq_iterate (Semigroup.resolventCLM B μ κ) k) f).symm

/-- The literal limit is the semigroup of the Yosida approximation. -/
private theorem diffusionSemigroup_eq {X : Type} [Fintype X] [DecidableEq X] (B : Matrix X X ℝ) (μ : Measure (X → ℝ)) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 ≤ t) (f : Lp ℝ 2 μ) :
    diffusionSemigroup B μ t f = Semigroup.yosidaLimit (Semigroup.resolventCLM B μ) t f := by
  have hR := Semigroup.isResolventFamily_resolventCLM (μ := μ) B
  rw [diffusionSemigroup]
  split_ifs with h
  · rw [h, hR.yosidaLimit_zero]
  · simp only [iterate_eq]
    exact (hR.tendsto_pow (lt_of_le_of_ne ht (Ne.symm h)) f).limUnder_eq

theorem diffusionSemigroupProperties : Phi44Eps.DiffusionSemigroupProperties.Stmt := by
  intro X _ _ B U _ hU μ hμ hP
  refine ⟨?_, fun f => ?_⟩
  · subst hμ
    exact @eq_zero_of_inFormDomain_zero X _ _ U hU.continuous hP
  have hR := Semigroup.isResolventFamily_resolventCLM (μ := μ) B
  have hT {t : ℝ} (ht : 0 ≤ t) (f : Lp ℝ 2 μ) := diffusionSemigroup_eq B μ ht f
  refine ⟨fun κ hκ => Semigroup.diffusionResponse_eq B hκ f, fun t ht => ?_, fun s t hs ht => ?_, fun t h ht => ?_, fun t ht => ?_, ?_, fun κ hκ => ?_⟩
  · simp only [iterate_eq, hT ht.le]
    exact hR.tendsto_pow ht f
  · rw [hT (add_nonneg hs ht), hT ht, hT hs, hR.yosidaLimit_add hs ht]
  · rcases ht.eq_or_lt with rfl | h₀
    · rw [hT le_rfl, hT le_rfl, hR.yosidaLimit_zero, hR.yosidaLimit_zero]
    · rw [hT ht, hT ht]
      exact hR.inner_yosidaLimit (fun κ hκ f h => Semigroup.inner_resolventCLM B hκ f h) h₀ f h
  · rw [hT ht]
    exact hR.norm_yosidaLimit_le ht f
  · exact (hR.continuousOn_yosidaLimit f).congr fun t ht => hT ht f
  · rw [← Semigroup.resolventCLM_apply, hR.resolvent_eq_integral hκ f]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by simp only [hT (le_of_lt ht)]

end Phi44Eps.Proofs
