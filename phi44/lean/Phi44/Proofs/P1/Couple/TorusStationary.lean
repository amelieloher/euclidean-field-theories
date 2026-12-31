module

public import Phi44.Proofs.P1.Couple.FiniteGaussian
public import Phi44.Defs.S8b.Waves
public import Phi44.Proofs.P1.Couple.TranslationAverage
public import Phi44.Proofs.S1011.Cov.Transition
import Phi44.Proofs.P1.Couple.ScoreTranslation
import Phi44.Proofs.S1011.Cov.SpinFourier
import Phi44.Proofs.P1.Couple.ExportsWaveLocal

import Phi44.Proofs.P1.Couple.SpinTranslation

/-! Simultaneous uniform translation of the finite torus couplings,
as used in paper line 3348. -/

namespace Phi44.Proofs

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

private theorem field_measure_eq_of_dot {X : Type*} [Fintype X]
    {μ ν : Measure (X → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ w : X → ℝ, μ.map (fun z => w ⬝ᵥ z) = ν.map (fun z => w ⬝ᵥ z)) : μ = ν := by
  let e : (X → ℝ) → EuclideanSpace ℝ X := WithLp.toLp 2
  have he : Measurable e := by dsimp [e]; fun_prop
  have hback : Measurable (WithLp.ofLp : EuclideanSpace ℝ X → X → ℝ) := by fun_prop
  have hex : μ.map e = ν.map e := by
    apply Measure.ext_of_charFun
    funext w
    rw [charFun_map_eq_charFun_map_inner_one he.aemeasurable,
      charFun_map_eq_charFun_map_inner_one he.aemeasurable]
    have hw : (fun z => ⟪e z, w⟫) = fun z => WithLp.ofLp w ⬝ᵥ z := by
      funext z
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, e]
    rw [hw, h]
  have hpush := congrArg (Measure.map (WithLp.ofLp : EuclideanSpace ℝ X → X → ℝ)) hex
  rw [Measure.map_map hback he, Measure.map_map hback he] at hpush
  change μ.map id = ν.map id at hpush
  simpa only [Measure.map_id] using hpush

/-- A permutation preserving the entries of the covariance under simultaneous
application to both indices preserves the centered Gaussian law. -/
public theorem coupling_centredGaussian_permutation {X : Type*} [Fintype X] [DecidableEq X]
    (S : Matrix X X ℝ) (hS : S.PosSemidef) (σ : Equiv.Perm X)
    (hσ : ∀ x y, S (σ x) (σ y) = S x y) :
    (centredGaussian S).map (fun φ => φ ∘ σ) = centredGaussian S := by
  have hProb : IsProbabilityMeasure (centredGaussian S) := by
    unfold centredGaussian
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  let f (φ : X → ℝ) := φ ∘ σ
  have hf : Measurable f := Measurable.of_eval fun x => measurable_pi_apply (σ x)
  have : IsProbabilityMeasure ((centredGaussian S).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 hProb
  apply field_measure_eq_of_dot
  intro w
  have hw : Measurable (fun z => w ⬝ᵥ z) :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  have he : (fun z => w ⬝ᵥ z) ∘ f = fun z => (w ∘ σ.symm) ⬝ᵥ z := by
    funext z
    unfold dotProduct
    exact Fintype.sum_equiv σ _ _ fun i => by simp [f]
  have hq : (w ∘ σ.symm) ⬝ᵥ (S *ᵥ (w ∘ σ.symm)) = w ⬝ᵥ (S *ᵥ w) := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine (Fintype.sum_equiv σ _ _ fun x => ?_).symm
    exact Fintype.sum_equiv σ _ _ fun y => by simp only [Function.comp_apply, σ.symm_apply_apply, hσ]
  rw [Measure.map_map hw hf, he, centredGaussian_dotProduct S hS,
    centredGaussian_dotProduct S hS, hq]

/-- Simultaneous torus translation. -/
@[expose] public def couplingTorusShift {N : ℕ} (a : TorusSite N)
    (p : TorusField N × TorusField N) : TorusField N × TorusField N :=
  (fun x => p.1 (x + a), fun x => p.2 (x + a))

/-- Uniform translation makes the joint law stationary while preserving
the spin law, its matching Gaussian marginal and every squared wave error. -/
public theorem coupling_stationary_torus_average {N : ℕ} [NeZero N] (mass g : ℝ)
    (P : Measure (TorusField N × TorusField N)) [IsProbabilityMeasure P]
    (hP : P.map Prod.fst = torusGibbs N mass g)
    (hG : P.map Prod.snd = centredGaussian (covariance_secondMoments (torusGibbs N mass g)))
    (hS : (covariance_secondMoments (torusGibbs N mass g)).PosSemidef) :
    ∃ Q : Measure (TorusField N × TorusField N), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = torusGibbs N mass g ∧
      Q.map Prod.snd = centredGaussian (covariance_secondMoments (torusGibbs N mass g)) ∧
      (∀ a, Q.map (couplingTorusShift a) = Q) ∧
      ∀ j : TorusSite N,
        (∫⁻ p, ENNReal.ofReal (‖wave j (p.1 - p.2)‖ ^ 2) ∂Q) =
          ∫⁻ p, ENNReal.ofReal (‖wave j (p.1 - p.2)‖ ^ 2) ∂P := by
  let Q := couplingAverage (couplingTorusShift (N := N)) P
  have hm (a : TorusSite N) : Measurable (fun z : TorusField N => fun x => z (x + a)) :=
    Measurable.of_eval fun i => measurable_pi_apply (i + a)
  have hs (a : TorusSite N) : Measurable (couplingTorusShift a) :=
    ((hm a).comp measurable_fst).prodMk ((hm a).comp measurable_snd)
  have hGshift (a : TorusSite N) :
      (centredGaussian (covariance_secondMoments (torusGibbs N mass g))).map
        (fun z => z ∘ Equiv.addRight a) =
      centredGaussian (covariance_secondMoments (torusGibbs N mass g)) := by
    apply coupling_centredGaussian_permutation _ hS
    exact fun x y => covariance_torusGibbs_translate mass g a (fun z => z x * z y)
  refine ⟨Q, couplingAverage_isProbability _ hs P, ?_, ?_, ?_, ?_⟩
  · apply couplingAverage_marginal _ hs _ _ measurable_fst
    intro a
    change P.map ((fun z => z ∘ Equiv.addRight a) ∘ Prod.fst) = _
    have hm' : Measurable (fun z : TorusField N => z ∘ Equiv.addRight a) := hm a
    rw [← Measure.map_map hm' measurable_fst, hP]
    exact coupling_gibbsLaw_permutation (gibbsEnergy N mass g) (by unfold gibbsEnergy torusGrad; fun_prop)
      (Equiv.addRight a) (coupling_gibbsEnergy_translate mass g a)
  · apply couplingAverage_marginal _ hs _ _ measurable_snd
    intro a
    change P.map ((fun z => z ∘ Equiv.addRight a) ∘ Prod.snd) = _
    have hm' : Measurable (fun z : TorusField N => z ∘ Equiv.addRight a) := hm a
    rw [← Measure.map_map hm' measurable_snd, hG]
    exact hGshift a
  · apply couplingAverage_invariant _ hs
    intro x y
    funext p
    simp only [Function.comp_apply, couplingTorusShift, add_assoc]
  · intro j
    let F (p : TorusField N × TorusField N) := ENNReal.ofReal (‖wave j (p.1 - p.2)‖ ^ 2)
    have hF : Measurable F := by unfold F wave; fun_prop
    apply couplingAverage_integral_eq _ hs _ hF
    intro y
    apply lintegral_congr
    intro p
    change ENNReal.ofReal (‖wave j (fun x => (p.1 - p.2) (x + y))‖ ^ 2) = F p
    rw [CoupleLocal.exports_wave_translate, norm_mul, ← neg_mul, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal_mul_I, one_mul]

end Phi44.Proofs
