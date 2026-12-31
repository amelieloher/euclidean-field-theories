module

public import SigmaModel.Statements.Cost.FibreEnergy
public import SigmaModel.Proofs.Bg.Forms.FibreFields.Measurable
public import SigmaModel.Proofs.Bg.Forms.Core.Proof
public import SigmaModel.Proofs.Bg.Forms.Laws.LawInstances
import SigmaModel.Proofs.Bg.Forms.Codifferential.Adjoint
import SigmaModel.Proofs.Bg.Laws.Kernel.Markov
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! A common countable smooth core for the conditional Hodge graphs (L4836–L4840). -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace SigmaModel.CostExteriorTwo

open Bg FormCalc FibreFields

variable {𝕜 : Type} [RCLike 𝕜] {n t w p : ℕ}

noncomputable section

/-- The conditional potential, with its irrelevant additive constant removed. -/
@[expose] def boxPotential (β : ℝ) (Q : Finset (Site t w)) (η : Config (Site t w) n) :
    (Q → Amb n) → ℝ :=
  pairPotential β (bondCount Subtype.val) (exteriorField Q η)

private theorem joint_potential_smooth {ι : Type} [Fintype ι] (β : ℝ)
    (c : ι → ι → ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : (ι → Amb n) × (ι → Amb n) =>
      pairPotential β c z.1 z.2) := by
  have h₁ (x : ι) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : (ι → Amb n) × (ι → Amb n) => z.1 x) :=
    (contDiff_apply ℝ (Amb n) x).comp contDiff_fst
  have h₂ (x : ι) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : (ι → Amb n) × (ι → Amb n) => z.2 x) :=
    (contDiff_apply ℝ (Amb n) x).comp contDiff_snd
  have hb (x y : ι) := (h₂ x).inner ℝ (h₂ y)
  have hg (x : ι) := (h₁ x).inner ℝ (h₂ x)
  unfold pairPotential
  fun_prop

theorem boxPotential_smooth (β : ℝ) (Q : Finset (Site t w)) (η : Config (Site t w) n) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (boxPotential β Q η) := by
  have hb (x y : Q) : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun u : Q → Amb n => ⟪u x, u y⟫_ℝ) :=
    (contDiff_apply ℝ (Amb n) x).inner ℝ (contDiff_apply ℝ (Amb n) y)
  have hg (x : Q) : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun u : Q → Amb n => ⟪exteriorField Q η x, u x⟫_ℝ) :=
    contDiff_const.inner ℝ (contDiff_apply ℝ (Amb n) x)
  unfold boxPotential pairPotential
  fun_prop

private theorem continuous_exteriorField (Q : Finset (Site t w)) :
    Continuous (exteriorField Q : Config (Site t w) n → Q → Amb n) := by
  apply continuous_pi
  intro x
  unfold exteriorField
  refine continuous_finsetSum _ fun i _ => Continuous.add ?_ ?_
  all_goals
    split
    · exact continuous_const
    · exact continuous_subtype_val.comp (continuous_apply _)

/-- The ambient codifferential depends continuously on both the spins and the exterior. -/
theorem continuous_boxCodiff (β : ℝ) (Q : Finset (Site t w))
    (sp : Q → ℝ) (a : Smooth 𝕜 Q n (p + 1)) :
    Continuous fun z : Config (Site t w) n × Config Q n =>
      a.codiff (boxPotential β Q z.1) sp z.2 := by
  let J (z : (Q → Amb n) × (Q → Amb n)) := pairPotential β (bondCount Subtype.val) z.1 z.2
  have hj : ContDiff ℝ (↑(⊤ : ℕ∞)) J := joint_potential_smooth β _
  have hf (b : Q × Fin n) : Continuous fun q : Config Q n => frame q b :=
    (Bg.Codifferential.smooth_ambFrame b).continuous.comp
      Bg.Codifferential.continuous_ambient
  have hd (b : Q × Fin n) : Continuous fun z : Config (Site t w) n × Config Q n =>
      fderiv ℝ (boxPotential β Q z.1) (ambient z.2) (frame z.2 b) := by
    have he (z : Config (Site t w) n × Config Q n) :
        fderiv ℝ (boxPotential β Q z.1) (ambient z.2) (frame z.2 b) =
          fderiv ℝ J (exteriorField Q z.1, ambient z.2) (0, frame z.2 b) := by
      let L := ContinuousLinearMap.inr ℝ (Q → Amb n) (Q → Amb n)
      have hL : HasFDerivAt (fun u : Q → Amb n => (exteriorField Q z.1, u)) L
          (ambient z.2) := (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
      exact congrArg (fun d : (Q → Amb n) →L[ℝ] ℝ => d (frame z.2 b))
        (((hj.differentiable (by simp) _).hasFDerivAt.comp _ hL).fderiv)
    have hc : Continuous fun z : Config (Site t w) n × Config Q n =>
        (exteriorField Q z.1, ambient z.2) :=
      ((continuous_exteriorField Q).comp continuous_fst).prodMk
        (Bg.Codifferential.continuous_ambient.comp continuous_snd)
    have hdj : ContDiff ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ J) := hj.fderiv_right (by simp)
    exact ((hdj.continuous.comp hc).clm_apply
      (continuous_const.prodMk ((hf b).comp continuous_snd))).congr fun z => (he z).symm
  have hv := (SmoothFormClass.proof 𝕜 Q n (p + 1) a sp).2.1
  apply continuous_pi
  intro I
  unfold Smooth.codiff
  refine continuous_finsetSum _ fun b _ => continuous_const.mul (Continuous.sub ?_ ?_)
  · exact (RCLike.continuous_ofReal.comp (hd b)).mul
      ((continuous_apply (Fin.cons b I)).comp (hv.comp continuous_snd))
  · exact (Bg.Codifferential.continuous_frameDeriv
      (Bg.Codifferential.smooth_coeff a (Fin.cons b I)) b).comp continuous_snd

private theorem condLaw_boxPotential (hn : 0 < n) (β : ℝ)
    (Q : Finset (Site t w)) (η : Config (Site t w) n) :
    ∃ c : ℝ, condLaw β Q η = expLaw fun u => boxPotential β Q η u + c := by
  obtain ⟨c, hc⟩ := (LawInstances.proof n t w hn β).1 Q η
  refine ⟨c, ?_⟩
  simpa [boxPotential] using hc (fun _ => 0) continuous_const

private theorem codiff_add_const {ι : Type} [Fintype ι]
    (U : (ι → Amb n) → ℝ) (c : ℝ) (s : ι → ℝ) (a : Smooth 𝕜 ι n (p + 1)) :
    a.codiff (fun u => U u + c) s = a.codiff U s := by
  funext q I
  simp only [Smooth.codiff, fderiv_add_const]

/-- The joint graph pair associated with a smooth form. -/
@[expose] def boxTrial (β : ℝ) (Q : Finset (Site t w)) (sp : Q → ℝ)
    (a : Smooth 𝕜 Q n (p + 1)) (η : Config (Site t w) n) :
    WithLp 2 (FormSp 𝕜 (condLaw β Q η) (p + 1) × PairSp 𝕜 (condLaw β Q η) p) :=
  let ν := condLaw β Q η
  WithLp.toLp 2 (cls ν a.val, WithLp.toLp 2
    (cls ν (a.codiff (boxPotential β Q η) sp), cls ν (a.ext sp)))

theorem boxTrial_mem (hn : 0 < n) (β : ℝ) (Q : Finset (Site t w)) (sp : Q → ℝ)
    (a : Smooth 𝕜 Q n (p + 1)) (η : Config (Site t w) n) :
    boxTrial β Q sp a η ∈ hodgeGraph 𝕜 (condLaw β Q η) sp p := by
  obtain ⟨c, hc⟩ := condLaw_boxPotential hn β Q η
  let U := boxPotential β Q η
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => U u + c) :=
    (boxPotential_smooth β Q η).add contDiff_const
  let ν := condLaw β Q η
  have : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β Q η
  have hA := (SmoothFormClass.proof 𝕜 Q n (p + 1) a sp).2.2 ν
  have hadj : GraphAdjoint (extGraph 𝕜 ν sp p) (cls ν a.val) (cls ν (a.codiff U sp)) := by
    let F (μ : Measure (Config Q n)) : Prop :=
      GraphAdjoint (extGraph 𝕜 μ sp p) (cls μ a.val) (cls μ (a.codiff U sp))
    change F (condLaw β Q η)
    rw [hc]
    dsimp only [F]
    rw [← codiff_add_const U c sp a]
    exact (SmoothFormCodiff.proof 𝕜 Q n p _ hs sp a).2
  exact ⟨hadj, hA.2.2⟩

end

end SigmaModel.CostExteriorTwo
