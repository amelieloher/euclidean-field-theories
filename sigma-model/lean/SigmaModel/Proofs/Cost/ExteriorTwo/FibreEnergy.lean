module

public import SigmaModel.Proofs.Cost.ExteriorTwo.CommonCore
public import SigmaModel.Proofs.Cost.ExteriorTwo.PenalisedEnergy
public import SigmaModel.Proofs.Cost.ExteriorTwo.MeasureNorm
import SigmaModel.Proofs.Screen.Interior.Labels
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! CostFibreEnergyMeasurable at L4752–L4753, L4836–L4840 and L4940. -/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal

namespace SigmaModel

open Bg FormCalc FibreFields CostExteriorTwo ScreenInterior

variable {𝕜 : Type} [RCLike 𝕜] {n p t w : ℕ}

private theorem measurable_boxArr (Q : Finset (Site t w))
    (V : Config (Site t w) n → Idx (Site t w) n (p + 1) → 𝕜) (hV : Measurable V) :
    Measurable fun z : Config (Site t w) n × Config Q n => boxArr Q V z.1 z.2 := by
  refine Measurable.of_eval fun I => ?_
  exact (measurable_pi_apply _).comp (hV.comp (LawKernel.continuous_glue_joint Q).measurable)

private theorem measurable_trial_val (Q : Finset (Site t w)) (sp : Q → ℝ)
    (a : Smooth 𝕜 Q n (p + 1)) :
    Measurable fun z : Config (Site t w) n × Config Q n => a.val z.2 :=
  (SmoothFormClass.proof 𝕜 Q n (p + 1) a sp).2.1.measurable.comp measurable_snd

private theorem measurable_cond_norm {d : ℕ} (hn : 0 < n) (β : ℝ)
    (Q : Finset (Site t w)) (W : Config (Site t w) n × Config Q n → Idx Q n d → 𝕜)
    (hW : Measurable W) :
    Measurable fun η => ‖cls (condLaw β Q η) (fun q => W (η, q))‖ := by
  let κ : Kernel (Config (Site t w) n) (Config Q n) := conditionalKernel hn β Q
  let : IsMarkovKernel κ := ⟨isProbabilityMeasure_condLaw hn β Q⟩
  have hk : ∀ η, IsFiniteMeasure (κ η) := fun η => by
    change IsFiniteMeasure (condLaw β Q η)
    let := isProbabilityMeasure_condLaw hn β Q η
    infer_instance
  have h := measurable_norm_cls (𝕜 := 𝕜) (ι := Q) (n := n) (p := d) κ hk W hW
  have he : (fun η => ‖cls (κ η) (fun q => W (η, q))‖) =
      fun η => ‖cls (condLaw β Q η) (fun q => W (η, q))‖ := by
    funext η
    exact congrArg (fun μ : Measure (Config Q n) => ‖cls μ (fun q => W (η, q))‖)
      (conditionalKernel_apply hn β Q η)
  rw [he] at h
  exact h

private theorem measurable_trial_sq (hn : 0 < n) (β : ℝ) (Q : Finset (Site t w))
    (sp : Q → ℝ) (a : Smooth 𝕜 Q n (p + 1)) :
    Measurable fun η => ‖boxTrial β Q sp a η‖ ^ 2 := by
  have hA := measurable_cond_norm hn β Q (fun z => a.val z.2) (measurable_trial_val Q sp a)
  have hB := measurable_cond_norm hn β Q
    (fun z => a.codiff (boxPotential β Q z.1) sp z.2)
    (continuous_boxCodiff β Q sp a).measurable
  have hD := measurable_cond_norm hn β Q (fun z => a.ext sp z.2) (by
    simp_rw [← Smooth.val_d]
    exact (SmoothFormClass.proof 𝕜 Q n (p + 1 + 1) (a.d sp) sp).2.1.measurable.comp
      measurable_snd)
  have he : (fun η => ‖boxTrial β Q sp a η‖ ^ 2) = fun η =>
      ‖cls (condLaw β Q η) a.val‖ ^ 2 +
      (‖cls (condLaw β Q η) (a.codiff (boxPotential β Q η) sp)‖ ^ 2 +
        ‖cls (condLaw β Q η) (a.ext sp)‖ ^ 2) := by
    funext η
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 (boxTrial β Q sp a η).snd]
    rfl
  rw [he]
  exact (hA.pow_const 2).add ((hB.pow_const 2).add (hD.pow_const 2))

private theorem measurable_cond_inner (hn : 0 < n) (β : ℝ) (Q : Finset (Site t w))
    (sp : Q → ℝ) (a : Smooth 𝕜 Q n (p + 1))
    (V : Config (Site t w) n → Idx (Site t w) n (p + 1) → 𝕜) (hV : Measurable V) :
    Measurable fun η => ⟪boxCls β Q V η, cls (condLaw β Q η) a.val⟫_𝕜 := by
  let κ : Kernel (Config (Site t w) n) (Config Q n) := conditionalKernel hn β Q
  let : IsMarkovKernel κ := ⟨isProbabilityMeasure_condLaw hn β Q⟩
  have hA (η : Config (Site t w) n) : IsClass (cls (κ η) a.val) a.val := by
    let := isProbabilityMeasure_condLaw hn β Q η
    change IsClass (cls (condLaw β Q η) a.val) a.val
    exact ((SmoothFormClass.proof 𝕜 Q n (p + 1) a sp).2.2 (condLaw β Q η)).1
  have h := measurable_inner_cls_of_class (𝕜 := 𝕜) (ι := Q) (n := n) (p := p + 1)
    κ (fun z => boxArr Q V z.1 z.2) (fun z => a.val z.2)
    (measurable_boxArr Q V hV) (measurable_trial_val Q sp a) (fun η => cls (κ η) a.val) hA
  have he : (fun η => ⟪cls (κ η) (fun q => boxArr Q V η q), cls (κ η) a.val⟫_𝕜) =
      fun η => ⟪boxCls β Q V η, cls (condLaw β Q η) a.val⟫_𝕜 := by
    funext η
    exact congrArg (fun μ : Measure (Config Q n) =>
      ⟪cls μ (boxArr Q V η), cls μ a.val⟫_𝕜) (conditionalKernel_apply hn β Q η)
  rw [he] at h
  exact h

private theorem measurable_trial_diff_sq (hn : 0 < n) (β : ℝ) (Q : Finset (Site t w))
    (sp : Q → ℝ) (a : Smooth 𝕜 Q n (p + 1))
    (V : Config (Site t w) n → Idx (Site t w) n (p + 1) → 𝕜) (hV : Measurable V) :
    Measurable fun η => ‖(boxTrial β Q sp a η).fst - boxCls β Q V η‖ ^ 2 := by
  have hnorm := measurable_cond_norm hn β Q (fun z => boxArr Q V z.1 z.2)
    (measurable_boxArr Q V hV)
  have hA := measurable_cond_norm hn β Q (fun z => a.val z.2) (measurable_trial_val Q sp a)
  have hpair := measurable_cond_inner hn β Q sp a V hV
  have he : (fun η => ‖(boxTrial β Q sp a η).fst - boxCls β Q V η‖ ^ 2) =
      fun η => ‖boxCls β Q V η‖ ^ 2 + ‖cls (condLaw β Q η) a.val‖ ^ 2 -
        2 * RCLike.re ⟪boxCls β Q V η, cls (condLaw β Q η) a.val⟫_𝕜 := by
    funext η
    change ‖cls (condLaw β Q η) a.val - boxCls β Q V η‖ ^ 2 = _
    rw [norm_sub_rev, norm_sub_sq (𝕜 := 𝕜)]
    ring
  rw [he]
  exact ((hnorm.pow_const 2).add (hA.pow_const 2)).sub
    (measurable_const.mul (RCLike.continuous_re.measurable.comp hpair))

private theorem fibre_energy_formula (hn : 0 < n)
    (β : ℝ) (Q : Finset (Site t w)) (sp : Q → ℝ)
    (V : Config (Site t w) n → Idx (Site t w) n (p + 1) → 𝕜)
    (a : ℕ → Smooth 𝕜 Q n (p + 1)) (η : Config (Site t w) n)
    (ha : (hodgeGraph 𝕜 (condLaw β Q η) sp p : Set _) ⊆
      closure (Set.range fun k => boxTrial β Q sp (a k) η)) :
    hodgeEnergy sp (boxCls β Q V η) =
      ⨆ k : ℕ, ⨅ j : ℕ, ENNReal.ofReal (‖boxTrial β Q sp (a j) η‖ ^ 2 +
        (k : ℝ) * ‖(boxTrial β Q sp (a j) η).fst - boxCls β Q V η‖ ^ 2) := by
  let ν := condLaw β Q η
  let G := hodgeGraph 𝕜 ν sp p
  let L := WithLp.fstL 2 𝕜 (FormSp 𝕜 ν (p + 1)) (PairSp 𝕜 ν p)
  exact energy_eq_penalised G (isClosed_jointGraph _ _ (Submodule.isClosed_topologicalClosure _))
    L (boxCls β Q V η) (fun j => boxTrial β Q sp (a j) η)
    (fun j => boxTrial_mem hn β Q sp (a j) η) ha

theorem CostFibreEnergyMeasurable.proof : CostFibreEnergyMeasurable.Stmt := by
  intro 𝕜 _ n p t w hn β Q sp _ V hV
  have hn' : 0 < n := by omega
  obtain ⟨a, ha⟩ := exists_common_hodge_core (𝕜 := 𝕜) (p := p) hn β Q sp
  simp_rw [fibre_energy_formula hn' β Q sp V a _ (ha _)]
  exact Measurable.iSup fun k => Measurable.iInf fun j =>
    ((measurable_trial_sq hn' β Q sp (a j)).add
      (measurable_const.mul (measurable_trial_diff_sq hn' β Q sp (a j) V hV))).ennreal_ofReal

end SigmaModel


