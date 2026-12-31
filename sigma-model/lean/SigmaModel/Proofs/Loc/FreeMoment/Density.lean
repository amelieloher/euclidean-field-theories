module

public import SigmaModel.Statements.Loc.Prefix
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FunProp

/-! Ambient derivatives of the Bayes density for `LocFreeMoment` (L3046–L3049, L3078). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LocFreeMoment

noncomputable section

private theorem compactIntegral_contDiff {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [ProperSpace U] [TopologicalSpace V] [CompactSpace V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [IsFiniteMeasure μ] {F : U × V → ℝ} {D : U × V → U →L[ℝ] ℝ}
    (hF : Continuous F) (hD : Continuous D)
    (hd : ∀ x v, HasFDerivAt (fun y => F (y, v)) (D (x, v)) x) :
    ContDiff ℝ 1 (fun x => ∫ v, F (x, v) ∂μ) := by
  have bound (x : U) :
      ∃ B : ℝ, ∀ y ∈ Metric.ball x 1, ∀ v, ‖D (y, v)‖ ≤ B := by
    obtain ⟨B, hB⟩ := ((isCompact_closedBall x 1).prod isCompact_univ).exists_bound_of_continuousOn
      hD.continuousOn
    exact ⟨B, fun y hy v => hB (y, v) ⟨Metric.ball_subset_closedBall hy, trivial⟩⟩
  have hdf (x : U) : HasFDerivAt (fun y => ∫ v, F (y, v) ∂μ)
      (∫ v, D (x, v) ∂μ) x := by
    obtain ⟨B, hB⟩ := bound x
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := Metric.ball x 1) (bound := fun _ => B) (Metric.ball_mem_nhds _ zero_lt_one)
      (Filter.Eventually.of_forall fun y =>
        (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun v y hy => hB y hy v) (integrable_const B)
      (Filter.Eventually.of_forall fun v y _ => hd y v)
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (hdf x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (fun y => ∫ v, F (y, v) ∂μ) = fun x => ∫ v, D (x, v) ∂μ
    from funext fun x => (hdf x).fderiv]
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨B, hB⟩ := bound x
  apply continuousAt_of_dominated (bound := fun _ => B)
  · exact Filter.Eventually.of_forall fun y =>
      (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x (show 0 < (1 : ℝ) by norm_num)] with y hy
    exact Filter.Eventually.of_forall fun v => hB y hy v
  · exact integrable_const B
  · exact Filter.Eventually.of_forall fun v =>
      (hD.comp (continuous_id.prodMk continuous_const)).continuousAt

open Bg

theorem blockKernel_congr {n : ℕ} (g : StepGrid) (b : ℝ)
    {u v : Lattice → Amb n} (h : ∀ k ∈ g.block, u k = v k) (z : Amb n) :
    g.blockKernel b u z = g.blockKernel b v z := by
  have hm : g.mean u = g.mean v :=
    Finset.sum_congr rfl fun k hk => congrArg _ (h k hk)
  unfold StepGrid.blockKernel
  dsimp only
  rw [hm]
  congr 2
  exact Finset.sum_congr rfl fun k hk => by rw [h k hk]

/-- The transition extended to ambient configurations. -/
def ambientTransition {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ) (i : ℕ)
    (p : (X.Grp i → Amb n) × (X.Grp (i + 1) → Amb n)) : ℝ :=
  ∏ Y, (g i).blockKernel (b i)
    (fun k => p.1 ((X.per i).siteOf (g i) (X.per (i + 1)) Y k)) (p.2 Y)

theorem ambientTransition_onSpins {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid)
    (b : ℕ → ℝ) (i : ℕ) (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) :
    ambientTransition X g b i (ambientConfig q, ambientConfig V) =
      X.locTransition g b i q V := by
  unfold ambientTransition TorusChain.locTransition ambientConfig
  rfl

theorem ambientTransition_smooth {n : ℕ} (hBlock : BlockKernel.Stmt) (hn : 2 ≤ n)
    (X : TorusChain) (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (i : ℕ)
    (hg : (g i).IsRegular A) (hb : 0 < b i) :
    ContDiff ℝ 1 (ambientTransition (n := n) X g b i) := by
  classical
  have h : ContDiff ℝ 1 (fun p : ((g i).block → Amb n) × Amb n =>
      (g i).blockKernel (b i)
        (fun k => if hk : k ∈ (g i).block then p.1 ⟨k, hk⟩ else 0) p.2) :=
    ((hBlock n (g i) A (b i) hn hg hb).1).of_le (by simp)
  unfold ambientTransition
  apply contDiff_prod
  intro Y _
  let R : ((X.Grp i → Amb n) × (X.Grp (i + 1) → Amb n)) → (g i).block → Amb n :=
    fun p k => p.1 ((X.per i).siteOf (g i) (X.per (i + 1)) Y k)
  have hR : ContDiff ℝ 1 R := by dsimp [R]; fun_prop
  have hV : ContDiff ℝ 1 (fun p : ((X.Grp i → Amb n) × (X.Grp (i + 1) → Amb n)) =>
      p.2 Y) := by fun_prop
  convert h.comp (hR.prodMk hV) using 1
  funext p
  exact blockKernel_congr _ _ (fun k hk => by simp [R, hk]) _

private theorem ambientConfig_continuous {G : Type*} {n : ℕ} :
    Continuous (ambientConfig (ι := G) (n := n)) :=
  continuous_pi fun k => continuous_subtype_val.comp (continuous_apply k)

theorem locTransition_pos {n : ℕ} (hBlock : BlockKernel.Stmt) (hn : 2 ≤ n)
    (X : TorusChain) (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (i : ℕ)
    (hg : (g i).IsRegular A) (hb : 0 < b i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) : 0 < X.locTransition g b i q V := by
  apply Finset.prod_pos
  intro Y _
  exact ((hBlock n (g i) A (b i) hn hg hb).2
    (fun k => q ((X.per i).siteOf (g i) (X.per (i + 1)) Y k))).1 (V Y)

theorem densityExtension {n : ℕ} (hBlock : BlockKernel.Stmt) (hn : 2 ≤ n)
    (X : TorusChain) (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ) (i : ℕ)
    (hreg : ∀ k < i, (g k).IsRegular A ∧ 0 < b k)
    (hcont : ∀ k < i, Continuous (X.locDensity (n := n) g b β k)) :
    ∃ F : (X.Grp i → Amb n) → ℝ, ContDiff ℝ 1 F ∧
      ∀ q : Config (X.Grp i) n, F (ambientConfig q) = X.locDensity g b β i q := by
  cases i with
  | zero =>
    let U : (X.Grp 0 → Amb n) → ℝ := fun q =>
      ∑ j : Fin 2, ∑ x, β / 2 * ‖q x - q (x + (X.per 0).proj (Bg.latticeStep j))‖ ^ 2
    have hU : ContDiff ℝ 1 U := by
      unfold U
      apply ContDiff.sum
      intro j _
      apply ContDiff.sum
      intro x _
      exact contDiff_const.mul (ContDiff.norm_sq ℝ (by fun_prop))
    exact ⟨fun q => Real.exp (-U q) / periodPartition (X.per 0).proj n β,
      hU.neg.exp.div_const _, fun _ => rfl⟩
  | succ i =>
    have hi : i < i + 1 := by omega
    obtain ⟨hg, hb⟩ := hreg i hi
    have hF := ambientTransition_smooth hBlock hn X g A b i hg hb
    let U := X.Grp (i + 1) → Amb n
    let V := Config (X.Grp i) n
    let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    let : IsFiniteMeasure (sphUnif n) := by unfold sphUnif; infer_instance
    let : IsFiniteMeasure (productUnif (X.Grp i) n) := by
      unfold productUnif
      infer_instance
    let E : U × V → ((X.Grp i → Amb n) × U) :=
      fun p => (ambientConfig p.2, p.1)
    let Φ : U × V → ℝ := fun p => X.locDensity g b β i p.2 * ambientTransition X g b i (E p)
    let D : U × V → U →L[ℝ] ℝ :=
      fun p => X.locDensity g b β i p.2 •
        (fderiv ℝ (ambientTransition X g b i) (E p)).comp (ContinuousLinearMap.inr ℝ _ _)
    have hE : Continuous E := (ambientConfig_continuous.comp continuous_snd).prodMk continuous_fst
    have hΦ : Continuous Φ :=
      ((hcont i hi).comp continuous_snd).mul (hF.continuous.comp hE)
    have hD : Continuous D := by
      apply (((hcont i hi).comp continuous_snd).smul ?_)
      exact (ContinuousLinearMap.compL ℝ _ _ _ |>.flip (ContinuousLinearMap.inr ℝ _ _)
        ).continuous.comp ((hF.continuous_fderiv (by simp)).comp hE)
    refine ⟨fun x => ∫ q, Φ (x, q) ∂productUnif _ _, compactIntegral_contDiff _ hΦ hD ?_, ?_⟩
    · intro x v
      have he : HasFDerivAt (fun y => (ambientConfig v, y))
          (ContinuousLinearMap.inr ℝ _ _) x :=
        (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
      exact (((hF.differentiable (by simp) (E (x, v))).hasFDerivAt.comp x he).const_mul
        (X.locDensity g b β i v))
    · intro q
      simp only [Φ, E, TorusChain.locDensity]
      rw [TorusChain.observed, StepGrid.observe, ← integral_div]
      congr 1
      funext v
      rw [ambientTransition_onSpins]
      unfold TorusChain.locTransition
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      ring

end

end SigmaModel.LocFreeMoment
