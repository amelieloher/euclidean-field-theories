module

public import SigmaModel.Proofs.Screen.Interior.Labels
public import SigmaModel.Proofs.Screen.Interior.Energy
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Conditional averaging for ScreenInterior

Measurability, integrability and exterior Cauchy–Schwarz for L6012–L6022.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.ScreenInterior

open FormCalc Bg

noncomputable section

theorem rotation_box_eq {n t w : ℕ} (X : Finset (Site t w))
    (A : Matrix (Fin n) (Fin n) ℝ) (f : Site t w → ℝ) (η : Config (Site t w) n) :
    boxArr X (rotArr f (fun _ => A)) η = rotArr (fun x : X => f x) (fun _ => A) := by
  funext q I
  simp only [boxArr, rotArr, oneArr, glue_of_mem q η (I 0).1.property]

private theorem rotation_box_measurable {n t w : ℕ} (X : Finset (Site t w))
    (A : Matrix (Fin n) (Fin n) ℝ) (f : Site t w → ℝ) :
    Measurable fun z : Config (Site t w) n × Config X n =>
      boxArr X (rotArr f (fun _ => A)) z.1 z.2 := by
  refine Measurable.of_eval fun I => ?_
  have h := ((PiLp.continuous_apply 2 _ I).comp
    (continuous_rotation_box X A f)).measurable
  convert h using 1
  funext z
  change _ = arr (boxArr X (rotArr f (fun _ => A)) z.1 z.2) I
  simp [arr]

/-- Rotation sources are square integrable under each conditional law. -/
theorem rotation_box_memLp {n t w : ℕ} (hn : 0 < n) (β : ℝ)
    (X : Finset (Site t w)) (A : Matrix (Fin n) (Fin n) ℝ) (f : Site t w → ℝ)
    (η : Config (Site t w) n) :
    MemLp (fun q => arr (boxArr X (rotArr f (fun _ => A)) η q)) 2 (condLaw β X η) := by
  have := isProbabilityMeasure_condLaw hn β X η
  exact ((continuous_rotation_box X A f).comp
    (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private theorem rotation_box_norm_bound {n t w : ℕ} (hn : 0 < n)
    (β : ℝ) (X : Finset (Site t w)) (A : Matrix (Fin n) (Fin n) ℝ) (f : Site t w → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ η, ‖boxCls β X (rotArr f (fun _ => A)) η‖ ≤ K := by
  have := isProbabilityMeasure_sphUnif hn
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphUnif n)
  let η₀ : Config (Site t w) n := fun _ => s
  have hc := ((continuous_rotation_box X A f).comp
    ((continuous_const (y := η₀)).prodMk (continuous_id (X := Config X n)))).norm
  obtain ⟨K, hK⟩ := (isCompact_univ.image hc).bddAbove
  refine ⟨max K 0, le_max_right _ _, fun η => ?_⟩
  let ν := condLaw β X η
  have : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β X η
  let W := boxArr X (rotArr f (fun _ => A)) η
  have hW : MemLp (fun q => arr (W q)) 2 ν := rotation_box_memLp hn β X A f η
  have hLp : ‖hW.toLp (fun q => arr (W q))‖ ≤ max K 0 := by
    have he := Lp.norm_le_of_ae_bound (le_max_right K 0)
      (f := hW.toLp (fun q => arr (W q))) (by
        filter_upwards [hW.coeFn_toLp] with q hq
        rw [hq]
        have hp := hK (Set.mem_image_of_mem _ (Set.mem_univ q))
        change ‖arr (boxArr X (rotArr f (fun _ => A)) η₀ q)‖ ≤ K at hp
        simpa only [W, rotation_box_eq X A f] using hp.trans (le_max_left K 0))
    simpa [measureUnivNNReal] using he
  unfold boxCls cls
  rw [dite_eq_left hW]
  exact ((formSpace ℝ ν 1).norm_orthogonalProjectionOnto_apply_le _).trans hLp

/-- Measurability of the rotation minimum and its pairing with a second rotation amplitude. -/
theorem rotation_measurable (hf : FibreMeasurable.Stmt) {n t w : ℕ} (hn : 0 < n)
    (β h : ℝ) (X : Finset (Site t w)) (A : Matrix (Fin n) (Fin n) ℝ)
    (f g : Site t w → ℝ) :
    Measurable (fun η => ‖boxPair β h X (rotArr f (fun _ => A)) η‖) ∧
    Measurable (fun η => ⟪boxCls β X (rotArr g (fun _ => A)) η,
      (boxPair β h X (rotArr f (fun _ => A)) η).fst⟫_ℝ) := by
  let κ := conditionalKernel (n := n) hn β X
  let : ProbabilityTheory.IsMarkovKernel κ := inferInstanceAs
    (ProbabilityTheory.IsMarkovKernel (conditionalKernel (n := n) hn β X))
  have hfinite (η) : IsFiniteMeasure (κ η) := by
    have := isProbabilityMeasure_condLaw hn β X η
    exact inferInstanceAs (IsFiniteMeasure (condLaw β X η))
  have H := hf ℝ X n 1 (Config (Site t w) n) κ hfinite (fun _ => h / √β)
    (fun z => boxArr X (rotArr f (fun _ => A)) z.1 z.2) (rotation_box_measurable X A f)
  have hp := H.2.2.1 (fun z => boxArr X (rotArr g (fun _ => A)) z.1 z.2)
    (rotation_box_measurable X A g)
  refine ⟨?_, ?_⟩
  · exact H.1
  · exact hp

/-- Measurability of the site terms in the localization identity. -/
theorem rotation_sites_measurable (hf : FibreLabelsMeasurable.Stmt)
    {n t w : ℕ} (hn : 0 < n) (β h : ℝ) (X : Finset (Site t w))
    (A : Matrix (Fin n) (Fin n) ℝ) (f : Site t w → ℝ) (x y : X) :
    Measurable fun η => sitePair (boxPair β h X (rotArr f (fun _ => A)) η).fst x y := by
  let κ := conditionalKernel (n := n) hn β X
  let : ProbabilityTheory.IsMarkovKernel κ := inferInstanceAs
    (ProbabilityTheory.IsMarkovKernel (conditionalKernel (n := n) hn β X))
  have hfinite (η) : IsFiniteMeasure (κ η) := by
    have := isProbabilityMeasure_condLaw hn β X η
    exact inferInstanceAs (IsFiniteMeasure (condLaw β X η))
  exact (hf ℝ X n 0 (Config (Site t w) n) κ hfinite (fun _ => h / √β)
    (fun z => boxArr X (rotArr f (fun _ => A)) z.1 z.2) (rotation_box_measurable X A f) x y).1

/-- Rotation residual norms are square integrable in every finite exterior measure. -/
theorem rotation_memLp (hf : FibreMeasurable.Stmt) {n t w : ℕ} (hn : 0 < n)
    (β h : ℝ) (X : Finset (Site t w)) (A : Matrix (Fin n) (Fin n) ℝ) (f : Site t w → ℝ)
    (μ : Measure (Config (Site t w) n)) [IsFiniteMeasure μ] :
    MemLp (fun η => ‖boxPair β h X (rotArr f (fun _ => A)) η‖) 2 μ := by
  obtain ⟨K, hK, hb⟩ := rotation_box_norm_bound hn β X A f
  apply (memLp_const (p := 2) (μ := μ) K).of_le
    (rotation_measurable hf hn β h X A f f).1.aestronglyMeasurable
  filter_upwards [] with η
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hK]
  exact (residual_norm_le _ _).trans (hb η)

/-- The exterior pairing is integrable and satisfies Cauchy–Schwarz for the two minima. -/
theorem rotation_pair_integral (hf : FibreMeasurable.Stmt)
    {n t w : ℕ} (hn : 0 < n) (β h : ℝ) (X : Finset (Site t w))
    (A : Matrix (Fin n) (Fin n) ℝ) (f g : Site t w → ℝ)
    (μ : Measure (Config (Site t w) n)) [IsFiniteMeasure μ] :
    let N := fun r η => ‖boxPair β h X (rotArr r (fun _ => A)) η‖
    let F := fun η => ⟪boxCls β X (rotArr g (fun _ => A)) η,
      (boxPair β h X (rotArr f (fun _ => A)) η).fst⟫_ℝ
    Integrable F μ ∧ |∫ η, F η ∂μ| ≤ √((∫ η, N f η ^ 2 ∂μ) * (∫ η, N g η ^ 2 ∂μ)) := by
  intro N F
  have hm (r : Site t w → ℝ) : MemLp (N r) 2 μ := rotation_memLp hf hn β h X A r μ
  have hpoint (η) : |F η| ≤ N f η * N g η := by
    let G := extGraph ℝ (condLaw β X η) (fun _ => h / √β) 1
    have he := residual_pair_bound G (boxCls β X (rotArr g (fun _ => A)) η)
      (boxPair β h X (rotArr f (fun _ => A)) η) (G.starProjection_apply_mem _)
    rw [mul_comm]
    exact he
  have hprod : Integrable (fun η => N f η * N g η) μ := (hm f).integrable_mul (hm g)
  have hF : Integrable F μ :=
    hprod.mono' (rotation_measurable hf hn β h X A f g).2.aestronglyMeasurable
      (.of_forall fun η => by rw [Real.norm_eq_abs]; exact hpoint η)
  refine ⟨hF, ?_⟩
  have hcs : (∫ η, N f η * N g η ∂μ) ≤
      √(∫ η, N f η ^ 2 ∂μ) * √(∫ η, N g η ^ 2 ∂μ) := by
    have hh : Real.HolderConjugate 2 2 := by norm_num [Real.holderConjugate_iff]
    have h₂ : ENNReal.ofReal 2 = 2 := by norm_num
    have he := integral_mul_le_Lp_mul_Lq_of_nonneg (f := N f) (g := N g) hh
      (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => norm_nonneg _)
      (by simpa only [h₂] using hm f) (by simpa only [h₂] using hm g)
    simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using he
  rw [Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
  apply le_trans abs_integral_le_integral_abs
  exact (integral_mono_ae hF.abs hprod (.of_forall hpoint)).trans hcs

end

end SigmaModel.ScreenInterior
