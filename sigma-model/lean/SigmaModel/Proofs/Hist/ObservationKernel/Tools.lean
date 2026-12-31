module

public import SigmaModel.Defs.Compact.Law
public import SigmaModel.Defs.Hist.Observation
public import SigmaModel.Proofs.Compact.Truncation.PenaltyBasics
public import SigmaModel.Proofs.Compact.Laws.Density
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Algebra and densities for HistoryObservationKernel (P2:L1809–1815, L1866–1878)

The pass product with omitted noise cutoffs is the identity of P2:L1144–1154; it is algebraic
and needs neither the column bounds nor the penalty domination of the allocation.
-/

public section

open MeasureTheory
open scoped ENNReal Pointwise

namespace SigmaModel.HistoryObservationKernel

open Compact Hist

/-- A product over the test labels, split by the five kinds of labels. -/
private theorem prod_testLabel (g : Grid) (G : g.TestLabel → ℝ) : (∏ j, G j) =
    (∏ j, G (.inl j)) *
        (((∏ e, G (.inr (.inl (.inl e)))) *
          ((∏ e, G (.inr (.inl (.inr (.inl e))))) * ∏ x, G (.inr (.inl (.inr (.inr x)))))) *
        ((∏ Y, G (.inr (.inr (.inl Y)))) * ∏ x, G (.inr (.inr (.inr x))))) := by
  have h : ∀ (G : g.InputChord ⊕ (Bond g.coarse ⊕ Bond g.coarse ⊕ g.X) ⊕ (g.Y ⊕ g.X) → ℝ),
      (∏ j, G j) = (∏ j, G (.inl j)) *
        (((∏ e, G (.inr (.inl (.inl e)))) *
          ((∏ e, G (.inr (.inl (.inr (.inl e))))) * ∏ x, G (.inr (.inl (.inr (.inr x)))))) *
        ((∏ Y, G (.inr (.inr (.inl Y)))) * ∏ x, G (.inr (.inr (.inr x))))) := by
    intro G
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type (fun j => G (.inr j)),
      Fintype.prod_sum_type (fun j => G (.inr (.inl j))),
      Fintype.prod_sum_type (fun j => G (.inr (.inl (.inr j)))),
      Fintype.prod_sum_type (fun j => G (.inr (.inr j)))]
  exact h G

/-- The product of the allocated passes with the noise cutoffs at `D` left out
(P2:L1144–1154). No bound on the allocation is used. -/
theorem prod_pass_omit {n : ℕ} {g : Grid} [LinearOrder g.TestLabel] (A : Allocation g)
    (φ : ℝ → ℝ) (d : Tests) (b θ : ℝ)
    (q : Config g.X n) (V : Config g.Y n) (S : Config g.X n) (D : Finset g.Y) :
    (∏ j ∈ Finset.univ \ observationCutoffLabels g D, A.pass φ d b θ q V S j) =
      Real.exp (-b * (θ * d.V V + d.Dres q S - d.V q - g.Nzero φ d q V)) *
        (∏ Y ∈ Finset.univ \ D, d.χ V Y) * ∏ x, d.ξ (residualChord q S x) := by
  classical
  have h0 : (∏ j ∈ Finset.univ \ observationCutoffLabels g D, A.pass φ d b θ q V S j) =
      ∏ j : g.TestLabel,
        if j ∈ observationCutoffLabels g D then 1 else A.pass φ d b θ q V S j := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
    exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
  rw [h0, prod_testLabel]
  have h1 (j : g.InputChord) : (Sum.inl j : g.TestLabel) ∉ observationCutoffLabels g D := by
    intro h
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp h
    cases h
  have h2 (j : Bond g.coarse ⊕ Bond g.coarse ⊕ g.X) :
      (Sum.inr (Sum.inl j) : g.TestLabel) ∉ observationCutoffLabels g D := by
    intro h
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp h
    cases h
  have h3 (x : g.X) :
      (Sum.inr (Sum.inr (Sum.inr x)) : g.TestLabel) ∉ observationCutoffLabels g D := by
    intro h
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp h
    cases h
  have h4 (y : g.Y) : (Sum.inr (Sum.inr (Sum.inl y)) : g.TestLabel) ∈
      observationCutoffLabels g D ↔ y ∈ D := by
    constructor
    · intro h
      obtain ⟨z, hz, h⟩ := Finset.mem_image.mp h
      cases h
      exact hz
    · exact fun h => Finset.mem_image_of_mem _ h
  set G : g.TestLabel → ℝ := fun j =>
    if j ∈ observationCutoffLabels g D then 1 else A.pass φ d b θ q V S j with hG
  have E1 : (∏ j, G (.inl j)) = ∏ j, A.pass φ d b θ q V S (.inl j) :=
    Finset.prod_congr rfl fun j _ => ite_eq_right (h1 j)
  have E2 : (∏ e, G (.inr (.inl (.inl e)))) =
      ∏ e, A.pass φ d b θ q V S (.inr (.inl (.inl e))) :=
    Finset.prod_congr rfl fun e _ => ite_eq_right (h2 (.inl e))
  have E3 : (∏ e, G (.inr (.inl (.inr (.inl e))))) =
      ∏ e, A.pass φ d b θ q V S (.inr (.inl (.inr (.inl e)))) :=
    Finset.prod_congr rfl fun e _ => ite_eq_right (h2 (.inr (.inl e)))
  have E4 : (∏ x, G (.inr (.inl (.inr (.inr x))))) =
      ∏ x, A.pass φ d b θ q V S (.inr (.inl (.inr (.inr x)))) :=
    Finset.prod_congr rfl fun x _ => ite_eq_right (h2 (.inr (.inr x)))
  have E5 : (∏ x, G (.inr (.inr (.inr x)))) =
      ∏ x, A.pass φ d b θ q V S (.inr (.inr (.inr x))) :=
    Finset.prod_congr rfl fun x _ => ite_eq_right (h3 x)
  have hD : (∏ Y, G (.inr (.inr (.inl Y)))) = ∏ Y ∈ Finset.univ \ D, d.χ V Y := by
    have : (∏ Y, G (.inr (.inr (.inl Y)))) =
        ∏ Y, if Y ∈ D then 1 else d.χ V Y :=
      Finset.prod_congr rfl fun y _ => by
        by_cases hy : y ∈ D
        · exact (ite_eq_left ((h4 y).mpr hy)).trans (ite_eq_left hy).symm
        · exact (ite_eq_right (mt (h4 y).mp hy)).trans (ite_eq_right hy).symm
    rw [this, Finset.prod_ite, Finset.prod_const_one, one_mul]
    exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
  rw [E1, E2, E3, E4, E5, hD]
  simp only [Allocation.pass, ← Real.exp_sum]
  rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← mul_assoc]
  congr 2
  congr 1
  have hV : d.V V = d.ζ * ∑ e, d.B d.δ (chord V e) := rfl
  have hR : d.Dres q S = d.ζ * ∑ x, d.B (d.kpen * d.δ) (residualChord q S x) := rfl
  have hq : d.V q + g.Nzero φ d q V =
      d.ζ * ∑ j, d.B (g.inputScale d j * d.δ) (g.inputChord φ q V j) := by
    rw [Fintype.sum_sum_type]
    simp only [Grid.inputScale, Grid.inputChord, one_mul, Tests.V, Grid.Nzero]
    ring
  have hq' : d.V q = d.ζ * (∑ j, d.B (g.inputScale d j * d.δ) (g.inputChord φ q V j)) -
      g.Nzero φ d q V := by linarith
  rw [hV, hR, hq']
  simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have e1 : ∑ j, ∑ e, A.H j e * d.B d.δ (chord V e) =
      ∑ e, (∑ j, A.H j e) * d.B d.δ (chord V e) := by
    rw [Finset.sum_comm]; simp only [Finset.sum_mul]
  have e2 : ∑ j, ∑ x, A.J j x * d.B (d.kpen * d.δ) (residualChord q S x) =
      ∑ x, (∑ j, A.J j x) * d.B (d.kpen * d.δ) (residualChord q S x) := by
    rw [Finset.sum_comm]; simp only [Finset.sum_mul]
  rw [e1, e2]
  simp only [mul_assoc, ← Finset.mul_sum, sub_mul, mul_sub, Finset.sum_sub_distrib]
  simp only [one_mul]
  ring

/-- The wall factor is nonzero only below the outer cap of the residual chord. -/
theorem residual_le_of_xi_ne_zero (d : Tests) (hσ : 0 < d.σ) {r : ℝ} (h : d.ξ r ≠ 0) :
    r ≤ 2 * d.σ := by
  unfold Tests.ξ at h
  split_ifs at h with hr
  · by_contra! hc
    have := pow_lt_pow_left₀ hc (by positivity : (0 : ℝ) ≤ 2 * d.σ) (by decide : 2 ≠ 0)
    nlinarith
  · exact (h rfl).elim

/-- The normalized noise weight is measurable jointly in the fine and coarse spins. -/
theorem measurable_noiseWeight {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (d : Tests) (b : ℝ) :
    Measurable (fun z : Config g.X n × Config g.Y n => g.noiseWeight φ d b z.1 z.2) := by
  have hN (Y : g.Y) :
      Measurable (fun z : Config g.X n × Config g.Y n => g.noiseChord φ z.1 z.2 Y) := by
    have hm : Continuous (fun z : Config g.X n × Config g.Y n => g.mean φ z.1 Y) := by
      unfold Grid.mean
      apply continuous_finsetSum
      intro x _
      have hx : Continuous (fun z : Config g.X n × Config g.Y n => (z.1 x : Amb n)) :=
        continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst)
      exact (continuous_const (y := g.Q φ Y x)).smul hx
    have hv : Continuous (fun z : Config g.X n × Config g.Y n => (z.2 Y : Amb n)) :=
      continuous_subtype_val.comp ((continuous_apply Y).comp continuous_snd)
    unfold Grid.noiseChord hat
    exact (hv.measurable.sub (hm.measurable.norm.inv.smul hm.measurable)).norm
  unfold Grid.noiseWeight Grid.Wzero Grid.Nzero
  refine (Real.measurable_exp.comp (measurable_const.mul (Measurable.add ?_ ?_))).mul ?_
  · exact Finset.measurable_sum _ fun Y _ => ((hN Y).pow_const 2).div_const 2
  · exact measurable_const.mul (Finset.measurable_sum _ fun Y _ =>
      (penalty_smooth d _).continuous.measurable.comp (hN Y))
  · exact Finset.measurable_prod _ fun Y _ => d.noiseCut.smooth.continuous.measurable.comp (hN Y)

/-- The first marginal of a density whose second variable integrates to a constant on the
support of the first factor. -/
theorem map_fst_withDensity_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {h : α → ℝ} {w : α → β → ℝ}
    {c : ℝ} (hh : Measurable h) (hw : Measurable (Function.uncurry w))
    (hh0 : ∀ a, 0 ≤ h a) (hw0 : ∀ a b, 0 ≤ w a b)
    (hint : ∀ a, h a ≠ 0 → Integrable (w a) ν ∧ ∫ b, w a b ∂ν = c) :
    ((μ.prod ν).withDensity fun r => ENNReal.ofReal (h r.1 * w r.1 r.2)).map Prod.fst =
      μ.withDensity fun a => ENNReal.ofReal (h a * c) := by
  have hm : Measurable (fun r : α × β => ENNReal.ofReal (h r.1 * w r.1 r.2)) :=
    ((hh.comp measurable_fst).mul hw).ennreal_ofReal
  ext A hA
  rw [Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA),
    withDensity_apply _ hA, show Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set β) by
      ext; simp, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun a => ?_
  by_cases ha : h a = 0
  · simp [ha]
  obtain ⟨hi, hc⟩ := hint a ha
  simp only [ENNReal.ofReal_mul (hh0 a)]
  have hwa : Measurable (fun b => ENNReal.ofReal (w a b)) :=
    (hw.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [lintegral_const_mul _ hwa, ← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (hw0 a)), hc]

section Weights

variable {r Γ X : Type*} [MeasurableSpace r] [MeasurableSpace Γ]

/-- The retained joint history law is a measurable kernel on all endpoints. -/
theorem measurable_joint (h : HistoryWeights r Γ X) [SFinite h.reference]
    (hw : Measurable (Function.uncurry h.weight)) : Measurable h.joint := by
  have hZ : Measurable h.Z := hw.stronglyMeasurable.integral_prod_right'.measurable
  have hd : Measurable (fun p : r × Γ => ENNReal.ofReal (h.weight p.1 p.2 / h.Z p.1)) :=
    (hw.div (hZ.comp measurable_fst)).ennreal_ofReal
  exact Measure.measurable_of_measurable_coe _ fun A hA =>
    measurable_density_map_apply (μ := h.reference) hd measurable_id hA

theorem lintegral_joint (h : HistoryWeights r Γ X) (hw : Measurable (Function.uncurry h.weight))
    (z : r) {F : r × Γ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂h.joint z =
      ∫⁻ γ, ENNReal.ofReal (h.weight z γ / h.Z z) * F (z, γ) ∂h.reference := by
  have hd : Measurable (fun γ => ENNReal.ofReal (h.weight z γ / h.Z z)) :=
    ((hw.comp (measurable_const.prodMk measurable_id)).div_const _).ennreal_ofReal
  have hF' : Measurable (fun γ => F (z, γ)) := hF.comp measurable_prodMk_left
  rw [HistoryWeights.joint, lintegral_map hF measurable_prodMk_left, HistoryWeights.law,
    lintegral_withDensity_eq_lintegral_mul _ hd hF']
  rfl

/-- The retained endpoint is the given one. -/
theorem joint_preimage_fst (h : HistoryWeights r Γ X) (z : r) (hz : IsProbabilityMeasure (h.law z))
    {B : Set r} (hB : MeasurableSet B) :
    h.joint z (Prod.fst ⁻¹' B) = B.indicator 1 z := by
  rw [HistoryWeights.joint, Measure.map_apply measurable_prodMk_left (measurable_fst hB)]
  by_cases hz' : z ∈ B
  · rw [show Prod.mk z ⁻¹' (Prod.fst ⁻¹' B) = (Set.univ : Set Γ) by ext; simp [hz'],
      measure_univ, Set.indicator_of_mem hz', Pi.one_apply]
  · rw [show Prod.mk z ⁻¹' (Prod.fst ⁻¹' B) = (∅ : Set Γ) by ext; simp [hz'],
      measure_empty, Set.indicator_of_notMem hz']

end Weights

/-- The uniform law on a sphere of positive dimension has no atoms. -/
theorem sphUnif_singleton {n : ℕ} (hn : 1 < n) (v : Sph n) : sphUnif n {v} = 0 := by
  let L : Submodule ℝ (Amb n) := Submodule.span ℝ {(v : Amb n)}
  have hL : L ≠ ⊤ := by
    have hdim : Module.finrank ℝ L ≤ 1 := by
      simpa [L] using finrank_span_le_card (R := ℝ) ({(v : Amb n)} : Set (Amb n))
    intro htop
    rw [htop, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at hdim
    exact (not_le.mpr hn) hdim
  have hcone : (volume : Measure (Amb n))
      (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' ({v} : Set (Sph n)))) = 0 := by
    apply measure_mono_null _ (Measure.addHaar_submodule volume L hL)
    rintro _ ⟨a, _, _, ⟨w, hw, rfl⟩, rfl⟩
    obtain rfl : w = v := hw
    exact L.smul_mem a (Submodule.subset_span (Set.mem_singleton _))
  rw [sphUnif, normalize, Measure.smul_apply,
    Measure.toSphere_apply' _ (measurableSet_singleton v), hcone, mul_zero, smul_zero]

/-- The joint area measure of spins on two finite sets has no atoms. -/
theorem productUnif_prod_singleton {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] {n : ℕ}
    (hn : 1 < n) (p : Config X n × Config Y n) :
    (productUnif X n).prod (productUnif Y n) {p} = 0 := by
  have := isProbabilityMeasure_sphUnif (n := n) (by omega)
  have : IsProbabilityMeasure (productUnif Y n) := by unfold productUnif; infer_instance
  obtain ⟨x⟩ := ‹Nonempty X›
  have h : productUnif X n {p.1} = 0 := by
    unfold productUnif
    refine measure_mono_null (t := Function.eval x ⁻¹' {p.1 x}) ?_
      (Measure.pi_eval_preimage_null (fun _ => sphUnif n) (sphUnif_singleton hn (p.1 x)))
    rintro q rfl
    rfl
  rw [show ({p} : Set (Config X n × Config Y n)) = {p.1} ×ˢ {p.2} by
    rw [Set.singleton_prod_singleton], Measure.prod_prod, h, zero_mul]

/-- Smoothness of the normalized extension gives continuity on the spin domain. -/
theorem continuousOn_of_normalizedExtension {X E : Type*} [Fintype X] {n : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Config X n → E} {D : Set (Config X n)}
    (h : ContinuousOn (normalizedExtension U) (ambientChart D)) : ContinuousOn U D := by
  have hc : Continuous (fun q : Config X n => fun x => (q x : Amb n)) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  refine (h.comp hc.continuousOn fun q hq => CompactLocalCentres.ambientChart_coe D q hq).congr
    fun q _ => ?_
  exact (CompactLocalCentres.normalizedExtension_coe U q).symm

end SigmaModel.HistoryObservationKernel
