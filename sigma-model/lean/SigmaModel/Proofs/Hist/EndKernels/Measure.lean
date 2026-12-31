module

public import SigmaModel.Defs.Compact.Law
public import SigmaModel.Proofs.Compact.Laws.Density
public import SigmaModel.Proofs.Bg.Laws.Tower.Density

/-!
# Densities and history weights for the end kernels (P2:L1809–1815, L1866–1890)

General facts used by HistoryInitialKernel and HistoryTerminalKernel: the normalization of
a real density, pushforward of a density by a measurable equivalence, and the
disintegration of a weighted product along the law of a `HistoryWeights`.
-/

public section

open MeasureTheory SigmaModel.Compact
open scoped ENNReal

namespace SigmaModel.HistEndKernels

/-- Normalizing a nonnegative integrable real density of positive mass. -/
theorem normalize_withDensity_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hi : Integrable f μ) (hn : ∀ x, 0 ≤ f x) (hp : 0 < ∫ x, f x ∂μ) :
    normalize (μ.withDensity fun x => ENNReal.ofReal (f x)) =
      μ.withDensity fun x => ENNReal.ofReal (f x / ∫ y, f y ∂μ) := by
  have hmass : (μ.withDensity fun x => ENNReal.ofReal (f x)) Set.univ =
      ENNReal.ofReal (∫ y, f y ∂μ) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)]
  unfold normalize
  rw [hmass, ← withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hp).ne')]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_div_of_pos hp, ENNReal.div_eq_inv_mul]

theorem compactWeight_nonneg {R n : ℕ} [NeZero R] (t : Tests) (b : ℝ)
    (U : Config (Site R R) n → ℝ) (q : Config (Site R R) n) : 0 ≤ compactWeight t b U q := by
  unfold compactWeight
  split_ifs
  · exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun x _ => (t.cut.bounds _).1)
  · exact le_rfl

/-- A density on the image of a measurable equivalence. -/
theorem withDensity_map_equiv {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (e : α ≃ᵐ γ) (μ : Measure α) (F : γ → ℝ≥0∞) :
    (μ.map e).withDensity F = (μ.withDensity fun x => F (e x)).map e := by
  ext s hs
  rw [withDensity_apply _ hs, e.map_apply, withDensity_apply _ (e.measurable hs),
    e.restrict_map, lintegral_map_equiv]

/-- Binding after a pushforward by a measurable equivalence. -/
theorem bind_map_equiv {α γ δ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    [MeasurableSpace δ] (e : α ≃ᵐ γ) (μ : Measure α) {κ : γ → Measure δ}
    (hκ : Measurable κ) : (μ.map e).bind κ = μ.bind fun x => κ (e x) := by
  have hκe : Measurable (fun x => κ (e x)) := hκ.comp e.measurable
  ext s hs
  rw [Measure.bind_apply hs hκ.aemeasurable, Measure.bind_apply hs hκe.aemeasurable,
    lintegral_map_equiv]

section Weights

variable {r Γ X : Type*} [MeasurableSpace r] [MeasurableSpace Γ] (h : HistoryWeights r Γ X)
  [SFinite h.reference]

/-- The joint reverse law is measurable in the endpoint. -/
theorem measurable_joint (hw : Measurable (Function.uncurry h.weight)) :
    Measurable h.joint := by
  have hZ : Measurable h.Z := hw.stronglyMeasurable.integral_prod_right'.measurable
  have hd : Measurable (fun p : r × Γ => ENNReal.ofReal (h.weight p.1 p.2 / h.Z p.1)) :=
    (hw.div (hZ.comp measurable_fst)).ennreal_ofReal
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  exact measurable_density_map_apply (μ := h.reference) hd (T := fun p => p) measurable_id hs

variable (μ : Measure r) [SFinite μ] {g : r → ℝ≥0∞}

omit [SFinite μ] in
/-- A weighted product density disintegrates into its marginal and the history law. -/
theorem withDensity_prod_eq_bind (hw : Measurable (Function.uncurry h.weight))
    (hg : Measurable g)
    (good : ∀ a, g a ≠ 0 → Integrable (h.weight a) h.reference ∧
      (∀ γ, 0 ≤ h.weight a γ) ∧ 0 < h.Z a) :
    (μ.prod h.reference).withDensity (fun z => g z.1 * ENNReal.ofReal (h.weight z.1 z.2)) =
      (μ.withDensity fun a => g a * ENNReal.ofReal (h.Z a)).bind h.joint := by
  have hZ : Measurable h.Z := hw.stronglyMeasurable.integral_prod_right'.measurable
  have hjoint := measurable_joint h hw
  have hF : Measurable (fun z : r × Γ => g z.1 * ENNReal.ofReal (h.weight z.1 z.2)) :=
    (hg.comp measurable_fst).mul hw.ennreal_ofReal
  ext s hs
  have hcoe : Measurable (fun a => h.joint a s) := (Measure.measurable_coe hs).comp hjoint
  rw [Measure.bind_apply hs hjoint.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (by exact hg.mul hZ.ennreal_ofReal) hcoe,
    withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ (hF.indicator hs).aemeasurable]
  refine lintegral_congr fun a => ?_
  have hmk : Measurable (fun γ : Γ => (a, γ)) := measurable_prodMk_left
  have hpre : MeasurableSet (Prod.mk a ⁻¹' s : Set Γ) := hmk hs
  have hind : (fun γ => s.indicator
        (fun z : r × Γ => g z.1 * ENNReal.ofReal (h.weight z.1 z.2)) (a, γ)) =
      (Prod.mk a ⁻¹' s).indicator fun γ => g a * ENNReal.ofReal (h.weight a γ) := rfl
  have hwa : Measurable (fun γ => ENNReal.ofReal (h.weight a γ)) :=
    (hw.comp hmk).ennreal_ofReal
  rw [hind, lintegral_indicator hpre, lintegral_const_mul _ hwa, Pi.mul_apply]
  by_cases ha : g a = 0
  · simp [ha]
  · obtain ⟨-, -, hpos⟩ := good a ha
    have h0 : ENNReal.ofReal (h.Z a) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
    have hlaw : h.joint a s = (∫⁻ γ in Prod.mk a ⁻¹' s,
        ENNReal.ofReal (h.weight a γ) ∂h.reference) * (ENNReal.ofReal (h.Z a))⁻¹ := by
      rw [HistoryWeights.joint, Measure.map_apply hmk hs, HistoryWeights.law,
        withDensity_apply _ hpre, ← lintegral_mul_const _ hwa]
      exact lintegral_congr fun γ => by
        rw [ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv]
    rw [hlaw, mul_assoc, mul_comm (∫⁻ γ in _, _ ∂_), ← mul_assoc (ENNReal.ofReal (h.Z a)),
      ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top, one_mul]

/-- The first marginal of a weighted product density. -/
theorem map_fst_withDensity_prod (hw : Measurable (Function.uncurry h.weight))
    (hg : Measurable g)
    (good : ∀ a, g a ≠ 0 → Integrable (h.weight a) h.reference ∧
      (∀ γ, 0 ≤ h.weight a γ) ∧ 0 < h.Z a) :
    ((μ.prod h.reference).withDensity
        fun z => g z.1 * ENNReal.ofReal (h.weight z.1 z.2)).map Prod.fst =
      μ.withDensity fun a => g a * ENNReal.ofReal (h.Z a) := by
  have hF : Measurable (fun z : r × Γ => g z.1 * ENNReal.ofReal (h.weight z.1 z.2)) :=
    (hg.comp measurable_fst).mul hw.ennreal_ofReal
  ext s hs
  have hpre : (Prod.fst ⁻¹' s : Set (r × Γ)) = s ×ˢ Set.univ := Set.prod_univ.symm
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs, hpre, ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ hF.aemeasurable]
  refine lintegral_congr fun a => ?_
  have hwa : Measurable (fun γ => ENNReal.ofReal (h.weight a γ)) :=
    (hw.comp measurable_prodMk_left).ennreal_ofReal
  dsimp only
  rw [lintegral_const_mul _ hwa]
  by_cases ha : g a = 0
  · simp [ha]
  · obtain ⟨hi, hn, -⟩ := good a ha
    rw [HistoryWeights.Z,
      ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)]

end Weights

end SigmaModel.HistEndKernels
