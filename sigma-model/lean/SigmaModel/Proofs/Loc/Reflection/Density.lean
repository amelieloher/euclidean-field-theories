module

public import SigmaModel.Proofs.Loc.History.Density
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Integration against the observed marginal in `LocObservationReflection` (L2721, L2799). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LocReflectionProof

open LocHistoryProof

theorem map_density {U : Type*} [MeasurableSpace U] {ρ : Measure U} {r : U → U}
    (hr : MeasurePreserving r ρ ρ) {D : U → ℝ≥0∞} (hD : Measurable D)
    (hDr : ∀ q, D (r q) = D q) :
    (ρ.withDensity D).map r = ρ.withDensity D := by
  ext s hs
  rw [Measure.map_apply hr.measurable hs, withDensity_apply _ (hr.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (hr.measurable hs), ← lintegral_indicator hs,
    ← hr.lintegral_comp (hD.indicator hs)]
  exact lintegral_congr fun q => by by_cases h : r q ∈ s <;> simp [Set.indicator, h, hDr]

private theorem integral_density {U : Type*} [MeasurableSpace U] (ρ : Measure U)
    {D : U → ℝ} (hD : Measurable D) (hp : ∀ q, 0 ≤ D q) (f : U → ℝ) :
    (∫ q, f q ∂ρ.withDensity (fun q => ENNReal.ofReal (D q))) =
      ∫ q, D q * f q ∂ρ := by
  rw [integral_withDensity_eq_integral_toReal_smul hD.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
  simp only [ENNReal.toReal_ofReal, hp, smul_eq_mul]

private theorem integrate_update {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [MeasurableSpace U] [MeasurableSpace V] [BorelSpace U] [BorelSpace V]
    [SecondCountableTopology U] [SecondCountableTopology V] [CompactSpace U] [CompactSpace V]
    (ρ : Measure U) (σ : Measure V) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    {D : U → ℝ} {D' : V → ℝ} {T : U → V → ℝ}
    (hc : Continuous D) (hp : ∀ q, 0 ≤ D q) (hc' : Measurable D') (hp' : ∀ q, 0 ≤ D' q)
    (ht : Continuous (Function.uncurry T)) (hD' : ∀ v, D' v = ∫ q, D q * T q v ∂ρ)
    {f : V → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ v, |f v| ≤ C) :
    (∫ v, f v ∂σ.withDensity (fun v => ENNReal.ofReal (D' v))) =
      ∫ q, (∫ v, f v * T q v ∂σ) ∂ρ.withDensity (fun q => ENNReal.ofReal (D q)) := by
  let W (p : V × U) := D p.2 * T p.2 p.1
  have hW : Continuous W := (hc.comp continuous_snd).mul (ht.comp continuous_swap)
  have him : Integrable (fun p : V × U => f p.1 * W p) (σ.prod ρ) := by
    have hi : Integrable (fun p => C * ‖W p‖) (σ.prod ρ) :=
      (hW.norm.const_mul C).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine hi.mono' ((hf.comp measurable_fst).mul hW.measurable).aestronglyMeasurable ?_
    exact ae_of_all _ fun p => by
      change ‖f p.1 * W p‖ ≤ C * ‖W p‖
      rw [norm_mul, Real.norm_eq_abs (f p.1)]
      exact mul_le_mul_of_nonneg_right (hC p.1) (norm_nonneg _)
  rw [integral_density σ hc' hp', integral_density ρ hc.measurable hp]
  calc
    _ = ∫ v, ∫ q, f v * W (v, q) ∂ρ ∂σ := by
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      change D' v * f v = ∫ q, f v * W (v, q) ∂ρ
      rw [integral_const_mul, hD' v, mul_comm]
    _ = ∫ q, ∫ v, f v * W (v, q) ∂σ ∂ρ := integral_integral_swap him
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      change (∫ v, f v * W (v, q) ∂σ) = D q * ∫ v, f v * T q v ∂σ
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun v => by dsimp only [W]; ring)

theorem integral_marginal_succ {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (β : ℝ) (hBlock : BlockKernel.Stmt) (A : ℕ → ℝ) (hn : 2 ≤ n) {i : ℕ}
    (hr : ∀ j < i + 1, (g j).IsRegular A ∧ 0 < b j)
    {f : Config (X.Grp (i + 1)) n → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ V, |f V| ≤ C) :
    (∫ V, f V ∂X.locMarginal g b β (i + 1)) =
      ∫ q, (∫ V, f V * X.locTransition g b i q V ∂productUnif (X.Grp (i + 1)) n)
        ∂X.locMarginal g b β i := by
  let _ := isProbabilityMeasure_sphUnif (n := n) (by omega)
  let : ∀ k, IsProbabilityMeasure (productUnif (X.Grp k) n) := fun _ => by
    unfold productUnif
    infer_instance
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨hc, hp⟩ := density_regularity (n := n) X g b β hBlock A hn hr i (by omega)
  obtain ⟨hc', hp'⟩ := density_regularity (n := n) X g b β hBlock A hn hr (i + 1) le_rfl
  obtain ⟨hg, hb⟩ := hr i (Nat.lt_succ_self i)
  have ht := transition_continuous (n := n) X g b hBlock A hn i hg hb
  exact integrate_update (T := X.locTransition g b i)
    (productUnif (X.Grp i) n) (productUnif (X.Grp (i + 1)) n)
    hc (fun q => (hp q).le) hc'.measurable (fun v => (hp' v).le) ht
    (density_succ X g b β i) hf hC

theorem rectangular_marginal_zero {n : ℕ} (t w : ℕ → ℕ) [∀ k, NeZero (t k)]
    [∀ k, NeZero (w k)] (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (hn : 0 < n) :
    (rectChain t w).locMarginal g b β 0 = torusLaw β (t 0) (w 0) n := by
  let _ := isProbabilityMeasure_sphUnif hn
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let ρ := productUnif (Site (t 0) (w 0)) n
  let : IsProbabilityMeasure ρ := by unfold ρ productUnif; infer_instance
  let W (q : Config (Site (t 0) (w 0)) n) := Real.exp (-torusEnergy β q)
  have hW : Continuous W := by unfold W torusEnergy energyOn bondEnergy; fun_prop
  have hZ : ENNReal.ofReal (∫ q, W q ∂ρ) = ∫⁻ q, ENNReal.ofReal (W q) ∂ρ :=
    ofReal_integral_eq_lintegral_ofReal
      (hW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ae_of_all _ fun q => (Real.exp_pos _).le)
  change ρ.withDensity (fun q => ENNReal.ofReal
    (Real.exp (-periodEnergy (Periods.square (t 0) (w 0)).proj β q) /
      periodPartition (Periods.square (t 0) (w 0)).proj n β)) = _
  change ρ.withDensity (fun q => ENNReal.ofReal
    (Real.exp (-periodEnergy (Bg.reduceSite (t 0) (w 0)) β q) /
      periodPartition (Bg.reduceSite (t 0) (w 0)) n β)) = _
  simp only [periodEnergy_reduceSite, periodPartition_reduceSite]
  change ρ.withDensity (fun q => ENNReal.ofReal (W q / (∫ q, W q ∂ρ))) = _
  have hZ0 : 0 < ∫ q, W q ∂ρ := by
    rw [integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le)
      (hW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hS : Function.support W = Set.univ := Set.eq_univ_of_forall fun q => (Real.exp_pos _).ne'
    change 0 < ρ (Function.support W)
    rw [hS, measure_univ]
    exact zero_lt_one
  simp only [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hZ0.le),
    ENNReal.ofReal_inv_of_pos hZ0]
  rw [hZ]
  change ρ.withDensity ((∫⁻ q, ENNReal.ofReal (W q) ∂ρ)⁻¹ •
    (fun q => ENNReal.ofReal (W q))) = _
  rw [withDensity_smul _ hW.measurable.ennreal_ofReal]
  simp [torusLaw, normalize, withDensity_apply _ MeasurableSet.univ, W, ρ]

end SigmaModel.LocReflectionProof
