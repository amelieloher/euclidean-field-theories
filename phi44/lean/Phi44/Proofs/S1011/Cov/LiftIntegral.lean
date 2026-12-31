module

public import Phi44.Proofs.S1011.Cov.LiftCutoff
public import Phi44.Proofs.S1011.Cov.PositionPeriodicity
import Mathlib.Analysis.Real.Pi.Bounds

/-! Compactly lifting a periodic integral from the Brillouin torus to
real coordinates. The half-open translates are used only for the change
of variables and avoid counting boundary faces twice. -/

namespace Phi44.Proofs

open Filter MeasureTheory Set Finset Complex

private abbrev Angle := Fin 4 → ℝ

private noncomputable def halfZone : Set Angle :=
  Set.pi Set.univ (fun _ => Ico (-Real.pi) Real.pi)

private theorem halfZone_ae : halfZone =ᵐ[(volume : Measure Angle)] brillouinZone := by
  rw [halfZone, brillouinZone]
  exact Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin 4 => (volume : Measure ℝ)) (f := fun _ : Fin 4 => -Real.pi) (g := fun _ => Real.pi)

private theorem halfZone_subset : halfZone ⊆ brillouinZone :=
  fun _ hp => ⟨fun i => (hp i (Set.mem_univ _)).1, fun i => (hp i (Set.mem_univ _)).2.le⟩

private noncomputable def translateVector (k : Fin 4 → Fin 3) : Angle :=
  fun i => covariance_liftStep (k i)

private noncomputable def cell (k : Fin 4 → Fin 3) : Set Angle :=
  (fun p => p - translateVector k) ⁻¹' halfZone

private theorem translateVector_period (k : Fin 4 → Fin 3) :
    translateVector k = covariance_periodShift (fun i => covariance_liftIndex (k i)) := rfl

private theorem cell_mem {p : Angle} {k : Fin 4 → Fin 3} :
    p ∈ cell k ↔ ∀ i, p i - covariance_liftStep (k i) ∈ Ico (-Real.pi) Real.pi := by
  constructor
  · intro h i
    exact h i (Set.mem_univ _)
  · intro h i _
    exact h i

private theorem cell_disjoint : Pairwise (fun i j => Disjoint (cell i) (cell j)) := by
  classical
  intro k j hkj
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ j i := by
    by_contra! h
    exact hkj (funext h)
  rw [Set.disjoint_left]
  intro p hpk hpj
  have hh := cell_mem.mp hpk i
  have hh' := cell_mem.mp hpj i
  have hcase : ∀ a b : Fin 3, a ≠ b → ¬
      (p i - covariance_liftStep a ∈ Ico (-Real.pi) Real.pi ∧
        p i - covariance_liftStep b ∈ Ico (-Real.pi) Real.pi) := by
    intro a b hab hh
    fin_cases a <;> fin_cases b
    all_goals try norm_num at hab
    all_goals norm_num [covariance_liftStep, covariance_liftIndex] at hh
    all_goals linarith only [hh.1.1, hh.1.2, hh.2.1, hh.2.2]
  exact hcase (k i) (j i) hi ⟨hh, hh'⟩

private theorem cube_covered {p : Angle} (hp : ∀ i, |p i| ≤ Real.pi + 1 / 8) :
    p ∈ ⋃ k : Fin 4 → Fin 3, cell k := by
  have he (i : Fin 4) : ∃ u : Fin 3, p i - covariance_liftStep u ∈ Ico (-Real.pi) Real.pi := by
    have hh := abs_le.mp (hp i)
    rcases lt_or_ge (p i) (-Real.pi) with h | h
    · refine ⟨0, ?_⟩
      change -Real.pi ≤ p i - covariance_liftStep 0 ∧ p i - covariance_liftStep 0 < Real.pi
      norm_num [covariance_liftStep, covariance_liftIndex]
      constructor <;> linarith only [hh.1, h, Real.pi_gt_three]
    rcases lt_or_ge (p i) Real.pi with h' | h'
    · refine ⟨1, ?_⟩
      change -Real.pi ≤ p i - covariance_liftStep 1 ∧ p i - covariance_liftStep 1 < Real.pi
      simpa only [show covariance_liftStep 1 = 0 by norm_num [covariance_liftStep, covariance_liftIndex],
        sub_zero] using ⟨h, h'⟩
    · refine ⟨2, ?_⟩
      change -Real.pi ≤ p i - covariance_liftStep 2 ∧ p i - covariance_liftStep 2 < Real.pi
      norm_num [covariance_liftStep, covariance_liftIndex]
      constructor <;> linarith only [hh.2, h', Real.pi_gt_three]
  choose k hk using he
  exact mem_iUnion.mpr ⟨k, cell_mem.mpr hk⟩

/-- Multiplication by the compact lifting cutoff preserves the integral of a
periodic function. Integrability is passed through each of the finitely many
translations from the original Brillouin zone. -/
public theorem covariance_lift_integral
    {χ : (Fin 4 → ℝ) → ℝ} (hχ : Continuous χ) (hχI : ∀ p, χ p ∈ Icc (0 : ℝ) 1)
    (hχz : ∀ p, (∃ i, Real.pi + 1 / 8 ≤ |p i|) → χ p = 0)
    (hχper : ∀ p ∈ brillouinZone, ∑ k : Fin 4 → Fin 3, χ (fun i => p i + covariance_liftStep (k i)) = 1)
    {F : (Fin 4 → ℝ) → ℂ} (hF : IntegrableOn F brillouinZone)
    (hper : ∀ k : Site, Function.Periodic F (covariance_periodShift k)) :
    Integrable (fun p => (χ p : ℂ) * F p) ∧
      (∫ p, (χ p : ℂ) * F p) = ∫ p in brillouinZone, F p := by
  let G (p : Angle) := (χ p : ℂ) * F p
  let U := ⋃ k : Fin 4 → Fin 3, cell k
  have hhM : MeasurableSet halfZone := MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico
  have hcellM (k : Fin 4 → Fin 3) : MeasurableSet (cell k) := hhM.preimage (measurable_id.sub measurable_const)
  have hUM : MeasurableSet U := MeasurableSet.iUnion hcellM
  have hout (p : Angle) (hp : p ∉ U) : G p = 0 := by
    have hc : χ p = 0 := hχz p (by
      by_contra! h
      exact hp (cube_covered fun i => (h i).le))
    simp only [G, hc, ofReal_zero, zero_mul]
  have hFi : IntegrableOn F halfZone := hF.mono_set halfZone_subset
  have hproc (k : Fin 4 → Fin 3) :
      IntegrableOn G (cell k) ∧
      (∫ p in cell k, G p) = ∫ p in halfZone, (χ (p + translateVector k) : ℂ) * F p := by
    let e : Angle ≃ᵐ Angle := MeasurableEquiv.addRight (translateVector k)
    have hpres : MeasurePreserving e volume volume := measurePreserving_add_right volume _
    have hpre : e ⁻¹' cell k = halfZone := by
      ext p
      change p + translateVector k - translateVector k ∈ halfZone ↔ p ∈ halfZone
      rw [add_sub_cancel_right]
    have hGshift : G ∘ e = fun p => (χ (p + translateVector k) : ℂ) * F p := by
      funext p
      change (χ (p + translateVector k) : ℂ) * F (p + translateVector k) = _
      rw [translateVector_period, hper]
    have hin : IntegrableOn (fun p => (χ (p + translateVector k) : ℂ) * F p) halfZone := by
      have hc : Continuous (fun p => (χ (p + translateVector k) : ℂ)) :=
        continuous_ofReal.comp (hχ.comp (continuous_id'.add continuous_const))
      refine hFi.bdd_mul (c := 1) hc.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (hχI _).1]
      exact (hχI _).2
    have he := hpres.integrableOn_comp_preimage e.measurableEmbedding (f := G) (s := cell k)
    rw [hpre, hGshift] at he
    refine ⟨he.mp hin, ?_⟩
    have h := hpres.setIntegral_preimage_emb e.measurableEmbedding G (cell k)
    rw [hpre, show (fun p => G (e p)) = G ∘ e from rfl, hGshift] at h
    exact h.symm
  have hInt : Integrable G := by
    have h := (integrable_indicator_iff hUM).mpr
      (integrableOn_finite_iUnion.mpr fun k => (hproc k).1)
    have he : U.indicator G = G := by
      funext p
      by_cases hp : p ∈ U
      · exact indicator_of_mem hp _
      · rw [indicator_of_notMem hp, hout p hp]
    exact he ▸ h
  refine ⟨hInt, ?_⟩
  change (∫ p, G p) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout,
    integral_iUnion_fintype hcellM cell_disjoint (fun k => (hproc k).1)]
  simp_rw [fun k => (hproc k).2]
  rw [← integral_finsetSum]
  · have hh : (∫ p in halfZone, ∑ k : Fin 4 → Fin 3, (χ (p + translateVector k) : ℂ) * F p) =
        ∫ p in halfZone, F p := by
      apply setIntegral_congr_fun hhM
      intro p hp
      change (∑ k : Fin 4 → Fin 3, (χ (p + translateVector k) : ℂ) * F p) = F p
      rw [← sum_mul, ← ofReal_sum]
      have h := hχper p (halfZone_subset hp)
      change (∑ k : Fin 4 → Fin 3, χ (p + translateVector k)) = 1 at h
      rw [h, ofReal_one, one_mul]
    rw [hh, setIntegral_congr_set halfZone_ae]
  · intro k _
    have he : IntegrableOn G (cell k) := (hproc k).1
    let e : Angle ≃ᵐ Angle := MeasurableEquiv.addRight (translateVector k)
    have hpres : MeasurePreserving e volume volume := measurePreserving_add_right volume _
    have hh := (hpres.integrableOn_comp_preimage e.measurableEmbedding).mpr he
    have hpre : e ⁻¹' cell k = halfZone := by
      ext p
      change p + translateVector k - translateVector k ∈ halfZone ↔ p ∈ halfZone
      rw [add_sub_cancel_right]
    rw [hpre] at hh
    have heq : G ∘ e = fun p => (χ (p + translateVector k) : ℂ) * F p := by
      funext p
      change (χ (p + translateVector k) : ℂ) * F (p + translateVector k) = _
      rw [translateVector_period, hper]
    rwa [heq] at hh

end Phi44.Proofs
