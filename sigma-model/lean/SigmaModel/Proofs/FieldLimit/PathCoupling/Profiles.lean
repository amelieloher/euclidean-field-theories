module

public import SigmaModel.Statements.FieldLimit.PathRates
public import SigmaModel.Proofs.Bg.Lattice.Cell.SmoothTranslationVariation
public import Mathlib.MeasureTheory.Function.Floor

/-! Profile size and anchor cancellation for FieldProfilePathCoupling, L8266–L8277.
The spin integrability argument adapts this repository's
`SigmaModel/Proofs/Field/Laws/SpinPaths.lean`. -/

public section

open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace SigmaModel.FieldPathCoupling

private theorem radius_bound {x : E2} {A : ℝ} (hA : 0 < A)
    (h : ∀ i, |x i| ≤ A) : ‖x‖ ≤ 2 * A := by
  have hsq (i : Fin 2) : x i ^ 2 ≤ A ^ 2 := by
    calc
      x i ^ 2 = |x i| ^ 2 := (sq_abs _).symm
      _ ≤ A ^ 2 := by gcongr; exact h i
  have hn := EuclideanSpace.norm_sq_eq x
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hn
  exact (sq_le_sq₀ (norm_nonneg x) (by positivity)).1 (by
    nlinarith [hsq 0, hsq 1, sq_nonneg A])

private theorem supported_norm {H : Type*} [NormedAddCommGroup H]
    {ρ K : ℝ} (hK : 0 ≤ K) (g : E2 → H) (hg : AEStronglyMeasurable g volume)
    (hb : ∀ x, ‖g x‖ ≤ K) (hs : ∀ x, ρ < ‖x‖ → g x = 0) :
    ∀ p : ℝ≥0∞, p ≠ 0 → p ≠ ∞ →
      eLpNorm g p volume ≤ ENNReal.ofReal K *
        (volume (closedBall (0 : E2) ρ)) ^ (1 / p.toReal) := by
  intro p hp hp'
  calc
    _ ≤ eLpNorm ((closedBall (0 : E2) ρ).indicator (fun _ => K)) p volume := by
      refine eLpNorm_mono hg fun x => ?_
      by_cases hx : ‖x‖ ≤ ρ
      · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hx), Real.norm_of_nonneg hK]
        exact hb x
      · rw [hs x (lt_of_not_ge hx), indicator_of_notMem (fun hx' =>
          hx (mem_closedBall_zero_iff.mp hx')), norm_zero]
        exact norm_nonneg _
    _ = _ := by
      rw [eLpNorm_indicator_const isClosed_closedBall.measurableSet.nullMeasurableSet
        hp hp', ← ofReal_norm, Real.norm_of_nonneg hK]

theorem profiles_bv (A : ℝ) (hA : 0 < A) :
    ∃ D : ℝ, 0 < D ∧ ∀ {k : ℕ} {K : ℝ} {f : Fin k → E2 → ℝ},
      IsFieldProfiles A K f → ∀ i, ∃ V, IsFieldBV (f i) (2 * A) V ∧
        fieldBVSize (f i) V ≤ ENNReal.ofReal (D * K) := by
  let U := closedBall (0 : E2) (2 * A)
  let v := (volume U).toReal
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have hvE : ENNReal.ofReal v = volume U := ENNReal.ofReal_toReal measure_closedBall_lt_top.ne
  refine ⟨2 * v + Real.sqrt v + 1, by positivity, ?_⟩
  intro k K f hf i
  have hK : 0 ≤ K := by linarith [hf.2.1]
  have hs x (hx : 2 * A < ‖x‖) : f i x = 0 := by
    by_contra hn
    exact (not_lt_of_ge (radius_bound hA (hf.2.2.2.1 i x hn))) hx
  have hc : tsupport (f i) ⊆ U := closure_minimal
    (fun x hx => mem_closedBall_zero_iff.mpr (radius_bound hA (hf.2.2.2.1 i x hx)))
    isClosed_closedBall
  have hcomp : HasCompactSupport (f i) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      (subset_trans subset_closure hc)
  have hsm := hf.2.2.1 i
  have hsm1 : ContDiff ℝ 1 (f i) := hsm.of_le (by simp)
  have hd := hsm1.continuous_fderiv (by norm_num)
  have hbd x : ‖f i x‖ ≤ K := by simpa using hf.2.2.2.2 i 0 (by omega) x
  have hdb x : ‖fderiv ℝ (f i) x‖ ≤ K := by
    simpa [norm_iteratedFDeriv_one] using hf.2.2.2.2 i 1 (by omega) x
  have hds x (hx : 2 * A < ‖x‖) : fderiv ℝ (f i) x = 0 :=
    fderiv_of_notMem_tsupport ℝ (fun h => (not_le_of_gt hx) (mem_closedBall_zero_iff.mp (hc h)))
  have hdi : Integrable (fderiv ℝ (f i)) volume :=
    hd.integrable_of_hasCompactSupport (hcomp.fderiv (𝕜 := ℝ))
  let V := ∫ x, ‖fderiv ℝ (f i) x‖
  have hV : 0 ≤ V := integral_nonneg fun _ => norm_nonneg _
  have hVle : V ≤ K * v := by
    have h := supported_norm hK _ hd.aestronglyMeasurable hdb hds 1 (by norm_num) (by norm_num)
    rw [ENNReal.toReal_one, div_one, ENNReal.rpow_one, ← hvE, ← ENNReal.ofReal_mul hK] at h
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hv)]
    dsimp [V]
    rw [integral_norm_eq_lintegral_enorm hd.aestronglyMeasurable, ENNReal.ofReal_toReal]
    · rwa [← eLpNorm_one_eq_lintegral_enorm hd.aestronglyMeasurable]
    · rw [← eLpNorm_one_eq_lintegral_enorm hd.aestronglyMeasurable]
      exact (memLp_one_iff_integrable.mpr hdi).eLpNorm_ne_top
  refine ⟨V, ⟨hsm.continuous.measurable, hsm.continuous.integrable_of_hasCompactSupport hcomp,
    hsm.continuous.memLp_of_hasCompactSupport hcomp, hV, hs, ⟨K, hbd⟩,
    (Bg.SmoothTranslationVariation.proof (f i) hsm1).1 hdi⟩, ?_⟩
  have h1 := supported_norm hK _ hsm.continuous.aestronglyMeasurable hbd hs 1
    (by norm_num) (by norm_num)
  have h2 := supported_norm hK _ hsm.continuous.aestronglyMeasurable hbd hs 2
    (by norm_num) (by norm_num)
  rw [ENNReal.toReal_one, div_one, ENNReal.rpow_one, ← hvE, ← ENNReal.ofReal_mul hK] at h1
  rw [ENNReal.toReal_ofNat, ← hvE, ENNReal.ofReal_rpow_of_nonneg hv (by norm_num),
    ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul hK] at h2
  unfold fieldBVSize
  calc
    _ ≤ ENNReal.ofReal (K * v) + ENNReal.ofReal (K * √v) +
        ENNReal.ofReal (K * v) := add_le_add (add_le_add h1 h2) (ENNReal.ofReal_le_ofReal hVle)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith

private theorem integrable_spin {n R : ℕ} [NeZero R] (r c : ℝ) {g : E2 → ℝ}
    (hg : Integrable g) (x : Config (Site R R) n) :
    Integrable fun y => g y • (c • (x (rescaledSite R r y) : Amb n)) := by
  have hf : ∀ i : Fin 2, Measurable fun y : E2 => ((⌊r * y i⌋ : ℤ) : ZMod R) :=
    fun i => (measurable_of_countable fun k : ℤ => (k : ZMod R)).comp
      (Int.measurable_floor.comp (by fun_prop))
  have hs : Measurable (rescaledSite R r) := (hf 0).prodMk (hf 1)
  have hm : Measurable fun y : E2 => (x (rescaledSite R r y) : Amb n) :=
    measurable_subtype_coe.comp ((measurable_of_countable x).comp hs)
  refine (hg.abs.mul_const |c|).mono
    (hg.1.smul (hm.const_smul c).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  simp [norm_smul]

theorem anchored_sub {n R : ℕ} [NeZero R] {β r B : ℝ} {h f : E2 → ℝ}
    (hf : Integrable f) (q : ℝ≥0 → Config (Site R R) n) (s t : ℝ) :
    fieldAnchoredValue β r B h f q t - fieldAnchoredValue β r B h f q s =
      fieldSpinValue β r B f (q (t * pointTime β r).toNNReal) -
      fieldSpinValue β r B f (q (s * pointTime β r).toNNReal) := by
  have ht (u : ℝ) : Integrable fun y => f y • rescaledField β r B q u y :=
    integrable_spin r _ hf _
  have ha : Integrable fun y => f y • anchor β r B h q := hf.smul_const _
  have he (u : ℝ) : fieldAnchoredValue β r B h f q u =
      fieldSpinValue β r B f (q (u * pointTime β r).toNNReal) -
      ∫ y, f y • anchor β r B h q := by
    unfold fieldAnchoredValue anchoredField fieldSpinValue
    simp_rw [smul_sub]
    rw [integral_sub (ht u) ha]
    congr 1
    simp only [rescaledField, pointTime, mul_div_assoc]
  rw [he t, he s]
  abel

end SigmaModel.FieldPathCoupling
