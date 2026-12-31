module

public import Phi44.Defs.S9.FiniteVolume
public import Mathlib.Probability.Moments.Variance

/-!
# Mixing for weighted averages of local functions

The variance estimate in the bracket concentration argument (paper line 4987)
uses only mixing, a bound on the total weight, and the vanishing maximal weight.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Phi44.Proofs

private theorem ou_weighted_covariance_sum {ι : Type*} {l : Filter ι}
    (F : ι → Finset Site) (a : ι → Site → ℝ) (c : Site → ℝ)
    (hc : Tendsto c cofinite (𝓝 0)) {A : ℝ} (hA : 0 < A)
    (ha : ∀ᶠ i in l, (∀ x ∈ F i, 0 ≤ a i x) ∧ ∑ x ∈ F i, a i x ≤ A)
    (hmax : ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ x ∈ F i, a i x ≤ ε) :
    Tendsto (fun i => ∑ x ∈ F i, ∑ y ∈ F i, a i x * a i y * c (y - x)) l (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (3 * A ^ 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hexc : {z : Site | ¬dist (c z) 0 < δ}.Finite :=
    eventually_cofinite.mp (Metric.tendsto_nhds.mp hc δ hδ)
  let K := hexc.toFinset
  let B := ∑ z ∈ K, |c z|
  have hB : 0 ≤ B := Finset.sum_nonneg fun z _ => abs_nonneg (c z)
  let b := ε / (3 * A * (1 + B))
  have hb : 0 < b := by dsimp [b]; positivity
  filter_upwards [ha, hmax b hb] with i hi hiMax
  have hrow (x : Site) : (∑ y ∈ F i, a i y * |c (y - x)|) ≤ δ * A + b * B := by
    let N := (F i).filter (fun y => y - x ∈ K)
    have hN : N ⊆ F i := Finset.filter_subset _ _
    have hsum : ∑ y ∈ N, |c (y - x)| ≤ B := by
      have hinj : Set.InjOn (fun y : Site => y - x) ↑N := fun _ _ _ _ h => sub_left_inj.mp h
      rw [← Finset.sum_image (f := fun z => |c z|) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (by
          intro z hz
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
          exact (Finset.mem_filter.mp hy).2)
        (fun z _ _ => abs_nonneg (c z))
    rw [← Finset.sum_sdiff hN]
    have hfar : ∑ y ∈ F i \ N, a i y * |c (y - x)| ≤ δ * A := by
      calc
        _ ≤ ∑ y ∈ F i \ N, δ * a i y := by
          refine Finset.sum_le_sum fun y hy => ?_
          obtain ⟨hyF, hyN⟩ := Finset.mem_sdiff.mp hy
          have hsmall : |c (y - x)| < δ := by
            by_contra! h
            apply hyN
            exact Finset.mem_filter.mpr ⟨hyF, hexc.mem_toFinset.mpr (by simpa only [
              Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] using h)⟩
          rw [mul_comm δ]
          exact mul_le_mul_of_nonneg_left hsmall.le (hi.1 y hyF)
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ hδ.le
          exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            (fun y hy _ => hi.1 y hy)).trans hi.2
    have hnear : ∑ y ∈ N, a i y * |c (y - x)| ≤ b * B := by
      calc
        _ ≤ ∑ y ∈ N, b * |c (y - x)| :=
          Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_right (hiMax y (hN hy)) (abs_nonneg _)
        _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum hb.le
    exact add_le_add hfar hnear
  have hδA : δ * A * A = ε / 3 := by
    dsimp [δ]
    field_simp
  have hbAB : b * B * A ≤ ε / 3 := by
    calc
      _ ≤ b * (1 + B) * A := by gcongr; exact le_add_of_nonneg_left zero_le_one
      _ = ε / 3 := by
        dsimp [b]
        field_simp [show 1 + B ≠ 0 by positivity]
  rw [Real.dist_eq, sub_zero]
  calc
    _ ≤ ∑ x ∈ F i, ∑ y ∈ F i, a i x * a i y * |c (y - x)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (hi.1 x hx), abs_of_nonneg (hi.1 y hy)]
    _ ≤ (δ * A + b * B) * A := by
      calc
        _ ≤ ∑ x ∈ F i, (δ * A + b * B) * a i x := by
          refine Finset.sum_le_sum fun x hx => ?_
          simp_rw [mul_assoc, ← Finset.mul_sum, mul_comm (δ * A + b * B)]
          exact mul_le_mul_of_nonneg_left (hrow x) (hi.1 x hx)
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hi.2 (by positivity)
    _ < ε := by rw [add_mul, hδA]; linarith only [hε, hbAB]

/-- A weighted average of translates of a bounded local observable has vanishing
variance under a translation-invariant mixing law, provided its weights have
bounded sum and vanishing maximum. -/
public theorem ou_local_weighted_variance {μ : Measure Field} [IsProbabilityMeasure μ]
    (hShift : IsTranslationInvariant μ) (hMix : IsMixing μ)
    (s : Finset Site) (f : (s → ℝ) → ℝ) (hf : Measurable f) {B : ℝ}
    (hB : ∀ z, |f z| ≤ B)
    {ι : Type*} {l : Filter ι} (F : ι → Finset Site) (a : ι → Site → ℝ)
    {A : ℝ} (hA : 0 < A) (ha : ∀ᶠ i in l, (∀ x ∈ F i, 0 ≤ a i x) ∧ ∑ x ∈ F i, a i x ≤ A)
    (hmax : ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ x ∈ F i, a i x ≤ ε) :
    Tendsto (fun i => Var[fun φ => ∑ x ∈ F i, a i x * f (restrictTo s (shiftField x φ)); μ])
      l (𝓝 0) := by
  let Y := fun x φ => f (restrictTo s (shiftField x φ))
  have hYm (x : Site) : Measurable (Y x) :=
    hf.comp (Measurable.of_eval fun k => measurable_pi_apply (k.1 + x))
  have hY (x : Site) : MemLp (Y x) 2 μ :=
    memLp_of_bounded (Eventually.of_forall fun φ => abs_le.mp (hB (restrictTo s (shiftField x φ))))
      (hYm x).aestronglyMeasurable 2
  have hYzero : Y 0 = (fun φ => f (restrictTo s φ)) := by
    funext φ
    have hs : shiftField 0 φ = φ := by
      funext k
      change φ (k + 0) = φ k
      rw [add_zero]
    change f (restrictTo s (shiftField 0 φ)) = _
    rw [hs]
  let c := fun x => cov[Y 0, Y x; μ]
  have hc : Tendsto c cofinite (𝓝 0) := by
    have hm := hMix s s f f hf hf (hYzero ▸ hY 0) (hYzero ▸ hY 0)
    apply hm.congr'
    exact Eventually.of_forall fun x => by
      change _ = cov[Y 0, Y x; μ]
      rw [covariance_eq_sub (hY 0) (hY x), hYzero]
      rfl
  have hcov (x y : Site) : cov[Y x, Y y; μ] = c (y - x) := by
    have hm : Measurable (shiftField x) := measurable_pi_iff.mpr fun k => measurable_pi_apply (k + x)
    have h := covariance_map_fun
      (μ := μ) (X := Y 0) (Y := Y (y - x))
      (hYm 0).aestronglyMeasurable (hYm (y - x)).aestronglyMeasurable hm.aemeasurable
    rw [hShift x] at h
    have hx : (fun φ => Y 0 (shiftField x φ)) = Y x := by rw [hYzero]
    have hy : (fun φ => Y (y - x) (shiftField x φ)) = Y y := by
      funext φ
      have hs : shiftField (y - x) (shiftField x φ) = shiftField y φ := by
        funext k
        change φ ((k + (y - x)) + x) = φ (k + y)
        rw [add_assoc, sub_add_cancel]
      change f (restrictTo s (shiftField (y - x) (shiftField x φ))) =
        f (restrictTo s (shiftField y φ))
      rw [hs]
    rw [hx, hy] at h
    exact h.symm
  have he (i : ι) :
      Var[fun φ => ∑ x ∈ F i, a i x * Y x φ; μ] =
        ∑ x ∈ F i, ∑ y ∈ F i, a i x * a i y * c (y - x) := by
    rw [variance_fun_sum' (fun x _ => (hY x).const_mul (a i x))]
    simp only [covariance_const_mul_left, covariance_const_mul_right, hcov, mul_left_comm, mul_assoc]
  simpa only [← he] using ou_weighted_covariance_sum F a c hc hA ha hmax

private theorem ou_integral_abs_centered_le {μ : Measure Field} [IsProbabilityMeasure μ]
    {X : Field → ℝ} (hX : MemLp X 2 μ) :
    (∫ φ, |X φ - ∫ ψ, X ψ ∂μ| ∂μ) ≤ Real.sqrt (variance X μ) := by
  let Z := fun φ => X φ - ∫ ψ, X ψ ∂μ
  have hZ : MemLp Z 2 μ := hX.sub (memLp_const _)
  have hc := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (f := Z) (g := fun _ => (1 : ℝ)) (by simpa using hZ) (memLp_const _)
  rw [variance_eq_integral hX.aemeasurable]
  simpa only [Z, Real.norm_eq_abs, norm_one, mul_one, Real.rpow_two, sq_abs,
    one_pow, integral_const, probReal_univ, smul_eq_mul, Real.sqrt_eq_rpow, Real.one_rpow] using hc

/-- The weighted local averages concentrate in (L^1) around their means. -/
public theorem ou_local_weighted_centered_L1 {μ : Measure Field} [IsProbabilityMeasure μ]
    (hShift : IsTranslationInvariant μ) (hMix : IsMixing μ)
    (s : Finset Site) (f : (s → ℝ) → ℝ) (hf : Measurable f) {B : ℝ}
    (hB : ∀ z, |f z| ≤ B)
    {ι : Type*} {l : Filter ι} (F : ι → Finset Site) (a : ι → Site → ℝ)
    {A : ℝ} (hA : 0 < A) (ha : ∀ᶠ i in l, (∀ x ∈ F i, 0 ≤ a i x) ∧ ∑ x ∈ F i, a i x ≤ A)
    (hmax : ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ x ∈ F i, a i x ≤ ε) :
    let Θ := fun i φ => ∑ x ∈ F i, a i x * f (restrictTo s (shiftField x φ))
    Tendsto (fun i => ∫ φ, |Θ i φ - ∫ ψ, Θ i ψ ∂μ| ∂μ) l (𝓝 0) := by
  dsimp only
  let Y := fun x φ => f (restrictTo s (shiftField x φ))
  let Θ := fun i φ => ∑ x ∈ F i, a i x * Y x φ
  have hY (x : Site) : MemLp (Y x) 2 μ := by
    have hm : Measurable (Y x) :=
      hf.comp (Measurable.of_eval fun k => measurable_pi_apply (k.1 + x))
    exact memLp_of_bounded
      (Eventually.of_forall fun φ => abs_le.mp (hB (restrictTo s (shiftField x φ))))
      hm.aestronglyMeasurable 2
  have hΘ (i : ι) : MemLp (Θ i) 2 μ :=
    memLp_finsetSum _ fun x _ => (hY x).const_mul _
  have hv := ou_local_weighted_variance hShift hMix s f hf hB F a hA ha hmax
  have hs : Tendsto (fun i => Real.sqrt (variance (Θ i) μ)) l (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def, Θ, Y] using
      (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hv
  exact squeeze_zero (fun i => integral_nonneg fun _ => abs_nonneg _)
    (fun i => ou_integral_abs_centered_le (hΘ i)) hs

end Phi44.Proofs
