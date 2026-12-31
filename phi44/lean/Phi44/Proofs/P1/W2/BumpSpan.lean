module

public import Phi44.Defs.P1.Continuum
public import Phi44.Proofs.P1.W2.FourierTrace
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Fourier.LpSpace

/-! The disjoint-support Sobolev estimate for the lower bound,
paper lines 3407–3409. -/

public noncomputable section

open MeasureTheory FourierTransform WithLp
open scoped ENNReal SchwartzMap Laplacian LineDeriv RealInnerProductSpace

namespace Phi44.Proofs.W2

local notation "E" => EuclideanSpace ℝ (Fin 4)

private def h2Schwartz (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) := f - Δ f

private theorem fourier_h2Schwartz (f : 𝓢(E, ℂ)) (ξ : E) :
    (𝓕 (h2Schwartz f)) ξ = ((1 + ‖(2 * Real.pi) • ξ‖ ^ 2 : ℝ) : ℂ) * (𝓕 f) ξ := by
  unfold h2Schwartz
  change (fourierCLM ℂ 𝓢(E, ℂ) (f - Δ f)) ξ = _
  rw [map_sub, sub_apply, SchwartzMap.laplacian_eq_fourierMultiplierCLM,
    ContinuousLinearMap.map_smul_of_tower, smul_apply, SchwartzMap.fourierMultiplierCLM_apply,
    ]
  change _ - _ • ((𝓕 (𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (fun x : E => ‖x‖ ^ 2) (𝓕 f)))) ξ) = _
  rw [FourierTransform.fourier_fourierInv_eq, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  simp only [Complex.real_smul, FourierTransform.fourierCLM_apply]
  push_cast
  ring

private theorem h2Schwartz_support (f : 𝓢(E, ℂ)) (x : E) (hx : x ∉ tsupport f) :
    h2Schwartz f x = 0 := by
  have hf := image_eq_zero_of_notMem_tsupport hx
  have hΔ : Δ f x = 0 := by
    let b := stdOrthonormalBasis ℝ E
    rw [SchwartzMap.laplacian_eq_sum b, sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    exact image_eq_zero_of_notMem_tsupport fun h =>
      hx (SchwartzMap.tsupport_lineDerivOp_subset _ _
        (SchwartzMap.tsupport_lineDerivOp_subset _ _ h))
  rw [h2Schwartz, sub_apply, hf, hΔ, sub_zero]

private def h2Coordinate {Q : Set (Fin 4 → ℝ)} (u : TestFn Q) : Lp ℂ 2 (volume : Measure E) :=
  (h2Schwartz (traceTestSchwartz u)).toLp 2 volume

private theorem h2Coordinate_norm {Q : Set (Fin 4 → ℝ)} (u : TestFn Q) :
    ‖h2Coordinate u‖ₑ ^ 2 = sobolevNorm 2 u ^ 2 := by
  have hLp := SchwartzMap.toLp_fourier_eq (h2Schwartz (traceTestSchwartz u))
  have he : ‖h2Coordinate u‖ₑ = ‖(𝓕 (h2Schwartz (traceTestSchwartz u))).toLp 2 volume‖ₑ := by
    rw [← hLp, h2Coordinate, ← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]
  rw [he, ← angular_testNorm, Lp.enorm_def]
  let f : 𝓢(E, ℂ) := 𝓕 (h2Schwartz (traceTestSchwartz u))
  have hh := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure E)) (p := 2) (by norm_num)
    f.continuous.aestronglyMeasurable
  norm_num only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at hh
  change _ ^ ((2 : ℕ) : ℝ) = ∫⁻ ξ, ‖f ξ‖ₑ ^ ((2 : ℕ) : ℝ) at hh
  rw [eLpNorm_congr_ae (SchwartzMap.coeFn_toLp f 2 volume), ← ENNReal.rpow_natCast, hh]
  simp only [ENNReal.rpow_natCast]
  apply lintegral_congr
  intro ξ
  change ‖(𝓕 (h2Schwartz (traceTestSchwartz u))) ξ‖ₑ ^ 2 = _
  rw [fourier_h2Schwartz, enorm_mul, mul_pow, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), ← ENNReal.ofReal_pow (by positivity), windowWeight, Real.rpow_two]

private theorem h2Coordinate_linear {Q : Set (Fin 4 → ℝ)} :
    ∃ B : TestFn Q →ₗ[ℝ] Lp ℂ 2 (volume : Measure E), ⇑B = h2Coordinate := by
  refine ⟨{ toFun := h2Coordinate, map_add' := ?_, map_smul' := ?_ }, rfl⟩
  · intro u v
    have hu : traceTestSchwartz (u + v) = traceTestSchwartz u + traceTestSchwartz v := by
      ext x
      simp [traceTestSchwartz_apply]
    rw [h2Coordinate, h2Schwartz, hu, ← SchwartzMap.laplacianCLM_eq', map_add, add_sub_add_comm]
    exact (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_add _ _
  · intro c u
    have hu : traceTestSchwartz (c • u) = (c : ℂ) • traceTestSchwartz u := by
      ext x
      simp [traceTestSchwartz_apply, smul_eq_mul]
    rw [h2Coordinate, h2Schwartz, hu, ← SchwartzMap.laplacianCLM_eq (𝕜 := ℂ), map_smul, ← smul_sub]
    rw [RingHom.id_apply, SchwartzMap.laplacianCLM_eq]
    change (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure E)) ((c : ℂ) • h2Schwartz (traceTestSchwartz u)) =
      (c : ℂ) • (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure E)) (h2Schwartz (traceTestSchwartz u))
    exact (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure E)).map_smul (c : ℂ) _

private theorem h2Coordinate_orthogonal {Q : Set (Fin 4 → ℝ)} {u v : TestFn Q}
    (hd : Disjoint (tsupport (⇑u)) (tsupport (⇑v))) :
    ⟪h2Coordinate u, h2Coordinate v⟫ = 0 := by
  rw [L2.inner_def]
  change (∫ x, ⟪((h2Schwartz (traceTestSchwartz u)).toLp 2 volume) x,
    ((h2Schwartz (traceTestSchwartz v)).toLp 2 volume) x⟫) = _
  rw [← integral_zero E ℝ]
  apply integral_congr_ae
  filter_upwards [SchwartzMap.coeFn_toLp (h2Schwartz (traceTestSchwartz u)) 2 volume,
    SchwartzMap.coeFn_toLp (h2Schwartz (traceTestSchwartz v)) 2 volume] with x hx hy
  rw [hx, hy]
  have hpre (a : TestFn Q) :
      tsupport (⇑(traceTestSchwartz a)) ⊆ ofLp ⁻¹' tsupport (⇑a) := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage (PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).continuous)
    intro z hz
    change ofLp z ∈ tsupport (⇑a)
    by_contra h
    exact hz (by rw [traceTestSchwartz_apply, image_eq_zero_of_notMem_tsupport h, Complex.ofReal_zero])
  by_cases hu : ofLp x ∈ tsupport (⇑u)
  · rw [h2Schwartz_support _ _ (fun h => Set.disjoint_left.mp hd hu (hpre v h)), inner_zero_right]
  · rw [h2Schwartz_support _ _ (fun h => hu (hpre u h)), inner_zero_left]

private theorem sobolevNormSq_mono {Q : Set (Fin 4 → ℝ)} (u : TestFn Q)
    {s t : ℝ} (h : s ≤ t) : sobolevNorm s u ^ 2 ≤ sobolevNorm t u ^ 2 := by
  rw [← angular_testNorm, ← angular_testNorm]
  apply lintegral_mono
  intro ξ
  apply mul_le_mul_left
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le
    (le_add_of_nonneg_right (sq_nonneg _)) h)

/-- A family with disjoint supports and a common squared (H^2) norm bound
satisfies the span estimate in paper line 3407 for every (sle2). -/
theorem sobolevSpan_of_disjoint {Q : Set (Fin 4 → ℝ)} {ι : Type*}
    (I : Finset ι) (u : ι → TestFn Q) (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (tsupport (⇑(u i))) (tsupport (⇑(u j))))
    {s B : ℝ} (hs : s ≤ 2) (hB : 0 ≤ B)
    (hu : ∀ i ∈ I, sobolevNorm 2 (u i) ^ 2 ≤ ENNReal.ofReal B) (a : ι → ℝ) :
    sobolevNorm s (⇑(∑ i ∈ I, a i • u i) : _ → ℝ) ^ 2 ≤
      ENNReal.ofReal (B * ∑ i ∈ I, a i ^ 2) := by
  classical
  obtain ⟨T, hT⟩ := h2Coordinate_linear (Q := Q)
  have he (v : TestFn Q) : T v = h2Coordinate v := congrFun hT v
  have hreal (i : ι) (hi : i ∈ I) : ‖T (u i)‖ ^ 2 ≤ B := by
    have hh := hu i hi
    rw [← h2Coordinate_norm, ← he, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)] at hh
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp hh
  have hortho (i j : ι) (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) :
      ⟪T (u i), T (u j)⟫ = 0 := by
    rw [he, he]
    exact h2Coordinate_orthogonal (hdisj i hi j hj hne)
  change sobolevNorm s (∑ i ∈ I, a i • u i : TestFn Q) ^ 2 ≤ _
  refine (sobolevNormSq_mono _ hs).trans ?_
  rw [← h2Coordinate_norm, ← he, map_sum, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [map_smul]
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  calc
    _ = ∑ i ∈ I, a i ^ 2 * ‖T (u i)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [inner_sum, Finset.sum_eq_single_of_mem i hi]
      · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
        ring
      · intro j hj hji
        rw [real_inner_smul_left, real_inner_smul_right, hortho i j hi hj hji.symm, mul_zero, mul_zero]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi =>
        (mul_le_mul_of_nonneg_left (hreal i hi) (sq_nonneg _)).trans_eq (mul_comm _ _)

end Phi44.Proofs.W2
