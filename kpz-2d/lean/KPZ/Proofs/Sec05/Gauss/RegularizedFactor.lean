module

public import KPZ.Proofs.Sec05.Gauss.PeriodicContact

/-!
Comparison of the single-pair factor with the smooth inverse-distance weight.
The regularization is chosen after the disk profile, while the comparison
constant is uniform.
-/

open Filter MeasureTheory Metric
open scoped ENNReal ContDiff Topology

namespace KPZ

private theorem gauss_bounded_compact {F : Type*} [NormedAddCommGroup F] {f : Plane → F}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖f z‖ ≤ B := by
  obtain ⟨B, hB⟩ := ((show IsCompact (tsupport f) from hc).image hf.norm).bddAbove
  refine ⟨max 0 B, le_max_left _ _, fun z => ?_⟩
  by_cases hz : z ∈ tsupport f
  · exact (hB ⟨z, hz, rfl⟩).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
    exact le_max_left _ _

private theorem gauss_profile_regularized {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {u C A : ℝ} (hu : 0 < u) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hpos : ∀ z, 0 ≤ gaussProfileCorrection χ z)
    (hψ : ∀ z, ‖z‖ * gaussProfileCorrection χ z ≤ C * u)
    (hg : ∀ z, ‖z‖ * ‖gradient (gaussProfileCorrection χ) z‖ ≤
      A * u * (1 + gaussProfileCorrection χ z) * gaussContactBump z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : Plane,
      gaussProfileCorrection χ z ≤ (C + 1) * u * gaussContactCutoff ε z ∧
        ‖gradient (gaussProfileCorrection χ) z‖ ≤
          (A + 1) * u * (1 + gaussProfileCorrection χ z) * gaussContactCutoff ε z := by
  let ψ := gaussProfileCorrection χ
  have hs := gauss_profileCorrection_smooth hχ
  have hc : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) (1 / 2)) ?_
    intro z hz
    by_contra hn
    have H : 1 / 2 < ‖z‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hn
    exact hz (gauss_profileCorrection_zero χ H.le)
  have hcG : HasCompactSupport (gradient ψ) :=
    (hc.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ Plane).symm)
  obtain ⟨B, hB, hBb⟩ := gauss_bounded_compact hs.continuous hc
  obtain ⟨D, hD, hDb⟩ := gauss_bounded_compact
    (gauss_contDiff_gradient ((contDiff_infty.mp hs) 2)).continuous hcG
  let ε := u / (1 + B + D)
  have hε : 0 < ε := div_pos hu (by positivity)
  have hεB : ε * B ≤ u := by
    have H := mul_le_mul_of_nonneg_left (show B ≤ 1 + B + D by linarith) hε.le
    refine H.trans_eq ?_
    dsimp only [ε]
    field_simp (disch := positivity)
  have hεD : ε * D ≤ u := by
    have H := mul_le_mul_of_nonneg_left (show D ≤ 1 + B + D by linarith) hε.le
    refine H.trans_eq ?_
    dsimp only [ε]
    field_simp (disch := positivity)
  refine ⟨ε, hε, fun z => ?_⟩
  have hr : 0 < gaussContactRadius ε z := Real.sqrt_pos.2 (by positivity)
  have hr' : gaussContactRadius ε z ≤ ‖z‖ + ε := by
    apply (sq_le_sq₀ hr.le (by positivity)).mp
    unfold gaussContactRadius
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [mul_nonneg hε.le (norm_nonneg z)]
  by_cases hz : ‖z‖ ≤ 1 / 2
  · have hb : gaussContactBump z = 1 :=
      gaussContactBump.one_of_mem_closedBall (by
        change dist z 0 ≤ (5 : ℝ) / 8
        rw [dist_zero_right]
        linarith)
    have hψ₀ : 0 ≤ ψ z := hpos z
    have hb' : gaussContactCutoff ε z = 1 / gaussContactRadius ε z := by
      rw [gaussContactCutoff, hb]
    have hn₁ : gaussContactRadius ε z * ψ z ≤ (C + 1) * u := by
      have hh := (mul_le_mul_of_nonneg_right hr' hψ₀)
      have hd := mul_le_mul_of_nonneg_left (show ψ z ≤ B by
        simpa only [Real.norm_of_nonneg (hpos z), ψ] using hBb z) hε.le
      linarith only [hh, hd, hεB, hψ z]
    have hn₂ : gaussContactRadius ε z * ‖gradient ψ z‖ ≤
        (A + 1) * u * (1 + ψ z) := by
      have hh := mul_le_mul_of_nonneg_right hr' (norm_nonneg (gradient ψ z))
      have hd := mul_le_mul_of_nonneg_left (hDb z) hε.le
      have H := hg z
      rw [hb, mul_one] at H
      linarith only [hh, hd, hεD, H, mul_nonneg hu.le hψ₀]
    constructor
    · rw [hb', mul_one_div]
      exact (le_div_iff₀ hr).2 (by simpa only [mul_comm] using hn₁)
    · rw [hb', mul_one_div]
      exact (le_div_iff₀ hr).2 (by simpa only [mul_comm] using hn₂)
  · have hψz := gauss_profileCorrection_zero χ (le_of_not_ge hz)
    have hW : ∀ᶠ y in 𝓝 z, 1 / 2 < ‖y‖ := continuous_norm.continuousAt.eventually
      (lt_mem_nhds (lt_of_not_ge hz))
    have he : ψ =ᶠ[𝓝 z] fun _ => 0 :=
      hW.mono fun _ hy => gauss_profileCorrection_zero χ hy.le
    have hG : gradient ψ z = 0 := by
      apply (InnerProductSpace.toDual ℝ Plane).injective
      rw [toDual_gradient, map_zero, he.fderiv_eq, fderiv_const_apply]
    change ψ z ≤ _ ∧ ‖gradient ψ z‖ ≤ _
    simp only [hψz, show ψ z = 0 from hψz, hG, norm_zero, add_zero, mul_one]
    exact ⟨mul_nonneg (by positivity) (gauss_contactCutoff_nonneg hε _),
      mul_nonneg (by positivity) (gauss_contactCutoff_nonneg hε _)⟩

private theorem gauss_profile_times_radius {η : Mollifier} {d v K : ℝ} {χ : Plane → ℝ}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hv : 0 < v) (hK : 0 ≤ K)
    (hvu : v ≤ referenceCoupling η d v) (hu₁ : referenceCoupling η d v ≤ 1)
    (hχ : IsDiskProfile η d v χ)
    (hinner : ∀ z : Plane, ‖z‖ ≤ d → gammaFactor η d v d ≤ χ z ∧
      χ z ≤ (1 + K * v) * gammaFactor η d v d) (z : Plane) :
    ‖z‖ * gaussProfileCorrection χ z ≤ (1 + K) * referenceCoupling η d v := by
  have hu := hv.trans_le hvu
  by_cases hz : ‖z‖ ≤ 1 / 2
  · have h₁ := (gauss_profileCorrection_bound hd hd₁ hv hK hvu hu₁ hχ hinner z).2 hz
    have hlog := Real.log_le_sub_one_of_pos
      (one_div_pos.mpr (hd.trans_le (le_max_right ‖z‖ d)))
    have hh : ‖z‖ * (1 + Real.log (1 / max ‖z‖ d)) ≤ 1 := by
      have H := mul_le_mul_of_nonneg_left hlog (norm_nonneg z)
      have H' := (div_le_one₀ (hd.trans_le (le_max_right ‖z‖ d))).2 (le_max_left ‖z‖ d)
      simp only [one_div] at H
      rw [div_eq_mul_inv] at H'
      simp only [one_div]
      linarith only [H, H']
    calc
      _ ≤ ‖z‖ * ((1 + K) * referenceCoupling η d v * (1 + Real.log (1 / max ‖z‖ d))) :=
        mul_le_mul_of_nonneg_left h₁ (norm_nonneg z)
      _ = ((1 + K) * referenceCoupling η d v) * (‖z‖ * (1 + Real.log (1 / max ‖z‖ d))) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hh
  · rw [gauss_profileCorrection_zero χ (le_of_not_ge hz), mul_zero]
    positivity

private theorem gauss_displacement_norm {n : ℕ} (i j : Fin n) :
    ‖gaussPairDisplacement i j‖ ≤ 2 := by
  refine (gaussPairDisplacement i j).opNorm_le_bound (by norm_num) (fun x => ?_)
  rw [gaussPairDisplacement_apply, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (PiLp.norm_apply_le x i) (PiLp.norm_apply_le x j))

private theorem gauss_norm_gradient_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (g : F → ℝ) (y : F) : ‖gradient g y‖ = ‖fderiv ℝ g y‖ := by
  rw [← toDual_gradient, (InnerProductSpace.toDual ℝ F).norm_map]

private theorem gauss_affine_gradient_bound {n : ℕ} {f : Plane → ℝ}
    (hf : Differentiable ℝ f) (i j : Fin n) (c : Plane) (x : GaussianConfigSpace n) :
    ‖gradient (fun y => f (gaussPairDisplacement i j y - c)) x‖ ≤
      2 * ‖gradient f (gaussPairDisplacement i j x - c)‖ := by
  let D := gaussPairDisplacement i j
  have hd := (hf (D x - c)).hasFDerivAt.comp x (D.hasFDerivAt.sub_const c)
  have he : fderiv ℝ (fun y => f (D y - c)) x = (fderiv ℝ f (D x - c)).comp D := hd.fderiv
  calc
    _ = ‖fderiv ℝ (fun y : GaussianConfigSpace n => f (D y - c)) x‖ := gauss_norm_gradient_eq _ _
    _ ≤ 2 * ‖fderiv ℝ f (D x - c)‖ := by
      rw [he]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (gauss_displacement_norm i j) (norm_nonneg _)
    _ = _ := congrArg (fun r : ℝ => 2 * r) (gauss_norm_gradient_eq f (D x - c)).symm

/-- The regularized contact weight controls both the deviation from one and the
gradient of the periodic pair factor. -/
public theorem gauss_pairFactor_regularized (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {η : Mollifier} {d v : ℝ} {χ : Plane → ℝ},
      0 < d → d ≤ 1 → 0 < v →
      v ≤ referenceCoupling η d v → referenceCoupling η d v ≤ 1 →
      IsDiskProfile η d v χ →
      (∀ z : Plane, ‖z‖ ≤ d → gammaFactor η d v d ≤ χ z ∧
        χ z ≤ (1 + K * v) * gammaFactor η d v d) →
      (∀ z : Plane, ‖z‖ ≤ 1 →
        ‖z‖ * ‖gradient χ z‖ ≤ K * referenceCoupling η d v * χ z) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) {l : ℝ≥0∞}, 2 ≤ l.toReal → ∀ i j : Fin n,
        ∀ c : Plane, ∀ x : GaussianConfigSpace n,
          let H := gaussPeriodicFactor l χ i j c
          let T := gaussPeriodicContactWeight l ε (gaussPairDisplacement i j x - c)
          H x - 1 ≤ C * referenceCoupling η d v * T ∧
          ‖gradient H x‖ ≤ C * referenceCoupling η d v * H x * T := by
  obtain ⟨A, hA, hg⟩ := gauss_profileCorrection_gradient_bound K hK
  let C := (2 + K) + 2 * (A + 1)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro η d v χ hd hd₁ hv hvu hu₁ hχ hinner hgrad
  let u := referenceCoupling η d v
  have hu : 0 < u := hv.trans_le hvu
  have hpos (z : Plane) := (gauss_profileCorrection_bound hd hd₁ hv hK hvu hu₁ hχ hinner z).1
  obtain ⟨ε, hε, hεb⟩ := gauss_profile_regularized hχ.contDiff hu (by positivity : 0 ≤ 1 + K)
    hA hpos (gauss_profile_times_radius hd hd₁ hv hK hvu hu₁ hχ hinner)
    (hg hd hd₁ hv hvu hu₁ hχ hinner hgrad)
  refine ⟨ε, hε, ?_⟩
  intro n l hl i j c x
  let D := gaussPairDisplacement i j
  have ht := (D.continuous.sub continuous_const).continuousAt (x := x).tendsto (f := fun y => D y - c)
  have hψ (z : Plane) (hz : 3 / 4 ≤ ‖z‖) : gaussProfileCorrection χ z = 0 :=
    gauss_profileCorrection_zero χ (by linarith)
  have hT (z : Plane) (hz : 3 / 4 ≤ ‖z‖) : gaussContactCutoff ε z = 0 :=
    gauss_contactCutoff_zero ε hz
  rcases gauss_lattice_local_translates hl (D x - c) with ⟨β, hβ⟩ | hX
  · let z := D x - (c + (β : Plane))
    have he := (gauss_periodize_eq_single hβ hψ).comp_tendsto ht
    have hTe := (gauss_periodize_eq_single hβ hT).eq_of_nhds
    have hH : gaussPeriodicFactor l χ i j c =ᶠ[𝓝 x]
        fun y => (fun w => 1 + gaussProfileCorrection χ w) (D y - (c + β)) := by
      filter_upwards [he] with y hy
      change periodize l (gaussProfileCorrection χ) (D y - c) =
        gaussProfileCorrection χ (D y - c - β) at hy
      change 1 + periodize l (gaussProfileCorrection χ) (D y - c) =
        1 + gaussProfileCorrection χ (D y - (c + β))
      rw [hy, sub_sub]
    have hD (w : Plane) : gradient (fun y => 1 + gaussProfileCorrection χ y) w =
        gradient (gaussProfileCorrection χ) w := by
      apply (InnerProductSpace.toDual ℝ Plane).injective
      simp only [toDual_gradient]
      have h := (gauss_profileCorrection_smooth hχ.contDiff).differentiable (by simp) w
      exact (h.hasFDerivAt.const_add (1 : ℝ)).fderiv
    have hd : Differentiable ℝ (fun w : Plane => 1 + gaussProfileCorrection χ w) :=
      (differentiable_const (1 : ℝ)).add ((gauss_profileCorrection_smooth hχ.contDiff).differentiable (by simp))
    have hge : gradient (gaussPeriodicFactor l χ i j c) x =
        gradient (fun y => (fun w => 1 + gaussProfileCorrection χ w) (D y - (c + β))) x := by
      apply (InnerProductSpace.toDual ℝ (GaussianConfigSpace n)).injective
      simp only [toDual_gradient]
      exact hH.fderiv_eq
    change _ - 1 ≤ C * u * periodize l (gaussContactCutoff ε) (D x - c) ∧
      _ ≤ C * u * gaussPeriodicFactor l χ i j c x * periodize l (gaussContactCutoff ε) (D x - c)
    rw [hTe, sub_sub, hge, hH.eq_of_nhds]
    constructor
    · change 1 + gaussProfileCorrection χ z - 1 ≤ C * u * gaussContactCutoff ε z
      rw [add_sub_cancel_left]
      exact (hεb z).1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hu.le)
        (gauss_contactCutoff_nonneg hε _))
    · have hbound := gauss_affine_gradient_bound hd i j (c + β) x
      rw [hD] at hbound
      change _ ≤ C * u * (1 + gaussProfileCorrection χ z) * gaussContactCutoff ε z
      refine hbound.trans ((mul_le_mul_of_nonneg_left (hεb z).2 (by norm_num)).trans ?_)
      calc
        _ = (2 * (A + 1)) * u * (1 + gaussProfileCorrection χ z) * gaussContactCutoff ε z := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (gauss_contactCutoff_nonneg hε _)
          apply mul_le_mul_of_nonneg_right _ (by linarith only [hpos z])
          apply mul_le_mul_of_nonneg_right _ hu.le
          dsimp only [C]
          linarith only [hK]
  · have he := (gauss_periodize_eq_zero hX hψ).comp_tendsto ht
    have hTe := (gauss_periodize_eq_zero hX hT).eq_of_nhds
    have hH : gaussPeriodicFactor l χ i j c =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [he] with y hy
      change periodize l (gaussProfileCorrection χ) (D y - c) = 0 at hy
      change 1 + periodize l (gaussProfileCorrection χ) (D y - c) = _
      rw [hy, add_zero]
    have hge : gradient (gaussPeriodicFactor l χ i j c) x = 0 := by
      apply (InnerProductSpace.toDual ℝ (GaussianConfigSpace n)).injective
      rw [toDual_gradient, map_zero, hH.fderiv_eq, fderiv_const_apply]
    change _ - 1 ≤ C * u * periodize l (gaussContactCutoff ε) (D x - c) ∧
      _ ≤ C * u * gaussPeriodicFactor l χ i j c x * periodize l (gaussContactCutoff ε) (D x - c)
    rw [hTe, hH.eq_of_nhds, hge]
    simp

end KPZ
