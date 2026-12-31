module

public import KPZ.Proofs.Sec05.Gauss.Profile
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import KPZ.Proofs.Sec05.Gauss.Calculus
import KPZ.Proofs.Sanity
import KPZ.Proofs.Sec05.ContactSquare.PeriodicPotential

/-!
The planar cutoff of the disk profile in Step 1 of Lemma 5.5.
The inner cutoff has a plateau through radius three eighths, which contains
the entire support of the pair interaction.
-/

open Filter Laplacian MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace Topology

namespace KPZ

@[expose] public noncomputable def gaussProfileBump : ContDiffBump (0 : Plane) :=
  ⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩

/-- Cutoff used with the inverse distance in the contact terms. -/
@[expose] public noncomputable def gaussContactBump : ContDiffBump (0 : Plane) :=
  ⟨5 / 8, 3 / 4, by norm_num, by norm_num⟩

/-- The compactly supported correction to a single planar disk profile. -/
@[expose] public noncomputable def gaussProfileCorrection (χ : Plane → ℝ) (z : Plane) : ℝ :=
  gaussProfileBump z * (χ z - 1)

public theorem gauss_profileCorrection_smooth {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (gaussProfileCorrection χ) :=
  gaussProfileBump.contDiff.mul (hχ.sub contDiff_const)

public theorem gauss_profileCorrection_zero (χ : Plane → ℝ) {z : Plane}
    (hz : 1 / 2 ≤ ‖z‖) : gaussProfileCorrection χ z = 0 := by
  have hb : gaussProfileBump z = 0 :=
    gaussProfileBump.zero_of_le_dist (by rwa [dist_zero_right])
  rw [gaussProfileCorrection, hb, zero_mul]

private theorem gauss_profileCorrection_agrees (χ : Plane → ℝ) {z : Plane}
    (hz : ‖z‖ < 3 / 8) :
    gaussProfileCorrection χ =ᶠ[𝓝 z] fun w => χ w - 1 := by
  have h := gaussProfileBump.eventuallyEq_one_of_mem_ball
    (by simpa only [Metric.mem_ball, dist_zero_right, gaussProfileBump] using hz)
  filter_upwards [h] with w hw
  change gaussProfileBump w = 1 at hw
  rw [gaussProfileCorrection, hw, one_mul]

private theorem gauss_profileCorrection_eventually_zero (χ : Plane → ℝ)
    {z : Plane} (hz : 1 / 2 < ‖z‖) :
    gaussProfileCorrection χ =ᶠ[𝓝 z] fun _ => 0 := by
  have h := (continuous_norm.continuousAt.eventually (lt_mem_nhds hz))
  exact h.mono (fun _ hw => gauss_profileCorrection_zero χ hw.le)

private theorem gauss_profileBump_derivatives :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : Plane, ‖z‖ ≤ 1 / 2 →
      ‖gradient gaussProfileBump z‖ ≤ B ∧ |Δ (gaussProfileBump : Plane → ℝ) z| ≤ B := by
  have hB : ContDiff ℝ 2 (gaussProfileBump : Plane → ℝ) := gaussProfileBump.contDiff
  have hg := (gauss_contDiff_gradient hB).continuous
  have hD : Continuous (Δ (gaussProfileBump : Plane → ℝ)) := by
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
    exact continuous_finsetSum _ fun i _ =>
      (continuous_eval_const ![b i, b i]).comp (hB.continuous_iteratedFDeriv (by norm_num))
  let f (z : Plane) := ‖gradient gaussProfileBump z‖ + |Δ (gaussProfileBump : Plane → ℝ) z|
  have hf : Continuous f := hg.norm.add hD.abs
  obtain ⟨z, _, hmax⟩ := (isCompact_closedBall (0 : Plane) (1 / 2)).exists_isMaxOn
    ⟨0, by simp⟩ hf.continuousOn
  refine ⟨f z, by dsimp only [f]; positivity, fun w hw => ?_⟩
  have hm := hmax (show w ∈ closedBall (0 : Plane) (1 / 2) by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hw)
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hm,
    (le_add_of_nonneg_left (norm_nonneg _)).trans hm⟩

private theorem gauss_profile_annulus_bound {η : Mollifier} {d v K : ℝ} {χ : Plane → ℝ}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hv : 0 < v) (hK : 0 ≤ K)
    (hvu : v ≤ referenceCoupling η d v) (hu₁ : referenceCoupling η d v ≤ 1)
    (hχ : IsDiskProfile η d v χ)
    (hinner : ∀ z : Plane, ‖z‖ ≤ d → gammaFactor η d v d ≤ χ z ∧
      χ z ≤ (1 + K * v) * gammaFactor η d v d)
    (hgrad : ∀ z : Plane, ‖z‖ ≤ 1 →
      ‖z‖ * ‖gradient χ z‖ ≤ K * referenceCoupling η d v * χ z)
    (z : Plane) (hz₀ : 1 / 4 ≤ ‖z‖) (hz₁ : ‖z‖ ≤ 1) :
    0 ≤ χ z - 1 ∧ χ z - 1 ≤ 4 * (1 + K) * referenceCoupling η d v ∧
      ‖gradient χ z‖ ≤ 4 * K * (1 + 4 * (1 + K)) * referenceCoupling η d v := by
  let u := referenceCoupling η d v
  have hu : 0 < u := hv.trans_le hvu
  obtain ⟨hpos, hb⟩ := gauss_disk_profile_log_bound hd hd₁ hv hK hvu hu₁ hχ hinner z hz₁
  have hlog : Real.log (1 / max ‖z‖ d) ≤ 3 := by
    have hh := Real.log_le_sub_one_of_pos
      (one_div_pos.mpr (hd.trans_le (le_max_right ‖z‖ d)))
    have hh' := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 4)
      (hz₀.trans (le_max_left ‖z‖ d))
    linarith only [hh, hh']
  have hupp : χ z - 1 ≤ 4 * (1 + K) * u := by
    refine hb.trans ?_
    have H := mul_le_mul_of_nonneg_left (add_le_add_right hlog 1 : 1 +
      Real.log (1 / max ‖z‖ d) ≤ 1 + 3) (by positivity : 0 ≤ (1 + K) * u)
    linarith only [H]
  have hχup : χ z ≤ 1 + 4 * (1 + K) := by
    have H := mul_le_mul_of_nonneg_left hu₁ (by positivity : 0 ≤ 4 * (1 + K))
    linarith only [hupp, H]
  have H := (mul_le_mul_of_nonneg_right hz₀ (norm_nonneg (gradient χ z))).trans
    ((hgrad z hz₁).trans (mul_le_mul_of_nonneg_left hχup (mul_nonneg hK hu.le)))
  exact ⟨sub_nonneg.mpr hpos, hupp, by linarith only [H]⟩

/-- The planar correction keeps the disk equation at the contact and leaves
only a uniformly small residual on the annulus. -/
public theorem gauss_profile_residual (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {η : Mollifier} {d v : ℝ} {χ : Plane → ℝ},
      0 < d → d ≤ 1 → 0 < v →
      v ≤ referenceCoupling η d v → referenceCoupling η d v ≤ 1 →
      IsDiskProfile η d v χ →
      (∀ z : Plane, ‖z‖ ≤ d → gammaFactor η d v d ≤ χ z ∧
        χ z ≤ (1 + K * v) * gammaFactor η d v d) →
      (∀ z : Plane, ‖z‖ ≤ 1 →
        ‖z‖ * ‖gradient χ z‖ ≤ K * referenceCoupling η d v * χ z) →
      ∀ z : Plane, |Δ (gaussProfileCorrection χ) z +
        pairPotential η d v z * (1 + gaussProfileCorrection χ z)| ≤ C * referenceCoupling η d v := by
  obtain ⟨B, hB, hBb⟩ := gauss_profileBump_derivatives
  refine ⟨4 * (1 + K) * B + 2 * B * (4 * K * (1 + 4 * (1 + K))), by positivity, ?_⟩
  intro η d v χ hd hd₁ hv hvu hu₁ hχ hinner hgrad z
  let u := referenceCoupling η d v
  have hu : 0 < u := hv.trans_le hvu
  by_cases hz : ‖z‖ < 3 / 8
  · have he := gauss_profileCorrection_agrees χ hz
    rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds, he.eq_of_nhds]
    have hsub : ContDiffAt ℝ 2 χ z := ((contDiff_infty.mp hχ.contDiff) 2).contDiffAt
    have hΔ : Δ (fun w => χ w - 1) z = Δ χ z := by
      have hh := hsub.laplacian_sub (contDiffAt_const (c := (1 : ℝ)))
      change Δ (fun w => χ w - 1) z = _ at hh
      simpa only [InnerProductSpace.laplacian_const, Pi.zero_apply, sub_zero] using hh
    rw [hΔ, show 1 + (χ z - 1) = χ z by ring, hχ.laplacian_add z (by linarith), abs_zero]
    positivity
  by_cases hz' : ‖z‖ ≤ 1 / 2
  · have hnorm := gauss_profile_annulus_bound hd hd₁ hv hK hvu hu₁ hχ hinner hgrad z
      (by linarith) (by linarith)
    have hpot := KPZ.ContactSquare.pairPotential_zero_of_lt η hd (d := d) (v := v) (x := z) (by
      linarith)
    have hχ₂ := (contDiff_infty.mp hχ.contDiff) 2
    have hχ₁ := hχ₂.differentiable (by norm_num)
    have he : Δ (fun w => χ w - 1) z = 0 := by
      have h := hχ₂.contDiffAt.laplacian_sub (contDiffAt_const (c := (1 : ℝ))) (x := z)
      have hp := hχ.laplacian_add z (by linarith)
      rw [hpot, zero_mul, add_zero] at hp
      change Δ (fun w => χ w - 1) z = _ at h
      simpa only [InnerProductSpace.laplacian_const, Pi.zero_apply, sub_zero, hp] using h
    have hg : gradient (fun w => χ w - 1) z = gradient χ z := by
      apply (InnerProductSpace.toDual ℝ Plane).injective
      simp only [toDual_gradient]
      exact ((hχ₁ z).hasFDerivAt.sub_const (1 : ℝ)).fderiv
    rw [hpot, zero_mul, add_zero]
    change |Δ (fun w => gaussProfileBump w * (χ w - 1)) z| ≤ _
    rw [gauss_laplacian_mul gaussProfileBump.contDiff (hχ₂.sub contDiff_const),
      he, mul_zero, zero_add, hg]
    have hD : |(χ z - 1) * Δ (gaussProfileBump : Plane → ℝ) z| ≤
        (4 * (1 + K) * u) * B := by
      rw [abs_mul, abs_of_nonneg hnorm.1]
      exact mul_le_mul hnorm.2.1 (hBb z hz').2 (abs_nonneg _) (by positivity)
    have hG : |2 * inner ℝ (gradient gaussProfileBump z) (gradient χ z)| ≤
        2 * B * (4 * K * (1 + 4 * (1 + K)) * u) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hBb z hz').1 hnorm.2.2 (norm_nonneg _) hB)) (by norm_num)
    exact (abs_add_le ..).trans ((add_le_add hD hG).trans_eq (by ring))
  · have he := gauss_profileCorrection_eventually_zero χ (lt_of_not_ge hz')
    have hpot := KPZ.ContactSquare.pairPotential_zero_of_lt η hd (d := d) (v := v) (x := z) (by
      linarith)
    rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds, InnerProductSpace.laplacian_const,
      Pi.zero_apply, hpot, zero_mul, zero_add, abs_zero]
    positivity

/-- The correction is nonnegative, with a logarithmic bound on its support. -/
public theorem gauss_profileCorrection_bound {η : Mollifier} {d v K : ℝ} {χ : Plane → ℝ}
    (hd : 0 < d) (hd₁ : d ≤ 1) (hv : 0 < v) (hK : 0 ≤ K)
    (hvu : v ≤ referenceCoupling η d v) (hu₁ : referenceCoupling η d v ≤ 1)
    (hχ : IsDiskProfile η d v χ)
    (hinner : ∀ z : Plane, ‖z‖ ≤ d → gammaFactor η d v d ≤ χ z ∧
      χ z ≤ (1 + K * v) * gammaFactor η d v d)
    (z : Plane) :
    0 ≤ gaussProfileCorrection χ z ∧
      (‖z‖ ≤ 1 / 2 → gaussProfileCorrection χ z ≤
        (1 + K) * referenceCoupling η d v * (1 + Real.log (1 / max ‖z‖ d))) := by
  by_cases hz : ‖z‖ ≤ 1 / 2
  · obtain ⟨hl, hh⟩ := gauss_disk_profile_log_bound hd hd₁ hv hK hvu hu₁ hχ hinner z (by linarith)
    unfold gaussProfileCorrection
    exact ⟨mul_nonneg gaussProfileBump.nonneg (sub_nonneg.mpr hl), fun _ =>
      (mul_le_of_le_one_left (sub_nonneg.mpr hl) gaussProfileBump.le_one).trans hh⟩
  · rw [gauss_profileCorrection_zero χ (le_of_not_ge hz)]
    exact ⟨le_rfl, fun hn => False.elim (hz hn)⟩

/-- The logarithmic-gradient estimate for the planar factor, including the cutoff. -/
public theorem gauss_profileCorrection_gradient_bound (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {η : Mollifier} {d v : ℝ} {χ : Plane → ℝ},
      0 < d → d ≤ 1 → 0 < v →
      v ≤ referenceCoupling η d v → referenceCoupling η d v ≤ 1 →
      IsDiskProfile η d v χ →
      (∀ z : Plane, ‖z‖ ≤ d → gammaFactor η d v d ≤ χ z ∧
        χ z ≤ (1 + K * v) * gammaFactor η d v d) →
      (∀ z : Plane, ‖z‖ ≤ 1 →
        ‖z‖ * ‖gradient χ z‖ ≤ K * referenceCoupling η d v * χ z) →
      ∀ z : Plane, ‖z‖ * ‖gradient (gaussProfileCorrection χ) z‖ ≤
        C * referenceCoupling η d v * (1 + gaussProfileCorrection χ z) * gaussContactBump z := by
  obtain ⟨B, hB, hBb⟩ := gauss_profileBump_derivatives
  refine ⟨K + 4 * (1 + K) * B, by positivity, ?_⟩
  intro η d v χ hd hd₁ hv hvu hu₁ hχ hinner hgrad z
  let u := referenceCoupling η d v
  have hu : 0 < u := hv.trans_le hvu
  have hψ := (gauss_profileCorrection_bound hd hd₁ hv hK hvu hu₁ hχ hinner z).1
  by_cases hz : ‖z‖ ≤ 1 / 2
  · have hc : gaussContactBump z = 1 :=
      gaussContactBump.one_of_mem_closedBall (by
        change dist z 0 ≤ (5 : ℝ) / 8
        rw [dist_zero_right]
        linarith)
    have hχd := ((contDiff_infty.mp hχ.contDiff) 2).differentiable (by norm_num)
    have hβd : Differentiable ℝ (gaussProfileBump : Plane → ℝ) :=
      (gaussProfileBump.contDiff (n := 1)).differentiable one_ne_zero
    have hg : gradient (gaussProfileCorrection χ) z =
        gaussProfileBump z • gradient χ z + (χ z - 1) • gradient gaussProfileBump z := by
      apply (InnerProductSpace.toDual ℝ Plane).injective
      simp only [toDual_gradient, map_add, map_smul]
      have h := ((hβd z).hasFDerivAt.mul ((hχd z).hasFDerivAt.sub_const (1 : ℝ))).fderiv
      change fderiv ℝ (gaussProfileCorrection χ) z = _ at h
      exact h
    obtain ⟨hpos, _⟩ := gauss_disk_profile_log_bound hd hd₁ hv hK hvu hu₁ hχ hinner z (by linarith)
    have hβ₀ : 0 ≤ gaussProfileBump z := gaussProfileBump.nonneg
    have hβ₁ : gaussProfileBump z ≤ 1 := gaussProfileBump.le_one
    have hH : gaussProfileBump z * χ z ≤ 1 + gaussProfileCorrection χ z := by
      unfold gaussProfileCorrection
      linarith only [hβ₁]
    have hmain : ‖z‖ * (gaussProfileBump z * ‖gradient χ z‖) ≤
        K * u * (1 + gaussProfileCorrection χ z) := by
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (hgrad z (by linarith)) hβ₀).trans (by
        rw [← mul_assoc, mul_comm (gaussProfileBump z) (K * u), mul_assoc]
        exact mul_le_mul_of_nonneg_left hH (mul_nonneg hK hu.le))
    have herr : ‖z‖ * ((χ z - 1) * ‖gradient gaussProfileBump z‖) ≤
        4 * (1 + K) * B * u := by
      by_cases hz' : ‖z‖ < 3 / 8
      · have hb := gaussProfileBump.eventuallyEq_one_of_mem_ball
          (by simpa only [Metric.mem_ball, dist_zero_right, gaussProfileBump] using hz')
        have hgb : gradient gaussProfileBump z = 0 := by
          apply (InnerProductSpace.toDual ℝ Plane).injective
          rw [toDual_gradient, map_zero, hb.fderiv_eq, fderiv_one, Pi.zero_apply]
        rw [hgb, norm_zero, mul_zero, mul_zero]
        positivity
      · have hh := (gauss_profile_annulus_bound hd hd₁ hv hK hvu hu₁ hχ hinner hgrad z
          (by linarith) (by linarith)).2.1
        calc
          _ ≤ (χ z - 1) * ‖gradient gaussProfileBump z‖ :=
            mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr hpos) (norm_nonneg _)) (by linarith)
          _ ≤ (4 * (1 + K) * u) * B :=
            mul_le_mul hh (hBb z hz).1 (norm_nonneg _) (by positivity)
          _ = _ := by ring
    rw [hc, mul_one, hg]
    calc
      _ ≤ ‖z‖ * (gaussProfileBump z * ‖gradient χ z‖ +
          (χ z - 1) * ‖gradient gaussProfileBump z‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        simpa only [norm_smul, Real.norm_of_nonneg hβ₀, Real.norm_of_nonneg (sub_nonneg.mpr hpos)]
          using norm_add_le (gaussProfileBump z • gradient χ z) ((χ z - 1) • gradient gaussProfileBump z)
      _ ≤ K * u * (1 + gaussProfileCorrection χ z) + 4 * (1 + K) * B * u := by
        rw [mul_add]
        exact add_le_add hmain herr
      _ ≤ _ := by
        change _ ≤ (K + 4 * (1 + K) * B) * u * (1 + gaussProfileCorrection χ z)
        have H := mul_nonneg (show 0 ≤ 4 * (1 + K) * B * u by positivity) hψ
        linarith only [H]
  · have he := gauss_profileCorrection_eventually_zero χ (lt_of_not_ge hz)
    have he' : gradient (gaussProfileCorrection χ) z = 0 := by
      apply (InnerProductSpace.toDual ℝ Plane).injective
      rw [toDual_gradient, map_zero, he.fderiv_eq, fderiv_const_apply]
    rw [he', norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity : 0 ≤ (K + 4 * (1 + K) * B) * u)
      (by linarith only [hψ])) gaussContactBump.nonneg

end KPZ
