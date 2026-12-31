module

public import SigmaModel.Proofs.Bg.Sphere.Group.Uniform
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Chord ball estimates for SpherePacking and SpherePolarNormalizer

For the area estimate at L2844 and the polar estimates at L773–L775 and L3836–L3839,
compare the cone over a chord ball with cylinders parallel to its pole.

The orthogonal splitting is adapted from balaban-lean,
`Balaban/LargeField/Base/SphereChart.lean`, under Apache-2.0 (`LICENSE`).
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal Pointwise RealInnerProductSpace

namespace SigmaModel.Bg.SpherePolar

private noncomputable abbrev PolePerp {n : ℕ} (v : Sph n) : Submodule ℝ (Amb n) :=
  (ℝ ∙ (v : Amb n))ᗮ

/-- The orthogonal splitting is adapted from balaban-lean,
`Balaban/LargeField/Base/SphereChart.lean`, Apache-2.0 (`LICENSE`). -/
private noncomputable def axialEquiv {n : ℕ} (v : Sph n) :
    ℝ × PolePerp v ≃ᵐ Amb n :=
  let L := ℝ ∙ (v : Amb n)
  let e := LinearIsometryEquiv.toSpanUnitSingleton (v : Amb n) (by simp)
  ((e.toMeasurableEquiv.prodCongr (MeasurableEquiv.refl _)).trans
    (MeasurableEquiv.toLp 2 (L × PolePerp v))).trans
    L.orthogonalDecomposition.symm.toMeasurableEquiv

private theorem axialEquiv_apply {n : ℕ} (v : Sph n) (a : ℝ) (y : PolePerp v) :
    axialEquiv v (a, y) = a • (v : Amb n) + (y : Amb n) := by
  change (ℝ ∙ (v : Amb n)).orthogonalDecomposition.symm
    (WithLp.toLp 2 (LinearIsometryEquiv.toSpanUnitSingleton (v : Amb n) (by simp) a, y)) = _
  simp

private theorem axialEquiv_measurePreserving {n : ℕ} (v : Sph n) :
    MeasurePreserving (axialEquiv v) volume volume := by
  let L := ℝ ∙ (v : Amb n)
  let e : ℝ ≃ₗᵢ[ℝ] L := LinearIsometryEquiv.toSpanUnitSingleton (v : Amb n) (by simp)
  have hp := e.measurePreserving.prod (MeasurePreserving.id (volume : Measure (PolePerp v)))
  exact L.orthogonalDecomposition.symm.measurePreserving.comp
    ((WithLp.volume_preserving_toLp L (PolePerp v)).comp hp)

private theorem axialEquiv_norm_sq {n : ℕ} (v : Sph n) (a : ℝ) (y : PolePerp v) :
    ‖axialEquiv v (a, y)‖ ^ 2 = a ^ 2 + ‖y‖ ^ 2 := by
  have hy : inner ℝ (v : Amb n) (y : Amb n) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
  rw [axialEquiv_apply, norm_add_sq_real, inner_smul_left, hy, norm_smul]
  simp

private noncomputable def capCone {n : ℕ} (v : Sph n) (r : ℝ) : Set (Amb n) :=
  Ioo (0 : ℝ) 1 • (Subtype.val '' ball v r)

private theorem capCone_upper {n : ℕ} (v : Sph n) (r : ℝ) :
    axialEquiv v ⁻¹' capCone v r ⊆ Ioo (-1 : ℝ) 1 ×ˢ ball (0 : PolePerp v) r := by
  rintro ⟨a, y⟩ hp
  change axialEquiv v (a, y) ∈ capCone v r at hp
  obtain ⟨t, ht, _, ⟨q, hq, rfl⟩, hx⟩ := hp
  have he : axialEquiv v (a, y) = t • (q : Amb n) := hx.symm
  have hsize : ‖axialEquiv v (a, y)‖ = t := by
    rw [he, norm_smul, Real.norm_of_nonneg ht.1.le]
    simp
  have ha : |a| ≤ t := by
    apply (sq_le_sq₀ (abs_nonneg _) ht.1.le).mp
    rw [sq_abs, ← hsize, axialEquiv_norm_sq]
    linarith [sq_nonneg ‖y‖]
  have hd : ‖axialEquiv v (a - t, y)‖ < r := by
    have hdiff : axialEquiv v (a - t, y) = t • ((q : Amb n) - (v : Amb n)) := by
      rw [smul_sub, ← he, axialEquiv_apply, axialEquiv_apply, sub_smul]
      abel
    have hq' : ‖(q : Amb n) - (v : Amb n)‖ < r := by
      simpa only [mem_ball, Subtype.dist_eq, dist_eq_norm_sub] using hq
    rw [hdiff, norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg _)).trans_lt (by simpa using hq')
  refine ⟨abs_lt.mp (ha.trans_lt ht.2), ?_⟩
  rw [mem_ball, dist_zero_right]
  have hy : ‖y‖ ≤ ‖axialEquiv v (a - t, y)‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [axialEquiv_norm_sq]
    linarith [sq_nonneg (a - t)]
  exact hy.trans_lt hd

private theorem capCone_lower {n : ℕ} (v : Sph n) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    Ioo (1 / 4 : ℝ) (1 / 2) ×ˢ ball (0 : PolePerp v) (r / 8) ⊆
      axialEquiv v ⁻¹' capCone v r := by
  rintro ⟨a, y⟩ ⟨ha, hy⟩
  have ha₀ : 0 < a := by linarith [ha.1]
  have hy' : ‖y‖ < r / 8 := by simpa using hy
  let x := axialEquiv v (a, y)
  have hnorm : ‖a • (v : Amb n)‖ = a := by
    simp [norm_smul, Real.norm_of_nonneg ha₀.le]
  have hdiff : x - a • (v : Amb n) = (y : Amb n) := by
    dsimp [x]
    rw [axialEquiv_apply]
    abel
  have hal : a ≤ ‖x‖ := by
    apply (sq_le_sq₀ ha₀.le (norm_nonneg _)).mp
    rw [show ‖x‖ ^ 2 = a ^ 2 + ‖y‖ ^ 2 from axialEquiv_norm_sq v a y]
    linarith [sq_nonneg ‖y‖]
  have hx₀ : 0 < ‖x‖ := ha₀.trans_le hal
  have hx₁ : ‖x‖ < 1 := by
    have h := norm_add_le (a • (v : Amb n)) (y : Amb n)
    rw [← axialEquiv_apply, hnorm] at h
    change ‖x‖ ≤ a + ‖y‖ at h
    linarith [ha.2]
  let q : Sph n := ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx₀.ne']⟩
  have hscale : ‖x‖ • (q : Amb n) = x := by
    change ‖x‖ • (‖x‖⁻¹ • x) = x
    simp [smul_smul, hx₀.ne']
  have hyx : |‖x‖ - a| ≤ ‖y‖ := by
    change |‖x‖ - a| ≤ ‖(y : Amb n)‖
    simpa only [hnorm, hdiff] using abs_norm_sub_norm_le x (a • (v : Amb n))
  have hchord : ‖x‖ * ‖(q : Amb n) - (v : Amb n)‖ ≤ 2 * ‖y‖ := by
    rw [← Real.norm_of_nonneg hx₀.le, ← norm_smul, smul_sub, hscale]
    calc
      ‖x - ‖x‖ • (v : Amb n)‖
          ≤ ‖x - a • (v : Amb n)‖ + ‖(a - ‖x‖) • (v : Amb n)‖ := by
            convert norm_add_le (x - a • (v : Amb n)) ((a - ‖x‖) • (v : Amb n)) using 2
            rw [sub_smul]
            abel
      _ ≤ 2 * ‖y‖ := by
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_sub_comm]
        change ‖y‖ + |‖x‖ - a| * ‖(v : Amb n)‖ ≤ 2 * ‖y‖
        have hv : ‖(v : Amb n)‖ = 1 := by simp
        rw [hv, mul_one]
        linarith
  have hq : q ∈ ball v r := by
    rw [mem_ball, Subtype.dist_eq, dist_eq_norm_sub]
    apply (mul_lt_mul_iff_right₀ hx₀).mp
    have hquarter : (1 / 4 : ℝ) ≤ ‖x‖ := ha.1.le.trans hal
    nlinarith [mul_le_mul_of_nonneg_left hquarter hr.le]
  exact ⟨‖x‖, ⟨hx₀, hx₁⟩, (q : Amb n), ⟨q, hq, rfl⟩, hscale⟩

private theorem cylinderVolume {n : ℕ} (v : Sph n) (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    volume (Ioo a b ×ˢ ball (0 : PolePerp v) r) =
      ENNReal.ofReal (b - a) * (ENNReal.ofReal (r ^ (n - 1)) *
        volume (ball (0 : PolePerp v) 1)) := by
  have hv : (v : Amb n) ≠ 0 := by
    intro h
    have hn : ‖(v : Amb n)‖ = 1 := by simp
    simp [h] at hn
  have hd := (ℝ ∙ (v : Amb n)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hv, finrank_euclideanSpace_fin] at hd
  change 1 + Module.finrank ℝ (PolePerp v) = n at hd
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    Measure.addHaar_ball_of_pos _ _ hr, show Module.finrank ℝ (PolePerp v) = n - 1 by omega]

private theorem capMeasure {n : ℕ} (v : Sph n) (r : ℝ) :
    sphUnif n (ball v r) =
      (((volume : Measure (Amb n)).toSphere univ)⁻¹ * (n : ℝ≥0∞)) *
        volume (axialEquiv v ⁻¹' capCone v r) := by
  rw [(axialEquiv_measurePreserving v).measure_preimage_equiv, sphUnif, SigmaModel.normalize,
    Measure.smul_apply, smul_eq_mul, Measure.toSphere_apply' _ measurableSet_ball,
    finrank_euclideanSpace_fin, mul_assoc]
  rfl

/-- A measurable version of the orthogonal action on spins. -/
noncomputable def spinRotation {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) : Sph n ≃ᵐ Sph n :=
  (show Sph n ≃ₜ Sph n from
    { toFun := rotSpin g
      invFun := rotSpin g.symm
      left_inv := fun q => Subtype.ext (g.symm_apply_apply q.1)
      right_inv := fun q => Subtype.ext (g.apply_symm_apply q.1)
      continuous_toFun := (g.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (g.symm.continuous.comp continuous_subtype_val).subtype_mk _
    }).toMeasurableEquiv

theorem spinRotation_measurePreserving {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    MeasurePreserving (spinRotation g) (sphUnif n) (sphUnif n) :=
  SphereUniform.proof n g

theorem spinRotation_dist {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (p q : Sph n) :
    dist (spinRotation g p) (spinRotation g q) = dist p q :=
  g.isometry.dist_eq p.1 q.1

theorem exists_spinRotation {n : ℕ} (p q : Sph n) :
    ∃ g : Amb n ≃ₗᵢ[ℝ] Amb n, spinRotation g p = q := by
  refine ⟨(ℝ ∙ ((p : Amb n) - (q : Amb n)))ᗮ.reflection, Subtype.ext ?_⟩
  exact Submodule.reflection_sub (by simp)

private theorem cap_measure_eq {n : ℕ} (p q : Sph n) (r : ℝ) :
    sphUnif n (ball p r) = sphUnif n (ball q r) := by
  obtain ⟨g, hg⟩ := exists_spinRotation p q
  have hp := spinRotation_measurePreserving g
  have hpre : spinRotation g ⁻¹' ball q r = ball p r := by
    ext x
    simp only [mem_preimage, mem_ball, ← hg, spinRotation_dist]
  simpa only [hpre] using hp.measure_preimage_equiv (ball q r)

private theorem cap_bounds_at {n : ℕ} (hn : 0 < n) (v : Sph n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ r, 0 < r → r ≤ 1 → ENNReal.ofReal (c * r ^ (n - 1)) ≤ sphUnif n (ball v r)) ∧
      (∀ r, 0 < r → sphUnif n (ball v r) ≤ ENNReal.ofReal (C * r ^ (n - 1))) := by
  let A : ℝ≥0∞ := ((volume : Measure (Amb n)).toSphere univ)⁻¹ * (n : ℝ≥0∞)
  let B : ℝ≥0∞ := volume (ball (0 : PolePerp v) 1)
  have hA₀ : A ≠ 0 :=
    mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (by exact_mod_cast hn.ne')
  have hA₁ : A ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (sphere_measure_ne_zero hn))
      (ENNReal.natCast_ne_top n)
  have hB₀ : B ≠ 0 := (isOpen_ball.measure_pos volume ⟨0, mem_ball_self one_pos⟩).ne'
  have hB₁ : B ≠ ∞ := measure_ball_lt_top.ne
  have hM : 0 < (A * B).toReal :=
    ENNReal.toReal_pos (mul_ne_zero hA₀ hB₀) (ENNReal.mul_ne_top hA₁ hB₁)
  have hAB : ENNReal.ofReal (A * B).toReal = A * B :=
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top hA₁ hB₁)
  refine ⟨(A * B).toReal * (1 / 4 * (1 / 8) ^ (n - 1)), (A * B).toReal * 2,
    by positivity, by positivity, ?_, ?_⟩
  · intro r hr hr₁
    rw [capMeasure]
    change _ ≤ A * volume _
    refine le_trans ?_ (mul_le_mul_right (measure_mono (capCone_lower v hr hr₁)) A)
    rw [cylinderVolume v _ _ (by positivity : 0 < r / 8)]
    have hpow : (r / 8) ^ (n - 1) = (1 / 8) ^ (n - 1) * r ^ (n - 1) := by
      rw [show r / 8 = (1 / 8) * r by ring, mul_pow]
    rw [hpow, show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg, hAB,
      ENNReal.ofReal_mul (by positivity : 0 ≤ (1 / 4 : ℝ)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (1 / 8 : ℝ) ^ (n - 1))]
    apply le_of_eq
    dsimp only [B]
    ac_rfl
  · intro r hr
    rw [capMeasure]
    change A * volume _ ≤ _
    refine (mul_le_mul_right (measure_mono (capCone_upper v r)) A).trans ?_
    rw [cylinderVolume v _ _ hr, show (1 : ℝ) - -1 = 2 by norm_num]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg, hAB]
    apply le_of_eq
    dsimp only [B]
    ac_rfl

/-- Uniform power bounds for the probability of a chord ball, including (n=1). -/
theorem cap_bounds (n : ℕ) (hn : 0 < n) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ (v : Sph n) r, 0 < r → r ≤ 1 →
        ENNReal.ofReal (c * r ^ (n - 1)) ≤ sphUnif n (ball v r)) ∧
      (∀ (v : Sph n) r, 0 < r → sphUnif n (ball v r) ≤ ENNReal.ofReal (C * r ^ (n - 1))) := by
  let v : Sph n := ⟨EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ), by simp⟩
  obtain ⟨c, C, hc, hC, hl, hu⟩ := cap_bounds_at hn v
  refine ⟨c, C, hc, hC, ?_, ?_⟩
  · intro w r hr hr₁
    rw [cap_measure_eq w v]
    exact hl r hr hr₁
  · intro w r hr
    rw [cap_measure_eq w v]
    exact hu r hr

end SigmaModel.Bg.SpherePolar
