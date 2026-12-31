module

public import SigmaModel.Proofs.Range.BondDerivatives.SpatialMoments

/-! Error estimates in the differentiated bond pairings, P2:L6427–6433. -/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SigmaModel.BondDerivatives

open Bg

variable {R n : ℕ} [NeZero R]
local notation "State" => Config (Site R R) n

theorem linear_pairing_error (hn : 0 < n) (β : ℝ) (hβ : 0 < β)
    (μ : Measure State) [IsProbabilityMeasure μ] (hμ : μ = torusLaw β R R n)
    (f : Site R R → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ x : Site R R, ∀ i : Fin 2,
      eLpNorm (chord (n := n) β x (x + step R R i)) 8 μ ≤ ENNReal.ofReal M)
    (hf : ∑ x, |f x| ≤ 2) :
    |(∫ q, ⟪relaxBondV β (relaxBondG R) q, relaxBondV β
        (fun x => 4 * (f x - relaxBondAverage f x)) q⟫_ℝ ∂μ) -
      ((n : ℝ) - 1) * ∑ x, relaxBondG R x * f x| ≤
      M * (2 * ((n : ℝ) + 1 + 2 * M ^ 2)) / √β := by
  let g := relaxBondV (n := n) β (relaxBondG R)
  let u := relaxBondV (n := n) β (fun x => 4 * (f x - relaxBondAverage f x))
  let J := fun q : State => √β • ∑ x, f x • radialCorrection β q x
  have hJ : Continuous J := by unfold J radialCorrection; fun_prop
  have hg : Continuous g := continuous_bondV β _
  have hu : Continuous u := continuous_bondV β _
  have hh := linear_pairing hn β hβ μ hμ f (relaxBondG R)
  change (∫ q, ⟪g q, u q + J q⟫_ℝ ∂μ) = _ at hh
  simp_rw [inner_add_right] at hh
  rw [integral_add ((hg.inner hu).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ((hg.inner hJ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))] at hh
  have he : (∫ q, ⟪g q, u q⟫_ℝ ∂μ) - ((n : ℝ) - 1) * ∑ x, relaxBondG R x * f x =
      -(∫ q, ⟪g q, J q⟫_ℝ ∂μ) := by linarith
  change |(∫ q, ⟪g q, u q⟫_ℝ ∂μ) - _| ≤ _
  rw [he, abs_neg]
  have hgm : eLpNorm g 4 μ ≤ ENNReal.ofReal M :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (4 : ℝ≥0∞) ≤ 8)).trans
      (bondG_moment μ β hm)
  have hJm := driftError_bound μ β hβ hM hm f hf
  have h := integral_inner_four_le μ hM (by positivity)
    (hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hJ.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hgm hJm
  exact h.trans_eq (by ring)

/-- The normal component of the scaled bond at either endpoint. -/
theorem endpoint_inner_bound (β : ℝ) (hβ : 0 < β)
    (q : State) (x : Site R R) (hx : relaxBondG R x ≠ 0) :
    |⟪relaxBondV β (relaxBondG R) q, (q x : Amb n)⟫_ℝ| ≤
      ‖relaxBondV β (relaxBondG R) q‖ ^ 2 / (2 * √β) := by
  let b := step R R 0
  let e := b + step R R 1
  have hxe : x = b ∨ x = e := by
    by_contra h
    push Not at h
    apply hx
    simp [relaxBondG, relaxBondF, sub_eq_iff_eq_add, b, h.1,
      show x ≠ step R R 1 + b from by simpa [add_comm] using h.2]
  have hv : relaxBondV β (relaxBondG R) q = √β • ((q b : Amb n) - (q e : Amb n)) :=
    bondV_translate β b q
  have hnorm := norm_sub_sq_real (q b : Amb n) (q e : Amb n)
  rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere] at hnorm
  have hinner : 0 ≤ 1 - ⟪(q b : Amb n), (q e : Amb n)⟫_ℝ := by
    nlinarith [sq_nonneg ‖(q b : Amb n) - (q e : Amb n)‖]
  have hs := Real.sqrt_pos.2 hβ
  rw [hv, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow, Real.sq_sqrt hβ.le]
  rcases hxe with rfl | rfl
  · rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere]
    rw [real_inner_comm (q b : Amb n) (q e : Amb n), one_pow, abs_mul, abs_of_pos hs,
      abs_of_nonneg hinner]
    apply le_of_eq
    field_simp
    nlinarith [Real.sq_sqrt hβ.le]
  · rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere, one_pow, abs_mul, abs_of_pos hs,
      abs_of_nonpos (by linarith : ⟪(q b : Amb n), (q e : Amb n)⟫_ℝ - 1 ≤ 0)]
    apply le_of_eq
    field_simp
    nlinarith [Real.sq_sqrt hβ.le]

theorem normal_pairing_bound (μ : Measure State) [IsProbabilityMeasure μ] (β : ℝ)
    (hβ : 0 < β) (f : Site R R → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hg : eLpNorm (relaxBondV (n := n) β (relaxBondG R)) 8 μ ≤ ENNReal.ofReal M)
    (hf : eLpNorm (relaxBondV (n := n) β f) 4 μ ≤ ENNReal.ofReal M)
    (x : Site R R) (hx : relaxBondG R x ≠ 0) :
    |∫ q, ⟪relaxBondV β (relaxBondG R) q, (q x : Amb n)⟫_ℝ *
      ⟪(q x : Amb n), relaxBondV β f q⟫_ℝ ∂μ| ≤ M ^ 3 / (2 * √β) := by
  let g := relaxBondV (n := n) β (relaxBondG R)
  let v := relaxBondV (n := n) β f
  let N := fun q : State => ⟪g q, (q x : Amb n)⟫_ℝ
  let P := fun q : State => ⟪(q x : Amb n), v q⟫_ℝ
  have hgcont : Continuous g := continuous_bondV β _
  have hvcont : Continuous v := continuous_bondV β _
  have hq : Continuous (fun q : State => (q x : Amb n)) := by fun_prop
  have hN : Continuous N := hgcont.inner hq
  have hP : Continuous P := hq.inner hvcont
  have hs : 0 < 2 * √β := by positivity
  have hNbound : eLpNorm N 4 μ ≤ ENNReal.ofReal (M ^ 2 / (2 * √β)) := by
    have h := eLpNorm_mono (μ := μ) (p := 4) hN.aestronglyMeasurable
      (g := fun q => (2 * √β)⁻¹ * ‖g q‖ ^ 2) (fun q => by
        change |N q| ≤ |(2 * √β)⁻¹ * ‖g q‖ ^ 2|
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hs.le),
          abs_of_nonneg (sq_nonneg ‖g q‖), ← div_eq_inv_mul]
        exact endpoint_inner_bound β hβ q x hx)
    change eLpNorm N 4 μ ≤ _ at ⊢
    refine h.trans ?_
    change eLpNorm ((2 * √β)⁻¹ • (fun q => ‖g q‖ ^ 2)) 4 μ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr hs.le)]
    have he := eLpNorm_norm_rpow (μ := μ) (p := 4) g hgcont.aestronglyMeasurable
      (by norm_num : (0 : ℝ) < 2)
    norm_num at he
    rw [he, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hs.le)]
    exact mul_le_mul' le_rfl ((pow_le_pow_left' hg 2).trans_eq (by rw [ENNReal.ofReal_pow hM]))
  have hPbound : eLpNorm P 4 μ ≤ ENNReal.ofReal M := by
    refine (eLpNorm_mono hP.aestronglyMeasurable (g := v) fun q => ?_).trans hf
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_eq_of_mem_sphere, one_mul])
  have h := integral_inner_four_le μ (by positivity : 0 ≤ M ^ 2 / (2 * √β)) hM
    (hN.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hP.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hNbound hPbound
  have he : (fun q => ⟪N q, P q⟫_ℝ) = fun q => N q * P q := by
    funext q
    rw [Real.inner_apply, mul_comm]
  rw [he] at h
  exact h.trans_eq (by ring)

theorem quadratic_pairing_error (hn : 0 < n) (β : ℝ) (hβ : 0 < β)
    (μ : Measure State) [IsProbabilityMeasure μ] (hμ : μ = torusLaw β R R n)
    (hG : Spectrum.IsClosedGraph (gradGraph μ)) (f : Site R R → ℝ)
    (h : FunL2 μ) (hh : Spectrum.IsGenerator (gradGraph μ) (relaxBondW μ β (relaxBondG R)) h)
    {M : ℝ} (hM : 0 ≤ M)
    (hg : eLpNorm (relaxBondV (n := n) β (relaxBondG R)) 8 μ ≤ ENNReal.ofReal M)
    (hf : eLpNorm (relaxBondV (n := n) β f) 4 μ ≤ ENNReal.ofReal M)
    (hf1 : ∑ x, |f x| ≤ 2) :
    |(⟪h, relaxBondW μ β f⟫_ℂ).re / β -
      4 * (∑ x, relaxBondG R x * f x) *
        (∫ q, ⟪relaxBondV β (relaxBondG R) q, relaxBondV β f q⟫_ℝ ∂μ)| ≤
      4 * M ^ 3 / √β := by
  let g := relaxBondG R
  let U := relaxBondV (n := n) β g
  let V := relaxBondV (n := n) β f
  let N (x : Site R R) := fun q : State => ⟪U q, (q x : Amb n)⟫_ℝ *
    ⟪(q x : Amb n), V q⟫_ℝ
  have hN (x : Site R R) : Continuous (N x) := by
    unfold N U V relaxBondV
    fun_prop
  have hUV : Continuous (fun q => ⟪U q, V q⟫_ℝ) :=
    (continuous_bondV β g).inner (continuous_bondV β f)
  have hp := quadratic_pairing hn β hβ μ hμ hG f g h hh
  have he (q : State) : (∑ x, g x * f x *
      ⟪U q, spinProj (q x : Amb n) (V q)⟫_ℝ) =
      (∑ x, g x * f x) * ⟪U q, V q⟫_ℝ - ∑ x, g x * f x * N x q := by
    simp only [spinProj, inner_sub_right, real_inner_smul_right, mul_sub,
      Finset.sum_sub_distrib, Finset.sum_mul, N]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    ring
  change (⟪h, relaxBondW μ β f⟫_ℂ).re = 4 * β *
    (∫ q, ∑ x, g x * f x * ⟪U q, spinProj (q x : Amb n) (V q)⟫_ℝ ∂μ) at hp
  simp_rw [he] at hp
  have hi (x : Site R R) : Integrable (fun q => g x * f x * N x q) μ :=
    ((hN x).const_mul _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub ((hUV.const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_finsetSum _ (fun x _ => hi x)),
    integral_const_mul, integral_finsetSum _ (fun x _ => hi x)] at hp
  simp_rw [integral_const_mul] at hp
  change |(⟪h, relaxBondW μ β f⟫_ℂ).re / β -
      4 * (∑ x, g x * f x) * (∫ q, ⟪U q, V q⟫_ℝ ∂μ)| ≤ _
  have eq : (⟪h, relaxBondW μ β f⟫_ℂ).re / β -
      4 * (∑ x, g x * f x) * (∫ q, ⟪U q, V q⟫_ℝ ∂μ) =
      -(4 * ∑ x, g x * f x * (∫ q, N x q ∂μ)) := by
    rw [hp]
    field_simp
    ring
  rw [eq, abs_neg, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (4 : ℝ))]
  have hbound (x : Site R R) : |g x * f x * (∫ q, N x q ∂μ)| ≤
      |f x| * (M ^ 3 / (2 * √β)) := by
    by_cases hx : g x = 0
    · simp [hx]
      positivity
    have hgx : |g x| ≤ 1 := by
      unfold g relaxBondG relaxBondF
      split_ifs <;> norm_num
    have h := normal_pairing_bound μ β hβ f hM hg hf x hx
    rw [abs_mul, abs_mul]
    have h' := mul_le_mul (mul_le_mul_of_nonneg_right hgx (abs_nonneg (f x))) h
      (abs_nonneg _) (by positivity)
    simpa [N, U, V, g] using h'
  have hs : 0 ≤ M ^ 3 / (2 * √β) := by positivity
  calc
    _ ≤ 4 * ∑ x, |g x * f x * (∫ q, N x q ∂μ)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ 4 * ∑ x, |f x| * (M ^ 3 / (2 * √β)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hbound x) (by norm_num)
    _ ≤ 4 * (2 * (M ^ 3 / (2 * √β))) := by
      rw [← Finset.sum_mul]
      gcongr
    _ = _ := by ring


end SigmaModel.BondDerivatives
