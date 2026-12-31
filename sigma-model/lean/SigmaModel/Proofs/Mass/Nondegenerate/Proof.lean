module

public import SigmaModel.Statements.Mass.Angles
public import SigmaModel.Proofs.Mass.Nondegenerate.Bounds

/-! MassAngleNondegenerate (L6348–L6359).
The open score input is e.mass.tests, first bound (L6304–L6305). The numerator
test uses L6349 and its fourth-moment normalization uses the chord bound L6251.
-/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SigmaModel

namespace MassNondegenerate

open FormCalc

noncomputable section

variable {n R ℓ : ℕ} [NeZero R]

/-- The smoothness, equivariance and moment data at the two cells of the angle. -/
private structure DirectionData (μ : Measure (Config (Site R R) n))
    (y : (MobOffset ℓ → Amb n) → Amb n) (o o' : Site R R) (D E J : ℝ) : Prop where
  smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) y
  equivariant : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) q,
    y (ambient (rotConfig g q)) = g (y (ambient q))
  unit : ∀ q : Config (MobOffset ℓ) n, ‖y (ambient q)‖ ≤ 1
  length : ∀ s ∈ ({o,o'} : Finset (Site R R)),
    eLpNorm (fun q => 1 - ‖directionRead y s (ambient q)‖) 4 μ ≤ ENNReal.ofReal D
  chord : eLpNorm (fun q => directionRead y o (ambient q) -
    directionRead y o' (ambient q)) 4 μ ≤ ENNReal.ofReal E
  jacobian : ∀ s ∈ ({o,o'} : Finset (Site R R)),
    eLpNorm (fun q => Real.sqrt (∑ i : Fin n, ∑ d : MobOffset ℓ × Fin n,
      (mobJacobian y (mobCellSpins s q) i d) ^ 2)) 4 μ ≤ ENNReal.ofReal J

private theorem DirectionData.length_mean {μ : Measure (Config (Site R R) n)}
    [IsProbabilityMeasure μ] {y : (MobOffset ℓ → Amb n) → Amb n} {o o' : Site R R}
    {D E J : ℝ} (hd : DirectionData μ y o o' D E J) (hD : 0 ≤ D)
    (s : Site R R) (hs : s ∈ ({o,o'} : Finset (Site R R))) :
    ∫ q, 1 - ‖directionRead y s (ambient q)‖ ∂μ ≤ D := by
  have hf : Continuous (fun q : Config (Site R R) n => 1 - ‖directionRead y s (ambient q)‖) :=
    continuous_const.sub (((directionRead_smooth hd.smooth s).continuous.comp
      (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x))).norm)
  have hnorm : eLpNorm (fun q => 1 - ‖directionRead y s (ambient q)‖)
      (1 : ℝ≥0∞) μ ≤ ENNReal.ofReal D :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans (hd.length s hs)
  have h := integral_pow_norm_le (μ := μ) hf (m := 1) (by decide) hD
    (by simpa only [Nat.cast_one] using hnorm)
  simp only [pow_one, Real.norm_eq_abs] at h
  have hnon (q : Config (Site R R) n) : 0 ≤ 1 - ‖directionRead y s (ambient q)‖ := by
    rw [directionRead_spin]
    exact sub_nonneg.mpr (hd.unit _)
  simpa only [abs_of_nonneg (hnon _)] using h

private theorem DirectionData.chord_moments {μ : Measure (Config (Site R R) n)}
    [IsProbabilityMeasure μ] {y : (MobOffset ℓ → Amb n) → Amb n} {o o' : Site R R}
    {D E J : ℝ} (hd : DirectionData μ y o o' D E J) (hE : 0 ≤ E) :
    (∫ q, ‖directionRead y o (ambient q) - directionRead y o' (ambient q)‖ ^ 2 ∂μ)
      ≤ E ^ 2 ∧
    (∫ q, ‖directionRead y o (ambient q) - directionRead y o' (ambient q)‖ ^ 4 ∂μ)
      ≤ E ^ 4 := by
  have hq : Continuous (ambient : Config (Site R R) n → Site R R → Amb n) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have hf := ((directionRead_smooth hd.smooth o).continuous.comp hq).sub
    ((directionRead_smooth hd.smooth o').continuous.comp hq)
  exact ⟨integral_pow_norm_le hf (m := 2) (by decide) hE
    ((eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (2 : ℝ≥0∞) ≤ 4)).trans hd.chord),
    integral_pow_norm_le hf (m := 4) (by decide) hE hd.chord⟩

private theorem score_numerator {β b K : ℝ} {h M : ℕ}
    (hℓ : 0 < ℓ) (hM : 64 * ℓ ≤ M) (hR : 4 * (M + 2) ≤ R)
    (hβ : 0 < β) (hb : 0 < b) (hh : 0 < h) (hK : 0 < K)
    {y : (MobOffset ℓ → Amb n) → Amb n} (o : Site R R) {D E J : ℝ} (hJ : 0 ≤ J)
    (hd : DirectionData (torusLaw β R R n) y o (o + ((M : ZMod R), 0)) D E J)
    (hs : MassRotationEstimate n R β ℓ M (fun f d =>
      K * Real.sqrt (b / h) * (f + (ℓ : ℝ) / Real.sqrt β * d)))
    (hn : 3 ≤ n) {a : Fin n × Fin n} (ha : a ∈ planes n) :
    |∫ q, ⟪generator a (generator a (directionRead y o (ambient q))),
      directionRead y (o + ((M : ZMod R), 0)) (ambient q)⟫_ℝ ∂torusLaw β R R n| ≤
      K * Real.sqrt (b / h) *
        (Real.sqrt (∫ q, (angleNumerator y o (o + ((M : ZMod R), 0)) a (ambient q)) ^ 2
          ∂torusLaw β R R n) + (ℓ : ℝ) / Real.sqrt β * (4 * J)) := by
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  let o' : Site R R := o + ((M : ZMod R), 0)
  let F := angleNumerator y o o' a
  let hF := angleNumerator_smooth hd.smooth o o' a
  let V := scalarTrial (μ := μ) F hF
  obtain ⟨_, hscore⟩ := hs o a ha (fun _ => 1) measurable_const
    (fun _ => by norm_num) (fun _ _ _ => rfl) V
  have hAE := scalarTrial_action (μ := μ) F hF o ℓ M (planeGen a.1 a.2) (fun v => by
    rw [← generator_apply_matrix ha]
    have h := generator_skew ha v v
    linarith [real_inner_comm v (generator a v)])
  have hderiv := angleNumerator_rotation (hd.smooth.differentiable (by simp))
    hd.equivariant hℓ hM hR o ha
  have heq : (∫ q, 1 * massRotationAction o ℓ M (planeGen a.1 a.2) V.val.snd q ∂μ) =
      ∫ q, ⟪generator a (generator a (directionRead y o (ambient q))),
        directionRead y o' (ambient q)⟫_ℝ ∂μ := by
    apply integral_congr_ae
    filter_upwards [hAE] with q hq
    rw [one_mul]
    exact hq.trans (hderiv q)
  change |∫ q, 1 * massRotationAction o ℓ M (planeGen a.1 a.2) V.val.snd q ∂μ| ≤ _
    at hscore
  rw [heq] at hscore
  have hnorm : ‖V.val.fst‖ = Real.sqrt (∫ q, F (ambient q) ^ 2 ∂μ) := by
    rw [← (scalarTrial_norms (μ := μ) F hF).1, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hgrad := trial_gradient_bound hd.smooth hd.unit (show ℓ ≤ R by omega) o o' ha hJ
    (fun s hs => (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (2 : ℝ≥0∞) ≤ 4)).trans
      (hd.jacobian s hs))
  rw [hnorm] at hscore
  have ht : (0 : ℝ) ≤ (ℓ : ℝ) / Real.sqrt β := by positivity
  have hgrad' : ‖V.val.snd‖ ≤ 4 * J := hgrad
  exact hscore.trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hgrad' ht)) (by positivity))

private theorem scale_cancellation {β b C : ℝ} {h ℓ : ℕ}
    (hβ : 0 < β) (hb : 0 < b) (hh : 0 < h) (hℓ : 0 < ℓ) :
    Real.sqrt (b / h) * ((ℓ : ℝ) / Real.sqrt β * (4 * (C / (ℓ * Real.sqrt (b / β))))) =
      4 * C / Real.sqrt h := by
  rw [Real.sqrt_div hb.le, Real.sqrt_div hb.le]
  have h₁ := Real.sqrt_pos.mpr hb
  have h₂ := Real.sqrt_pos.mpr hβ
  have h₃ := Real.sqrt_pos.mpr (show (0 : ℝ) < h by exact_mod_cast hh)
  have h₄ : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  field_simp

private theorem scaled_fourth {b C : ℝ} {h : ℕ} (hb : 0 < b) (hh : 1 ≤ h) :
    Real.sqrt (b / h) ^ 4 * (C * Real.sqrt ((1 + h) / b)) ^ 4 ≤ 4 * C ^ 4 := by
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h₁ : Real.sqrt (b / h) ^ 2 = b / h := Real.sq_sqrt (by positivity)
  have h₂ : Real.sqrt ((1 + (h : ℝ)) / b) ^ 2 = (1 + h) / b :=
    Real.sq_sqrt (by positivity)
  have hh' : (b / (h : ℝ)) * ((1 + h) / b) ≤ 2 := by
    field_simp
    linarith
  have hs := (sq_le_sq₀ (by positivity : 0 ≤ b / (h : ℝ) * ((1 + h) / b))
    (by norm_num : (0 : ℝ) ≤ 2)).mpr hh'
  rw [show Real.sqrt (b / h) ^ 4 = (Real.sqrt (b / h) ^ 2) ^ 2 by ring, h₁, mul_pow,
    show Real.sqrt ((1 + (h : ℝ)) / b) ^ 4 =
      (Real.sqrt ((1 + (h : ℝ)) / b) ^ 2) ^ 2 by ring, h₂]
  nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ C ^ 4 by positivity)]

private theorem normalized_lower {μ : Measure (Config (Site R R) n)} [IsProbabilityMeasure μ]
    {u v : Config (Site R R) n → Amb n} (hu : Continuous u) (hv : Continuous v)
    (hu₁ : ∀ q, ‖u q‖ ≤ 1) {α ε Q : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) (hQ : 0 < Q)
    {a : Fin n × Fin n} (ha : a ∈ planes n)
    (hraw : ε ^ 2 ≤ α ^ 2 * (∫ q, ⟪generator a (u q),v q⟫_ℝ ^ 2 ∂μ))
    (hfourth : (∫ q, massChord α (u q) (v q) ^ 4 ∂μ) ≤ Q) :
    ε ^ 4 / (4 * Q) ≤ ∫ q, ∑ p ∈ planes n,
      massAngleWeight α (planeGen p.1 p.2) (u q) (v q) ^ 2 ∂μ := by
  let P (q : Config (Site R R) n) := massAngleWeight α (planeGen a.1 a.2) (u q) (v q)
  have hp := weight_compare (μ := μ) hu hv hu₁ ha hα
  have hprod : ε ^ 2 ≤ 2 * Real.sqrt (∫ q, P q ^ 2 ∂μ) * Real.sqrt Q := by
    refine hraw.trans (hp.trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfourth) (by positivity)
  have hsq := (sq_le_sq₀ (by positivity : 0 ≤ ε ^ 2) (by positivity :
    0 ≤ 2 * Real.sqrt (∫ q, P q ^ 2 ∂μ) * Real.sqrt Q)).mpr hprod
  rw [mul_pow, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt hQ.le] at hsq
  have hP : ε ^ 4 / (4 * Q) ≤ ∫ q, P q ^ 2 ∂μ :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hcont (p : Fin n × Fin n) :
      Continuous (fun q => massAngleWeight α (planeGen p.1 p.2) (u q) (v q)) := by
    have hmat : Continuous (Matrix.toEuclideanLin (planeGen p.1 p.2) :
        Amb n → Amb n) := LinearMap.continuous_of_finiteDimensional
          (Matrix.toEuclideanLin (planeGen p.1 p.2) : Amb n →ₗ[ℝ] Amb n)
    unfold massAngleWeight massChord
    exact (continuous_const.mul ((hmat.comp hu).inner hv)).div
      (by fun_prop) (fun q => (Real.sqrt_pos.mpr (by positivity)).ne')
  refine hP.trans (integral_mono
    ((hcont a).pow 2 |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((continuous_finsetSum _ fun p _ => (hcont p).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ?_)
  intro q
  exact Finset.single_le_sum (fun p _ => sq_nonneg
    (massAngleWeight α (planeGen p.1 p.2) (u q) (v q))) ha

private theorem lower_at {β b C K ε : ℝ} {h M : ℕ}
    (hn : 3 ≤ n) (hℓ : 0 < ℓ) (hM : 64 * ℓ ≤ M) (hR : 4 * (M + 2) ≤ R)
    (hβ : 0 < β) (hb : 0 < b) (hC : 0 < C) (hK : 0 < K) (hε : 0 < ε)
    (hh : 1 ≤ h) (hbig : 4 * C + C ^ 2 * (1 + h) ≤ b)
    (hsmall : 4 * C / Real.sqrt h ≤ ε)
    (hεK : 2 * K * ε = 1 / ((planes n).card + 1 : ℝ))
    {y : (MobOffset ℓ → Amb n) → Amb n} (o : Site R R)
    (hd : DirectionData (torusLaw β R R n) y o (o + ((M : ZMod R), 0))
      (C / b) (C * Real.sqrt ((1 + h) / b)) (C / (ℓ * Real.sqrt (b / β))))
    (hs : MassRotationEstimate n R β ℓ M (fun f d =>
      K * Real.sqrt (b / h) * (f + (ℓ : ℝ) / Real.sqrt β * d))) :
    ε ^ 4 / (4 * (2 + 8 * C ^ 4)) ≤
      ∫ q, ∑ a ∈ planes n,
        massAngleWeight (Real.sqrt (b / h)) (planeGen a.1 a.2)
          (directionRead y o (ambient q))
          (directionRead y (o + ((M : ZMod R), 0)) (ambient q)) ^ 2
        ∂torusLaw β R R n := by
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  let α := Real.sqrt (b / h)
  let o' : Site R R := o + ((M : ZMod R), 0)
  let u (q : Config (Site R R) n) := directionRead y o (ambient q)
  let v (q : Config (Site R R) n) := directionRead y o' (ambient q)
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hhr' : (0 : ℝ) < h := by linarith
  have hq : Continuous (ambient : Config (Site R R) n → Site R R → Amb n) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have hu : Continuous u := (directionRead_smooth hd.smooth o).continuous.comp hq
  have hv : Continuous v := (directionRead_smooth hd.smooth o').continuous.comp hq
  obtain ⟨hc₂, hc₄⟩ := hd.chord_moments (by positivity)
  have hlen₁ := hd.length_mean (by positivity) o (by simp)
  have hlen₂ := hd.length_mean (by positivity) o' (by simp [o'])
  have hmean := inner_mean_lower hu hv hlen₁ hlen₂ hc₂
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hmean
  have hmean' : 1 / 2 ≤ ∫ q, ⟪u q,v q⟫_ℝ ∂μ := by
    have haux : 2 * (C / b) + C ^ 2 * ((1 + (h : ℝ)) / b) / 2 ≤ 1 / 2 := by
      field_simp
      linarith
    linarith
  obtain ⟨a, ha, hplane⟩ := select_plane hn hu hv hmean'
  have hscore := score_numerator hℓ hM hR hβ hb (by omega : 0 < h) hK o
    (by positivity) hd hs hn ha
  let W : ℝ := Real.sqrt (∫ q, ⟪generator a (u q),v q⟫_ℝ ^ 2 ∂μ)
  have hWeq : Real.sqrt (∫ q, angleNumerator y o o' a (ambient q) ^ 2 ∂μ) = W := by
    dsimp only [W, u, v]
    congr 1
    apply integral_congr_ae
    filter_upwards with q
    rw [angleNumerator_apply]
  have hscore' : 2 * K * ε ≤
      K * α * (W + (ℓ : ℝ) / Real.sqrt β * (4 * (C / (ℓ * Real.sqrt (b / β))))) := by
    rw [hεK]
    change |∫ q, ⟪generator a (generator a (u q)), v q⟫_ℝ ∂μ| ≤
      K * α * (Real.sqrt (∫ q, angleNumerator y o o' a (ambient q) ^ 2 ∂μ) +
        (ℓ : ℝ) / Real.sqrt β * (4 * (C / (ℓ * Real.sqrt (b / β))))) at hscore
    rw [hWeq] at hscore
    exact hplane.trans hscore
  have hα : 0 < α := Real.sqrt_pos.mpr (div_pos hb hhr')
  have hcancel := scale_cancellation (C := C) hβ hb (by omega : 0 < h) hℓ
  have hW : ε ≤ α * W := by
    have h := le_of_mul_le_mul_left (show K * (2 * ε) ≤
      K * (α * W + α * ((ℓ : ℝ) / Real.sqrt β *
        (4 * (C / (ℓ * Real.sqrt (b / β)))))) from by
      nlinarith only [hscore']) hK
    change α * ((ℓ : ℝ) / Real.sqrt β * (4 * (C / (ℓ * Real.sqrt (b / β))))) = _ at hcancel
    rw [hcancel] at h
    linarith
  have hWsq : ε ^ 2 ≤ α ^ 2 * (∫ q, ⟪generator a (u q),v q⟫_ℝ ^ 2 ∂μ) := by
    have hh := (sq_le_sq₀ hε.le (by positivity : 0 ≤ α * W)).mpr hW
    rw [mul_pow, show W ^ 2 = ∫ q, ⟪generator a (u q),v q⟫_ℝ ^ 2 ∂μ from
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hh
    exact hh
  have hF₄ := chord_fourth_le (μ := μ) hu hv α
  have hαE := scaled_fourth (C := C) hb hh
  change α ^ 4 * (C * Real.sqrt ((1 + h) / b)) ^ 4 ≤ _ at hαE
  have hF₄' : (∫ q, massChord α (u q) (v q) ^ 4 ∂μ) ≤ 2 + 8 * C ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_left hc₄ (show 0 ≤ α ^ 4 by positivity)
    nlinarith
  exact normalized_lower hu hv (fun q => by
    dsimp [u]
    rw [directionRead_spin]
    exact hd.unit _) hα.le hε (by positivity) ha hWsq hF₄'

private theorem height_threshold {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ h₀ : ℕ, 6 ≤ h₀ ∧ ∀ h ≥ h₀, 4 * C / Real.sqrt h ≤ ε := by
  obtain ⟨r, hr⟩ := exists_nat_ge ((4 * C / ε) ^ 2)
  refine ⟨max 6 r, le_max_left _ _, ?_⟩
  intro h hh
  have hpos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hs : (4 * C / ε) ^ 2 ≤ (h : ℝ) :=
    hr.trans (by exact_mod_cast (le_trans (le_max_right _ _) hh))
  have hroot := (Real.le_sqrt (by positivity : 0 ≤ 4 * C / ε) hpos.le).mpr hs
  have he := (div_le_iff₀ hε).mp hroot
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hpos)).mpr (by linarith)

private theorem assemble (score : MassTestScoreBound.Stmt) : MassAngleNondegenerate.Stmt := by
  intro n L _ hn hL _ H mStar ρ smoothing a C₀ hH hm ha hC₀ hdirs hcost
  obtain ⟨C, hC, hdir⟩ := hdirs 4 (by norm_num)
  obtain ⟨K₀, Bcost, hK₀, hBc, htrace⟩ := hcost 2 (by norm_num)
  obtain ⟨K, hK, hscore⟩ := score n L hn hL K₀ hK₀
  let ε : ℝ := 1 / ((planes n).card + 1 : ℝ) / (2 * K)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεK : 2 * K * ε = 1 / ((planes n).card + 1 : ℝ) := by
    dsimp [ε]
    field_simp
  obtain ⟨h₀, hh₀, hsmall⟩ := height_threshold hC hε
  refine ⟨ε ^ 4 / (4 * (2 + 8 * C ^ 4)), by positivity, h₀, by omega, ?_⟩
  intro h hh
  have hh1 : 1 ≤ h := by omega
  obtain ⟨Bdir, hBd, hlocal⟩ := hdir h hh1
  obtain ⟨T, hT, hsize⟩ := box_threshold hn hL ha h
  let B₀ := 1 + Bdir + Bcost + T + (4 * C + C ^ 2 * (1 + h))
  have hnon : 0 ≤ 4 * C + C ^ 2 * (1 + (h : ℝ)) := by positivity
  refine ⟨B₀, by dsimp [B₀]; linarith, ?_⟩
  intro β B j R _ hg hb hR o
  have hβ : 0 < β := by linarith [hg.1]
  have hb1 : 1 ≤ B j := by dsimp [B₀] at hb; linarith
  have hbpos : 0 < B j := by linarith
  have hBbig : 4 * C + C ^ 2 * (1 + (h : ℝ)) ≤ B j := by
    dsimp [B₀] at hb
    linarith
  have hT' : T ≤ B j := by dsimp [B₀] at hb; linarith
  have hBc' : Bcost ≤ B j := by dsimp [B₀] at hb; linarith
  have hBd' : Bdir ≤ B j := by dsimp [B₀] at hb; linarith
  have hsize' := hsize (hg.2.2 j hg.2.1) hT' hR.2.1
  have hpow : 64 ≤ L ^ h := calc
    64 = 2 ^ 6 := by norm_num
    _ ≤ L ^ 6 := Nat.pow_le_pow_left hL _
    _ ≤ L ^ h := Nat.pow_le_pow_right (by omega) (by omega)
  let ℓ := L ^ j
  let M := L ^ h * ℓ
  have hℓ : 0 < ℓ := pow_pos (by omega) _
  have hM : 64 * ℓ ≤ M := Nat.mul_le_mul_right _ hpow
  let y : (MobOffset ℓ → Amb n) → Amb n := mobDirection (L := L) ρ smoothing B j
  let o' : Site R R := o + ((M : ZMod R), 0)
  obtain ⟨hy, he, hu, hlocal'⟩ := hlocal β B j R hg hBd' hR
  have hd : DirectionData (torusLaw β R R n) y o o' (C / B j)
      (C * Real.sqrt ((1 + h) / B j)) (C / (ℓ * Real.sqrt (B j / β))) := by
    refine ⟨hy, he, hu, ?_, ?_, ?_⟩
    · intro s _
      simp only [directionRead_spin]
      simpa only [ENNReal.ofReal_ofNat] using (hlocal' s).1
    · simp only [directionRead_spin]
      have hshift := (hlocal' o).2.2 h le_rfl (L ^ h : ℕ) 0 (by simp; omega)
      simpa [o', M, ℓ, y, ENNReal.ofReal_ofNat, Nat.cast_mul] using hshift
    · intro s _
      simpa only [ENNReal.ofReal_ofNat] using (hlocal' s).2.1
  have hs := hscore β B j h R hβ hb1 hh1 hpow hsize'
    (htrace β B j R hg hBc' hR)
  have hs' : MassRotationEstimate n R β ℓ M (fun f d =>
      K * Real.sqrt (B j / h) * (f + (ℓ : ℝ) / Real.sqrt β * d)) := by
    simpa only [ℓ, M, Nat.cast_pow] using hs
  have hlo := lower_at hn hℓ hM hsize' hβ hbpos hC hK hε hh1 hBbig
    (hsmall h hh) hεK o hd hs'
  dsimp only
  simpa only [directionRead_spin, massAngleLong, M, ℓ, y] using hlo

end

end MassNondegenerate

/-- Relative-angle nondegeneracy, given the first score estimate of e.mass.tests. -/
theorem MassAngleNondegenerate.proof_of (h : MassTestScoreBound.Stmt) :
    MassAngleNondegenerate.Stmt := MassNondegenerate.assemble h

end SigmaModel

