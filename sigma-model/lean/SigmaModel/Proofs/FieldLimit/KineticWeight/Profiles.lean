module

public import SigmaModel.Proofs.FieldLimit.KineticWeight.Cells
public import SigmaModel.Proofs.FieldLimit.Weights.Localization
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Planar Laplacian and localization estimates for FieldKineticWeight, L8067–L8076. -/

public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace SigmaModel.FieldKineticWeight

/-- The positive Laplacian is the negative trace of the second derivative. -/
theorem lap_eq (f : E2 → ℝ) (x : E2) :
    fieldLap f x = -∑ i : Fin 2,
      iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
  unfold fieldLap
  rw [InnerProductSpace.laplacianWithin_univ,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp [EuclideanSpace.basisFun_apply]

theorem abs_lap_le (f : E2 → ℝ) (x : E2) :
    |fieldLap f x| ≤ 2 * ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [lap_eq, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin 2, ‖iteratedFDeriv ℝ 2 f x‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Real.norm_eq_abs]
      refine ((iteratedFDeriv ℝ 2 f x).le_opNorm _).trans ?_
      simp [Fin.prod_univ_two]
    _ = _ := by simp

theorem continuous_lap {f : E2 → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fieldLap f) := by
  simp_rw [show fieldLap f = fun x => -∑ i : Fin 2,
    iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] from
    funext (lap_eq f)]
  exact (continuous_finsetSum _ fun i _ =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E2) ℝ _).continuous.comp
      (hf.continuous_iteratedFDeriv (by simp))).neg

theorem lap_integral_zero {f : E2 → ℝ} (hf : ContDiff ℝ 2 f)
    (h₁ : ∃ A : ℝ, ∀ x, (1 + ‖x‖) ^ 8 * ‖fderiv ℝ f x‖ ≤ A)
    (h₂ : ∃ A : ℝ, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ 2 f x‖ ≤ A) :
    Integrable (fieldLap f) ∧ (∫ x, fieldLap f x) = 0 := by
  obtain ⟨A, hA⟩ := h₁
  obtain ⟨B, hB⟩ := h₂
  have hcoord (i : Fin 2) :
      Integrable (fun x => iteratedFDeriv ℝ 2 f x
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]) ∧
      (∫ x, iteratedFDeriv ℝ 2 f x
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]) = 0 := by
    let u : E2 := EuclideanSpace.single i 1
    have hu : ‖u‖ = 1 := by simp [u]
    let g : E2 → ℝ := fun x => fderiv ℝ f x u
    let q : E2 → ℝ := fun x => iteratedFDeriv ℝ 2 f x ![u,u]
    have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
    have hg : ContDiff ℝ 1 g :=
      (ContinuousLinearMap.apply ℝ ℝ u).contDiff.comp hfd
    have hq : q = fun x => fderiv ℝ g x u := by
      ext x
      change iteratedFDeriv ℝ 2 f x ![u,u] = _
      rw [iteratedFDeriv_two_apply]
      have h := ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x
        (hfd.differentiable (by norm_num) x).hasFDerivAt).fderiv
      change _ = fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ u) ∘ fderiv ℝ f) x u
      rw [h]
      simp
    have hgi := (fieldDecay_integral_bound hg.continuous (A := A) (fun x => by
      apply le_trans _ (hA x)
      gcongr
      simpa [g, hu] using (fderiv ℝ f x).le_opNorm u)).1
    have hqi := (fieldDecay_integral_bound (g := q)
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E2) ℝ _).continuous.comp
        (hf.continuous_iteratedFDeriv (by simp))) (A := B) (fun x => by
      apply le_trans _ (hB x)
      gcongr
      simpa [q, Fin.prod_univ_two, hu] using (iteratedFDeriv ℝ 2 f x).le_opNorm ![u,u])).1
    have hz := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := fun _ : E2 => (1 : ℝ)) (g := g) (v := u)
      (by simp) (by simpa [hq] using hqi) (by simpa using hgi)
      (fun _ _ => differentiableAt_const _) (fun x _ => hg.differentiable (by norm_num) x)
    have hzero : (∫ x, q x) = 0 := by simpa [hq] using hz
    exact ⟨hqi, hzero⟩
  have he : fieldLap f = fun x => -∑ i : Fin 2,
    iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] :=
    funext (lap_eq f)
  rw [he]
  refine ⟨(integrable_finsetSum _ fun i _ => (hcoord i).1).neg, ?_⟩
  rw [integral_neg, integral_finsetSum _ fun i _ => (hcoord i).1]
  simp [fun i => (hcoord i).2]

/-- A weaker decay envelope leaves two powers available for the discarded tail. -/
@[expose] noncomputable def decay4 (x : E2) : ℝ := ((1 + ‖x‖) ^ 4)⁻¹

theorem decay4_nonneg (x : E2) : 0 ≤ decay4 x := by unfold decay4; positivity

theorem integrable_decay4 : Integrable decay4 := by
  have hi : Integrable (fun x : E2 => (1 + ‖x‖) ^ (-(4 : ℝ))) :=
    integrable_one_add_norm (by norm_num [E2])
  convert hi using 1
  ext x
  rw [decay4, Real.rpow_neg (by positivity), ← Real.rpow_natCast]
  norm_num

theorem integrable_weighted_decay4 :
    Integrable (fun x : E2 => (1 + ‖x‖) * decay4 x) := by
  have hi : Integrable (fun x : E2 => (1 + ‖x‖) ^ (-(3 : ℝ))) :=
    integrable_one_add_norm (by norm_num [E2])
  convert hi using 1
  ext x
  rw [decay4, Real.rpow_neg (by positivity), ← Real.rpow_natCast]
  norm_num
  field_simp

theorem decay_le_decay4 (x : E2) : decay x ≤ decay4 x := by
  unfold decay decay4
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [norm_nonneg x]) (by decide))

theorem decay_tail {m : ℝ} (hm : 1 ≤ m) {x : E2} (hx : m ≤ ‖x‖) :
    decay x ≤ m⁻¹ ^ 2 * decay4 x := by
  have h : 0 < m := by linarith
  unfold decay decay4
  rw [inv_pow, ← mul_inv]
  apply inv_anti₀ (by positivity)
  have hm' : m ^ 2 ≤ (1 + ‖x‖) ^ 4 :=
    (pow_le_pow_left₀ h.le (by linarith) 2).trans
      (pow_le_pow_right₀ (by linarith [norm_nonneg x]) (by omega))
  calc
    _ ≤ (1 + ‖x‖) ^ 4 * (1 + ‖x‖) ^ 4 := by gcongr
    _ = _ := by ring

theorem decay_bound {j k : ℕ} {f : E2 → ℝ} (hk : k ≤ j)
    (hf : fieldJet j f < ⊤) (x : E2) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ (fieldJet j f).toReal * decay x := by
  unfold decay
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact fieldJet_pointwise hk hf x

private theorem cutoff_eq_one {ζ : E2 → ℝ} (hζ : IsFieldCutoff ζ)
    {m : ℝ} (hm : 0 < m) {x : E2} (hx : ‖x‖ ≤ m) :
    ζ (m⁻¹ • x) = 1 := by
  apply hζ.one
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le), ← div_eq_inv_mul]
  exact (div_le_iff₀ hm).2 (by simpa using hx)

theorem tail_coefficient {ζ f : E2 → ℝ} (hζ : IsFieldCutoff ζ)
    {m A : ℝ} (hm : 1 ≤ m) (hA : 0 ≤ A) (hf : Continuous f)
    (hb : ∀ x, |f x| ≤ A * decay x) :
    |∫ y, (1 - ζ (m⁻¹ • y)) * f y| ≤ A * m⁻¹ ^ 2 * ∫ x, decay4 x := by
  let t : E2 → ℝ := fun x => (1 - ζ (m⁻¹ • x)) * f x
  have ht : Continuous t := (continuous_const.sub (hζ.smooth.continuous.comp
    (by fun_prop))).mul hf
  have hp (x : E2) : |t x| ≤ A * m⁻¹ ^ 2 * decay4 x := by
    by_cases hx : ‖x‖ ≤ m
    · rw [show t x = 0 by simp [t, cutoff_eq_one hζ (by linarith) hx], abs_zero]
      exact mul_nonneg (mul_nonneg hA (sq_nonneg _)) (decay4_nonneg x)
    · have hz := hζ.unitInterval (m⁻¹ • x)
      rw [show |t x| = |1 - ζ (m⁻¹ • x)| * |f x| from abs_mul _ _,
        abs_of_nonneg (sub_nonneg.mpr hz.2)]
      calc
        _ ≤ 1 * |f x| := by gcongr; linarith [hz.1]
        _ ≤ A * decay x := by simpa using hb x
        _ ≤ _ := by rw [mul_assoc]; gcongr; exact decay_tail hm (le_of_not_ge hx)
  have hmajor := integrable_decay4.const_mul (A * m⁻¹ ^ 2)
  have hi : Integrable t := hmajor.mono' ht.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hp x)
  calc
    _ ≤ ∫ x, |t x| := abs_integral_le_integral_abs
    _ ≤ ∫ x, A * m⁻¹ ^ 2 * decay4 x := integral_mono hi.abs hmajor hp
    _ = _ := integral_const_mul _ _

/-- The anchor and its Laplacian have a common uniform polynomial decay bound. -/
theorem anchor_bounds {h : E2 → ℝ} (hh : IsAnchorWeight h) :
    ∃ D : ℝ, 0 < D ∧ ∀ x, |h x| ≤ D * decay x ∧ |fieldLap h x| ≤ D * decay x := by
  have hc : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) (fun x hx => by
      rw [mem_closedBall_zero_iff]
      exact le_of_not_gt fun hn => hx (hh.support x hn))
  have hd : HasCompactSupport (iteratedFDeriv ℝ 2 h) := hc.iteratedFDeriv 2
  have hc₀ : Continuous (fun x => (1 + ‖x‖) ^ 8 * ‖h x‖) :=
    (by fun_prop : Continuous (fun x : E2 => (1 + ‖x‖) ^ 8)).mul hh.smooth.continuous.norm
  have hc₂ : Continuous (fun x => (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ 2 h x‖) :=
    (by fun_prop : Continuous (fun x : E2 => (1 + ‖x‖) ^ 8)).mul
      (hh.smooth.continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨D₀, hD₀⟩ := hc₀.bddAbove_range_of_hasCompactSupport hc.norm.mul_left
  obtain ⟨D₂, hD₂⟩ := hc₂.bddAbove_range_of_hasCompactSupport hd.norm.mul_left
  refine ⟨1 + max 0 D₀ + 2 * max 0 D₂, by positivity, fun x => ⟨?_, ?_⟩⟩
  · have hb : (1 + ‖x‖) ^ 8 * ‖h x‖ ≤ D₀ := hD₀ ⟨x, rfl⟩
    rw [decay, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm, ← Real.norm_eq_abs]
    linarith [le_max_right 0 D₀, le_max_left 0 D₂]
  · have hb : (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ 2 h x‖ ≤ D₂ := hD₂ ⟨x, rfl⟩
    rw [decay, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have he := mul_le_mul_of_nonneg_right (abs_lap_le h x) (by positivity :
      0 ≤ (1 + ‖x‖) ^ 8)
    linarith [le_max_right 0 D₂, le_max_left 0 D₀]

/-- A continuous function bounded by the weaker envelope has a weighted L¹ bound. -/
theorem weighted_decay4_bound {q : E2 → ℝ} {A : ℝ} (_hA : 0 ≤ A)
    (hq : Continuous q) (hb : ∀ x, |q x| ≤ A * decay4 x) :
    Integrable q ∧ Integrable (fun x => (1 + ‖x‖) * |q x|) ∧
    (∫ x, (1 + ‖x‖) * |q x|) ≤ A * ∫ x, (1 + ‖x‖) * decay4 x := by
  have hi := (integrable_decay4.const_mul A).mono' hq.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)
  have hC : Continuous (fun x => (1 + ‖x‖) * |q x|) := by fun_prop
  have hm (x : E2) : (1 + ‖x‖) * |q x| ≤ A * ((1 + ‖x‖) * decay4 x) := by
    rw [mul_left_comm A]
    gcongr
    exact hb x
  have hw := (integrable_weighted_decay4.const_mul A).mono' hC.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hm x)
  refine ⟨hi, hw, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hw (integrable_weighted_decay4.const_mul A) hm

theorem localize_integral {ζ h q : E2 → ℝ} (hζ : IsFieldCutoff ζ)
    (hh : IsAnchorWeight h) (hq : Continuous q) (hi : Integrable q) (m : ℝ) :
    Integrable (fieldLocalize ζ h m q) ∧
      (∫ x, fieldLocalize ζ h m q x) = ∫ x, q x := by
  let cut : E2 → ℝ := fun x => ζ (m⁻¹ • x)
  let t : E2 → ℝ := fun x => (1 - cut x) * q x
  let c : ℝ := ∫ x, t x
  have hc : Continuous cut := hζ.smooth.continuous.comp (by fun_prop)
  have hcut (x : E2) : 0 ≤ cut x ∧ cut x ≤ 1 := hζ.unitInterval _
  have hhi : Integrable h := by
    by_contra hn
    have he := hh.integral
    rw [integral_undef hn] at he
    norm_num at he
  have hci : Integrable (fun x => cut x * q x) := by
    refine hi.norm.mono' (hc.mul hq).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hcut x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hcut x).2
  have hti : Integrable t := by
    refine hi.norm.mono' ((continuous_const.sub hc).mul hq).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    change ‖(1 - cut x) * q x‖ ≤ ‖q x‖
    rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (hcut x).2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hcut x).1])
  refine ⟨hci.add (hhi.const_mul c), ?_⟩
  change (∫ x, cut x * q x + c * h x) = _
  rw [integral_add hci (hhi.const_mul c), integral_const_mul, hh.integral, mul_one,
    show c = ∫ x, t x from rfl, ← integral_add hci hti]
  congr 1
  ext x
  dsimp [t]
  ring

/-- Inside the cutoff disk, the localization changes the Laplacian only by the anchor term. -/
theorem lap_localize_inside {ζ h f : E2 → ℝ} (hζ : IsFieldCutoff ζ)
    (hh : IsAnchorWeight h) (hf : ContDiff ℝ 2 f)
    {m : ℝ} (hm : 0 < m) {x : E2} (hx : ‖x‖ < m) :
    fieldLap (fieldLocalize ζ h m f) x = fieldLap f x +
      (∫ y, (1 - ζ (m⁻¹ • y)) * f y) * fieldLap h x := by
  let c := ∫ y, (1 - ζ (m⁻¹ • y)) * f y
  have he : fieldLocalize ζ h m f =ᶠ[𝓝 x] f + c • h := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    have hy' := le_of_lt (mem_ball_zero_iff.mp hy)
    simp [fieldLocalize, cutoff_eq_one hζ hm hy', c, Pi.add_apply, Pi.smul_apply]
  have he' := (he.iteratedFDeriv ℝ 2).eq_of_nhds
  have hc : ContDiff ℝ 2 (c • h) := (hh.smooth.of_le (by simp)).const_smul c
  rw [lap_eq, he', iteratedFDeriv_add_apply hf.contDiffAt hc.contDiffAt,
    iteratedFDeriv_const_smul_apply (hh.smooth.of_le (by simp : (2 : WithTop ℕ∞) ≤ _)).contDiffAt,
    lap_eq, lap_eq]
  simp only [add_apply, smul_apply,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Localization commutes with the positive Laplacian up to a weighted error of order m⁻². -/
theorem localization_error (ζ h : E2 → ℝ) (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h) :
    ∃ D : ℝ, 0 < D ∧ ∀ {m : ℝ}, 1 ≤ m → ∀ {f : E2 → ℝ},
      ContDiff ℝ 4 f → fieldJet 4 f < ⊤ →
      let q := fieldLap (fieldLocalize ζ h m f) - fieldLocalize ζ h m (fieldLap f)
      Integrable q ∧ Integrable (fun x => (1 + ‖x‖) * |q x|) ∧
      (∫ x, (1 + ‖x‖) * |q x|) ≤ D * (fieldJet 4 f).toReal * m⁻¹ ^ 2 := by
  obtain ⟨C, hC, hloc⟩ := FieldLocalization.proof ζ h hζ hh 4
  obtain ⟨B, hB, hanchor⟩ := anchor_bounds hh
  let I := ∫ x, decay4 x
  let J := ∫ x : E2, (1 + ‖x‖) * decay4 x
  have hI : 0 ≤ I := integral_nonneg decay4_nonneg
  have hJ : 0 ≤ J := integral_nonneg fun x => mul_nonneg (by positivity) (decay4_nonneg x)
  refine ⟨(2*C + 4 + 3*I*B) * (1+J), by positivity, ?_⟩
  intro m hm f hf hj
  let A := (fieldJet 4 f).toReal
  let g := fieldLocalize ζ h m f
  let u := fieldLap f
  let q := fieldLap g - fieldLocalize ζ h m u
  obtain ⟨_, _, hg, _, _, _, hgj, _⟩ := hloc m hm f hf hj
  have hgj' : fieldJet 4 g < ⊤ :=
    lt_of_le_of_lt hgj (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hj)
  have hgb : (fieldJet 4 g).toReal ≤ C * A := by
    have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hj.ne) hgj
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] at he
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hg₂ : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have huf : Continuous u := continuous_lap hf₂
  have hub (x : E2) : |u x| ≤ 2 * A * decay x :=
    (abs_lap_le f x).trans (by rw [mul_assoc]; gcongr; exact decay_bound (by decide) hj x)
  have hgb' (x : E2) : |fieldLap g x| ≤ 2 * C * A * decay x := by
    calc
      _ ≤ 2 * ‖iteratedFDeriv ℝ 2 g x‖ := abs_lap_le g x
      _ ≤ 2 * ((fieldJet 4 g).toReal * decay x) := by gcongr; exact decay_bound (by decide) hgj' x
      _ ≤ _ := by
        rw [mul_assoc 2 C A, mul_assoc 2 (C*A)]
        gcongr
        exact decay_nonneg x
  let c := ∫ y, (1 - ζ (m⁻¹ • y)) * f y
  let e := ∫ y, (1 - ζ (m⁻¹ • y)) * u y
  have hc : |c| ≤ A * m⁻¹ ^ 2 * I := tail_coefficient hζ hm hA hf.continuous fun x => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using decay_bound (k := 0) (by decide) hj x
  have he : |e| ≤ 2 * A * m⁻¹ ^ 2 * I :=
    tail_coefficient hζ hm (by positivity) huf hub
  have hq : Continuous q := (continuous_lap hg₂).sub
    ((hζ.smooth.continuous.comp (by fun_prop)).mul huf |>.add
      (continuous_const.mul hh.smooth.continuous))
  have hb (x : E2) : |q x| ≤ (2*C + 4 + 3*I*B) * A * m⁻¹ ^ 2 * decay4 x := by
    have hanchor' (x : E2) := hanchor x
    have hce : |c * fieldLap h x| ≤ A * m⁻¹ ^ 2 * I * (B * decay4 x) := by
      rw [abs_mul]
      gcongr
      exact (hanchor' x).2.trans (by gcongr; exact decay_le_decay4 x)
    have hee : |e * h x| ≤ 2 * A * m⁻¹ ^ 2 * I * (B * decay4 x) := by
      rw [abs_mul]
      gcongr
      exact (hanchor' x).1.trans (by gcongr; exact decay_le_decay4 x)
    by_cases hx : ‖x‖ < m
    · have hx' := cutoff_eq_one hζ (by linarith) hx.le
      have hq' : q x = c * fieldLap h x - e * h x := by
        change fieldLap (fieldLocalize ζ h m f) x - fieldLocalize ζ h m u x = _
        rw [lap_localize_inside hζ hh hf₂ (by linarith) hx]
        simp only [fieldLocalize, hx', one_mul, u, c, e]
        ring
      rw [hq']
      exact (abs_sub _ _).trans (by
        have H := add_le_add hce hee
        calc
          _ ≤ _ := H
          _ ≤ _ := by
            have hpos := mul_nonneg (mul_nonneg hA (sq_nonneg m⁻¹)) (decay4_nonneg x)
            nlinarith only [mul_nonneg (show 0 ≤ 2*C+4 by positivity) hpos])
    · have hd := decay_tail hm (le_of_not_gt hx)
      have hz := hζ.unitInterval (m⁻¹ • x)
      have hcut : |ζ (m⁻¹ • x) * u x| ≤ 2 * A * decay x := by
        rw [abs_mul, abs_of_nonneg hz.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hz.2).trans (hub x)
      change |fieldLap g x - (ζ (m⁻¹ • x) * u x + e * h x)| ≤ _
      calc
        _ ≤ |fieldLap g x| + (|ζ (m⁻¹ • x) * u x| + |e * h x|) :=
          (abs_sub _ _).trans (add_le_add_right (abs_add_le _ _) _)
        _ ≤ 2*C*A*decay x + (2*A*decay x + 2*A*m⁻¹^2*I*(B*decay4 x)) :=
          add_le_add (hgb' x) (add_le_add hcut hee)
        _ ≤ 2*C*A*(m⁻¹^2*decay4 x) +
            (2*A*(m⁻¹^2*decay4 x) + 2*A*m⁻¹^2*I*(B*decay4 x)) := by gcongr
        _ ≤ _ := by
          have hpos := mul_nonneg (mul_nonneg hA (sq_nonneg m⁻¹)) (decay4_nonneg x)
          have H := mul_nonneg (show 0 ≤ 2+I*B by positivity) hpos
          nlinarith only [H]
  obtain ⟨hi, hw, hbound⟩ := weighted_decay4_bound (by positivity) hq hb
  refine ⟨hi, hw, hbound.trans ?_⟩
  calc
    _ = (2*C + 4 + 3*I*B) * J * (A * m⁻¹ ^ 2) := by dsimp [J]; ring
    _ ≤ _ := by
      rw [mul_assoc _ A]
      gcongr
      linarith

end SigmaModel.FieldKineticWeight
