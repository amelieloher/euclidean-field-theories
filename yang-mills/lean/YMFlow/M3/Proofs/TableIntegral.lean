module

public import YMFlow.M3.Statements.Slope
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# x.table, the integral (B:1097-1109)

By `Table.Point` the integrand is `C(h₃(|x|) + w(x)(h₁(|x|) - h₃(|x|)))` off `0`, with `w = |x^⊥|²/|x|²`, whose mean over
each sphere is `1/2` (exchange of two pairs of coordinates). Polar coordinates leave `∫₀^∞ r³(h₁ + h₃)`, which has the
primitive `2((17/12)χ(u) + (ς + 1/4)uχ'(u))`, `u = r²/R²`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology

open scoped ContDiff

namespace YMFlow.M3.Proofs.TableIntegral

/-! ## The radial functions -/

/-- `χ^{⟨q⟩}` at radius `r`. -/
private def cr (χ : ℝ → ℝ) (R : ℝ) (q : ℕ) (r : ℝ) : ℝ :=
  (r ^ 2 / R ^ 2) ^ q * iteratedDeriv q χ (r ^ 2 / R ^ 2)

/-- The radial function `r⁻⁴T(log(r/R), χ^{⟨1⟩}, χ^{⟨2⟩})`. -/
private def rad (T : ℝ → ℝ → ℝ → ℝ) (χ : ℝ → ℝ) (R r : ℝ) : ℝ :=
  ((r ^ 2) ^ 2)⁻¹ * T (Real.log (r / R)) (cr χ R 1 r) (cr χ R 2 r)

private lemma iteratedDeriv_zero_of_lt {χ : ℝ → ℝ} (hχ : IsCutoff χ) {q : ℕ} (hq : q ≠ 0) {s : ℝ}
    (h0 : 0 < s) (h1 : s < 1) : iteratedDeriv q χ s = 0 := by
  have h : χ =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds h0 h1] with y hy using hχ.2.2.1 y hy.1.le hy.2.le
  rw [h.iteratedDeriv_eq, iteratedDeriv_const, if_neg hq]

private lemma iteratedDeriv_zero_of_gt {χ : ℝ → ℝ} (hχ : IsCutoff χ) {q : ℕ} {s : ℝ}
    (h : 4 < s) : iteratedDeriv q χ s = 0 := by
  have h : χ =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds h] with y hy using hχ.2.2.2 y (le_of_lt hy)
  rw [h.iteratedDeriv_eq, iteratedDeriv_const, ite_self]

private lemma cr_eq_zero {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R) {q : ℕ} (hq : q ≠ 0)
    {r : ℝ} (hr : 0 < r) (h : r < R ∨ 2 * R < r) : cr χ R q r = 0 := by
  have hR2 : 0 < R ^ 2 := by positivity
  rcases h with h | h
  · rw [cr, iteratedDeriv_zero_of_lt hχ hq (by positivity), mul_zero]
    rw [div_lt_one hR2]
    gcongr
  · rw [cr, iteratedDeriv_zero_of_gt hχ, mul_zero]
    rw [lt_div_iff₀ hR2]
    calc 4 * R ^ 2 = (2 * R) ^ 2 := by ring
      _ < r ^ 2 := by gcongr

private lemma continuous_cr {χ : ℝ → ℝ} (hχ : IsCutoff χ) (R : ℝ) (q : ℕ) : Continuous (cr χ R q) := by
  have h : Continuous (iteratedDeriv q χ) :=
    hχ.1.continuous_iteratedDeriv q (by exact_mod_cast le_top)
  unfold cr
  fun_prop

private lemma rad_eq_zero {T : ℝ → ℝ → ℝ → ℝ} (hT : ∀ s, T s 0 0 = 0) {χ : ℝ → ℝ} (hχ : IsCutoff χ)
    {R : ℝ} (hR : 0 < R) {r : ℝ} (hr : 0 < r) (h : r < R ∨ 2 * R < r) : rad T χ R r = 0 := by
  rw [rad, cr_eq_zero hχ hR one_ne_zero hr h, cr_eq_zero hχ hR two_ne_zero hr h, hT, mul_zero]

private lemma outside {R r : ℝ} (hR : 0 < R) (h : ¬(R / 2 < r ∧ r ≤ 3 * R)) : r < R ∨ 2 * R < r := by
  by_contra hc
  rw [not_or, not_lt, not_lt] at hc
  exact h ⟨by linarith, by linarith⟩

private lemma continuousOn_rad {T : ℝ → ℝ → ℝ → ℝ} (hc : Continuous fun p : ℝ × ℝ × ℝ => T p.1 p.2.1 p.2.2)
    {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun r => r ^ 3 * rad T χ R r) (Icc (R / 2) (3 * R)) := by
  have hpos : ∀ r ∈ Icc (R / 2) (3 * R), r ≠ 0 := fun r hr => by
    have := hr.1
    intro h0
    linarith
  have hlog : ContinuousOn (fun r => Real.log (r / R)) (Icc (R / 2) (3 * R)) :=
    ContinuousOn.log (by fun_prop) fun r hr => div_ne_zero (hpos r hr) hR.ne'
  have hT : ContinuousOn (fun r => T (Real.log (r / R)) (cr χ R 1 r) (cr χ R 2 r)) (Icc (R / 2) (3 * R)) :=
    hc.comp_continuousOn (hlog.prodMk
      ((continuous_cr hχ R 1).continuousOn.prodMk (continuous_cr hχ R 2).continuousOn))
  have hi : ContinuousOn (fun r : ℝ => ((r ^ 2) ^ 2)⁻¹) (Icc (R / 2) (3 * R)) :=
    ContinuousOn.inv₀ (by fun_prop) fun r hr => pow_ne_zero 2 (pow_ne_zero 2 (hpos r hr))
  exact (continuousOn_pow 3).mul (hi.mul hT)

private lemma integrableOn_rad {T : ℝ → ℝ → ℝ → ℝ} (hc : Continuous fun p : ℝ × ℝ × ℝ => T p.1 p.2.1 p.2.2)
    (hT : ∀ s, T s 0 0 = 0) {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun r => r ^ 3 * rad T χ R r) (Ioi 0) := by
  refine (continuousOn_rad hc hχ hR).integrableOn_Icc.of_forall_sdiff_eq_zero measurableSet_Ioi ?_
  intro r hr
  rw [rad_eq_zero hT hχ hR hr.1 (outside hR fun h => hr.2 ⟨h.1.le, h.2⟩), mul_zero]

/-! ## The radial integral -/

/-- The primitive. -/
private def prim (χ : ℝ → ℝ) (R r : ℝ) : ℝ :=
  2 * (17 / 12 * χ (r ^ 2 / R ^ 2) +
    (Real.log (r / R) + 1 / 4) * (r ^ 2 / R ^ 2 * iteratedDeriv 1 χ (r ^ 2 / R ^ 2)))

private lemma hasDerivAt_prim {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (prim χ R) (r ^ 3 * rad (fun s a b => Table.T1 s a b + Table.T3 s a b) χ R r) r := by
  have hu : HasDerivAt (fun r : ℝ => r ^ 2 / R ^ 2) (2 * r / R ^ 2) r := by
    simpa using (hasDerivAt_pow 2 r).div_const (R ^ 2)
  have hl : HasDerivAt (fun r : ℝ => Real.log (r / R)) (1 / r) r := by
    have h := ((hasDerivAt_id r).div_const R).log (div_ne_zero hr.ne' hR.ne')
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
  have h0 : HasDerivAt χ (iteratedDeriv 1 χ (r ^ 2 / R ^ 2)) (r ^ 2 / R ^ 2) := by
    rw [iteratedDeriv_one]
    exact (hχ.1.differentiable (by simp) _).hasDerivAt
  have h1 : HasDerivAt (iteratedDeriv 1 χ) (iteratedDeriv 2 χ (r ^ 2 / R ^ 2)) (r ^ 2 / R ^ 2) := by
    have e : iteratedDeriv 2 χ = deriv (iteratedDeriv 1 χ) := iteratedDeriv_succ
    rw [e]
    exact (hχ.1.differentiable_iteratedDeriv 1 (by exact_mod_cast ENat.coe_lt_top 1) _).hasDerivAt
  have h0' := HasDerivAt.comp r h0 hu
  have h1' := HasDerivAt.comp r h1 hu
  have h := ((h0'.const_mul (17 / 12)).add ((hl.add_const (1 / 4)).mul (hu.mul h1'))).const_mul 2
  refine h.congr_deriv ?_
  simp only [rad, cr, Table.T1, Table.T3, Function.comp_apply, Pi.mul_apply]
  field_simp
  ring

private lemma continuous_T1 : Continuous fun p : ℝ × ℝ × ℝ => Table.T1 p.1 p.2.1 p.2.2 := by
  unfold Table.T1
  fun_prop

private lemma continuous_T3 : Continuous fun p : ℝ × ℝ × ℝ => Table.T3 p.1 p.2.1 p.2.2 := by
  unfold Table.T3
  fun_prop

private lemma T1_zero (s : ℝ) : Table.T1 s 0 0 = 0 := by simp [Table.T1]

private lemma T3_zero (s : ℝ) : Table.T3 s 0 0 = 0 := by simp [Table.T3]

private lemma integral_rad {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R) :
    ∫ r in Ioi (0 : ℝ), r ^ 3 * rad (fun s a b => Table.T1 s a b + Table.T3 s a b) χ R r = -(17 / 6) := by
  have hle : R / 2 ≤ 3 * R := by linarith
  have hR0 : R ≠ 0 := hR.ne'
  have hsub : Ioc (R / 2) (3 * R) ⊆ Ioi 0 := fun r hr => lt_trans (by positivity) hr.1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := prim χ R)]
  · have e1 : (3 * R) ^ 2 / R ^ 2 = 9 := by field_simp; norm_num
    have e2 : (R / 2) ^ 2 / R ^ 2 = 1 / 4 := by field_simp; norm_num
    rw [prim, prim, e1, e2, iteratedDeriv_zero_of_gt hχ (by norm_num), hχ.2.2.2 9 (by norm_num),
      iteratedDeriv_zero_of_lt hχ one_ne_zero (by norm_num) (by norm_num), hχ.2.2.1 (1 / 4) (by norm_num) (by norm_num)]
    norm_num
  · intro r hr
    rw [uIcc_of_le hle] at hr
    exact hasDerivAt_prim hχ hR (lt_of_lt_of_le (by positivity) hr.1)
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hle]
    exact continuousOn_rad (continuous_T1.add continuous_T3) hχ hR
  · intro r hr
    rw [rad_eq_zero (fun s => by rw [T1_zero, T3_zero, add_zero]) hχ hR hr.1 (outside hR hr.2), mul_zero]

/-! ## Polar coordinates -/

private lemma enorm4_eq (x : Dir → ℝ) : enorm4 x = ‖WithLp.toLp 2 x‖ := by
  rw [EuclideanSpace.norm_eq, enorm4, esq]
  simp

private lemma volume_ball4 : (volume : Measure (EuclideanSpace ℝ Dir)).real (Metric.ball 0 1) = Real.pi ^ 2 / 2 := by
  rw [Measure.real, InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp)]
  simp [ENNReal.toReal_ofReal (show (0 : ℝ) ≤ Real.pi ^ 2 / 2 by positivity)]

private lemma integrable_radial {g : ℝ → ℝ} (hg : IntegrableOn (fun r => r ^ 3 * g r) (Ioi 0)) :
    Integrable fun x : Dir → ℝ => g (enorm4 x) := by
  have h : Integrable fun x : EuclideanSpace ℝ Dir => g ‖x‖ := by
    rw [integrable_fun_norm_addHaar]
    simpa using hg
  have h' := (PiLp.volume_preserving_toLp Dir).integrable_comp_of_integrable h
  simpa only [Function.comp_def, ← enorm4_eq] using h'

private lemma integral_radial (g : ℝ → ℝ) :
    ∫ x : Dir → ℝ, g (enorm4 x) = 2 * Real.pi ^ 2 * ∫ r in Ioi (0 : ℝ), r ^ 3 * g r := by
  have h := (PiLp.volume_preserving_toLp Dir).integral_comp
    (MeasurableEquiv.toLp 2 (Dir → ℝ)).measurableEmbedding (fun x : EuclideanSpace ℝ Dir => g ‖x‖)
  simp only [← enorm4_eq] at h
  rw [h, integral_fun_norm_addHaar, volume_ball4]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul]
  norm_num
  ring

/-! ## The mean of `|x^⊥|²/|x|²` -/

private def wt (x : Dir → ℝ) : ℝ := esq (perpV x) / esq x

private lemma esq_perpV (x : Dir → ℝ) : esq (perpV x) = x 0 ^ 2 + x 1 ^ 2 := by
  simp [esq, perpV, OmegaM, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

private lemma esq_eq (x : Dir → ℝ) : esq x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  simp [esq, Fin.sum_univ_four]

private lemma esq_pos {x : Dir → ℝ} (hx : x ≠ 0) : 0 < esq x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  exact Finset.sum_pos' (fun j _ => sq_nonneg (x j)) ⟨i, Finset.mem_univ i, by
    have : x i ≠ 0 := hi
    positivity⟩

private lemma measurable_wt : Measurable wt := by
  have h : wt = fun x : Dir → ℝ => (x 0 ^ 2 + x 1 ^ 2) / (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) :=
    funext fun x => by rw [wt, esq_perpV, esq_eq]
  rw [h]
  fun_prop

private lemma norm_wt_le (x : Dir → ℝ) : ‖wt x‖ ≤ 1 := by
  have h0 : 0 ≤ esq (perpV x) := by rw [esq_perpV]; positivity
  have h1 : esq (perpV x) ≤ esq x := by
    rw [esq_perpV, esq_eq]
    nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
  rw [wt, Real.norm_of_nonneg (div_nonneg h0 (h0.trans h1))]
  exact div_le_one_of_le₀ h1 (h0.trans h1)

/-- The exchange of the coordinates `(0,1)` and `(2,3)`. -/
private def swp (x : Dir → ℝ) : Dir → ℝ := fun i => x (i + 2)

private lemma swp_preserving : MeasurePreserving swp := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Dir => ℝ) (Equiv.addRight (2 : Dir))).symm
  have e : swp = (MeasurableEquiv.piCongrLeft (fun _ : Dir => ℝ) (Equiv.addRight (2 : Dir))).symm := rfl
  rw [e]
  exact h

private lemma esq_swp (x : Dir → ℝ) : esq (swp x) = esq x := by
  rw [esq_eq, esq_eq]
  change x 2 ^ 2 + x 3 ^ 2 + x 0 ^ 2 + x 1 ^ 2 = _
  ring

private lemma wt_swp {x : Dir → ℝ} (hx : x ≠ 0) : wt x + wt (swp x) = 1 := by
  have h := esq_pos hx
  rw [wt, wt, esq_swp, ← add_div, div_eq_one_iff_eq h.ne', esq_perpV, esq_perpV, esq_eq]
  change x 0 ^ 2 + x 1 ^ 2 + (x 2 ^ 2 + x 3 ^ 2) = _
  ring

private lemma ae_ne_zero : ∀ᵐ x : Dir → ℝ, x ≠ 0 :=
  compl_mem_ae_iff.2 (measure_singleton (0 : Dir → ℝ))

private lemma integrable_wt {g : ℝ → ℝ} (hg : Integrable fun x : Dir → ℝ => g (enorm4 x)) :
    Integrable fun x : Dir → ℝ => wt x * g (enorm4 x) :=
  hg.bdd_mul (c := 1) measurable_wt.aestronglyMeasurable (Eventually.of_forall norm_wt_le)

private lemma integral_wt {g : ℝ → ℝ} (hg : Integrable fun x : Dir → ℝ => g (enorm4 x)) :
    ∫ x : Dir → ℝ, wt x * g (enorm4 x) = 1 / 2 * ∫ x : Dir → ℝ, g (enorm4 x) := by
  have hw := integrable_wt hg
  have hs : ∀ x, enorm4 (swp x) = enorm4 x := fun x => by rw [enorm4, enorm4, esq_swp]
  have hi : Integrable fun x : Dir → ℝ => wt (swp x) * g (enorm4 x) := by
    have := swp_preserving.integrable_comp_of_integrable hw
    simpa only [Function.comp_def, hs] using this
  have he : ∫ x : Dir → ℝ, wt (swp x) * g (enorm4 x) = ∫ x : Dir → ℝ, wt x * g (enorm4 x) := by
    have := integral_map swp_preserving.measurable.aemeasurable
      (by rw [swp_preserving.map_eq]; exact hw.aestronglyMeasurable)
    rw [swp_preserving.map_eq] at this
    simpa only [hs] using this.symm
  have ha : ∫ x : Dir → ℝ, g (enorm4 x) =
      (∫ x : Dir → ℝ, wt x * g (enorm4 x)) + ∫ x : Dir → ℝ, wt (swp x) * g (enorm4 x) := by
    rw [← integral_add hw hi]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero] with x hx
    rw [← add_mul, wt_swp hx, one_mul]
  rw [ha, he]
  ring

/-! ## The theorem -/

private lemma pointForm_eq (N : ℕ) (χ : ℝ → ℝ) (R : ℝ) (x : Dir → ℝ) :
    Table.pointForm N χ R x = 4 * (N : ℝ) ^ 4 / (4 * Real.pi ^ 2) ^ 3 *
      (rad Table.T3 χ R (enorm4 x) + (wt x * rad Table.T1 χ R (enorm4 x) - wt x * rad Table.T3 χ R (enorm4 x))) := by
  have h : enorm4 x ^ 2 = esq x := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i))
  simp only [Table.pointForm, rad, cr, chiBr, varsig, wt, h]
  ring

theorem proof : ∀ (N : ℕ), (_root_.YMFlow.M3.Table.Point.Stmt N) → _root_.YMFlow.M3.Table.Integral.Stmt N := by
  intro N hP hN X hX χ hχ R hR
  have hae : Aint χ X R =ᵐ[volume] Table.pointForm N χ R := by
    filter_upwards [ae_ne_zero] with x hx using (hP hN X hX χ hχ R hR).1 x hx
  have r1 := integrableOn_rad continuous_T1 T1_zero hχ hR
  have r3 := integrableOn_rad continuous_T3 T3_zero hχ hR
  have i1 := integrable_radial r1
  have i3 := integrable_radial r3
  have hd : Integrable fun x => wt x * rad Table.T1 χ R (enorm4 x) - wt x * rad Table.T3 χ R (enorm4 x) :=
    (integrable_wt i1).sub (integrable_wt i3)
  have hsum : (∫ r in Ioi (0 : ℝ), r ^ 3 * rad Table.T1 χ R r) + ∫ r in Ioi (0 : ℝ), r ^ 3 * rad Table.T3 χ R r =
      -(17 / 6) := by
    rw [← integral_rad hχ hR, ← integral_add r1 r3]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only [rad]
    ring
  have hfun : Table.pointForm N χ R = fun x => 4 * (N : ℝ) ^ 4 / (4 * Real.pi ^ 2) ^ 3 *
      (rad Table.T3 χ R (enorm4 x) + (wt x * rad Table.T1 χ R (enorm4 x) - wt x * rad Table.T3 χ R (enorm4 x))) :=
    funext (pointForm_eq N χ R)
  refine ⟨Integrable.congr ?_ hae.symm, ?_⟩
  · rw [hfun]
    exact (i3.add hd).const_mul _
  · rw [integral_congr_ae hae, hfun, integral_const_mul, integral_add i3 hd,
      integral_sub (integrable_wt i1) (integrable_wt i3), integral_wt i1, integral_wt i3, integral_radial,
      integral_radial, eq_sub_of_add_eq hsum]
    field_simp
    ring

end YMFlow.M3.Proofs.TableIntegral
