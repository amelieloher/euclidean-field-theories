module

public import SigmaModel.Proofs.FieldLimit.Increments.SpinAverage
public import SigmaModel.Proofs.Bg.Lattice.Cell.Jensen
public import SigmaModel.Proofs.Bg.Lattice.Cell.Geometry
public import SigmaModel.Proofs.Exp.SquareTangent.Jets

/-! # FieldDirectGradient (L8109–L8113) -/

public section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace SigmaModel.FieldIncrement

private theorem floor_eq_of_rescaledSite {R : ℕ} {r A : ℝ}
    (hr : 0 < r) (hR : 2 * (A * r + 1) ≤ R)
    {x y : E2} (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ A)
    (he : rescaledSite R r x = rescaledSite R r y) (i : Fin 2) :
    ⌊r * x i⌋ = ⌊r * y i⌋ := by
  have hc : ((⌊r * x i⌋ : ℤ) : ZMod R) = ((⌊r * y i⌋ : ℤ) : ZMod R) := by
    fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ R).mp hc
  have hx' := abs_le.mp ((PiLp.norm_apply_le x i).trans hx)
  have hy' := abs_le.mp ((PiLp.norm_apply_le y i).trans hy)
  have hxl := Int.lt_floor_add_one (r * x i)
  have hxu := Int.floor_le (r * x i)
  have hyl := Int.lt_floor_add_one (r * y i)
  have hyu := Int.floor_le (r * y i)
  have h1 : -(R : ℝ) < (⌊r * y i⌋ : ℤ) - (⌊r * x i⌋ : ℤ) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hx'.2 hr.le,
      mul_le_mul_of_nonneg_left hy'.1 hr.le]
  have h2 : (⌊r * y i⌋ : ℤ) - (⌊r * x i⌋ : ℤ) < (R : ℝ) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hy'.2 hr.le,
      mul_le_mul_of_nonneg_left hx'.1 hr.le]
  have h1' : -(R : ℤ) < ⌊r * y i⌋ - ⌊r * x i⌋ := by exact_mod_cast h1
  have h2' : ⌊r * y i⌋ - ⌊r * x i⌋ < (R : ℤ) := by exact_mod_cast h2
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

private def supportCell (R : ℕ) (r A : ℝ) (s : Site R R) : Set E2 :=
  {x | ‖x‖ ≤ A} ∩ (rescaledSite R r ⁻¹' {s})

private theorem measurableSet_supportCell (R : ℕ) (r A : ℝ) (s : Site R R) :
    MeasurableSet (supportCell R r A s) :=
  (isClosed_le continuous_norm continuous_const).measurableSet.inter
    (measurable_rescaledSite R r (measurableSet_singleton s))

private theorem volume_supportCell {R : ℕ} {r A : ℝ}
    (hr : 0 < r) (hR : 2 * (A * r + 1) ≤ R) (s : Site R R) :
    volume (supportCell R r A s) ≤ ENNReal.ofReal (r⁻¹ ^ 2) := by
  by_cases h : (supportCell R r A s).Nonempty
  · obtain ⟨y, hy⟩ := h
    let z : Lattice := fun i => ⌊r * y i⌋
    have hs : supportCell R r A s ⊆ Bg.gridCell 0 r⁻¹ z := by
      intro x hx
      apply (Bg.Cell.mem_gridCell_iff 0 x (inv_pos.mpr hr) z).mpr
      intro i
      simp only [PiLp.zero_apply, sub_zero, div_inv_eq_mul, mul_comm (x i) r]
      exact floor_eq_of_rescaledSite hr hR hx.1 hy.1 (hx.2.trans hy.2.symm) i
    exact (measure_mono hs).trans_eq (Bg.Cell.volume_planeCell _ (inv_nonneg.mpr hr.le))
  · rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty]
    exact bot_le

private theorem siteMass_eq_supportCell {R : ℕ} {r A V : ℝ} {f : E2 → ℝ}
    (hf : IsFieldBV f A V) (s : Site R R) :
    siteMass R r f s = ∫ x in supportCell R r A s, f x := by
  unfold siteMass
  rw [← integral_indicator (measurableSet_supportCell R r A s),
    ← integral_indicator (measurable_rescaledSite R r (measurableSet_singleton s))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hs : rescaledSite R r x = s
  · rw [Set.indicator_of_mem (show x ∈ rescaledSite R r ⁻¹' {s} from hs)]
    by_cases hx : ‖x‖ ≤ A
    · rw [Set.indicator_of_mem (show x ∈ supportCell R r A s from ⟨hx, hs⟩)]
    · rw [Set.indicator_of_notMem (show x ∉ supportCell R r A s from fun h => hx h.1)]
      exact hf.2.2.2.2.1 x (lt_of_not_ge hx)
  · rw [Set.indicator_of_notMem (show x ∉ rescaledSite R r ⁻¹' {s} from hs),
      Set.indicator_of_notMem (show x ∉ supportCell R r A s from fun h => hs h.2)]

private theorem siteMass_sq_le {R : ℕ} {r A V : ℝ} {f : E2 → ℝ}
    (hf : IsFieldBV f A V) (hr : 0 < r) (hR : 2 * (A * r + 1) ≤ R) (s : Site R R) :
    siteMass R r f s ^ 2 ≤ r⁻¹ ^ 2 * ∫ x in supportCell R r A s, f x ^ 2 := by
  rw [siteMass_eq_supportCell hf]
  let D := supportCell R r A s
  have hv := volume_supportCell hr hR s
  have hfin : volume D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hfin
  by_cases hm : volume D = 0
  · rw [show volume.restrict D = 0 from Measure.restrict_eq_zero.mpr hm]
    simp
  · have hpos : 0 < (volume.restrict D).real univ := by
      rw [measureReal_restrict_apply_univ, measureReal_def]
      exact ENNReal.toReal_pos hm hfin
    have hl := Bg.Cell.integral_sq_le hf.2.1.integrableOn
      hf.2.2.1.integrable_sq.integrableOn hpos
    have harea : (volume.restrict D).real univ ≤ r⁻¹ ^ 2 := by
      rw [measureReal_restrict_apply_univ, measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans_eq
        (ENNReal.toReal_ofReal (sq_nonneg _))
    exact hl.trans (mul_le_mul_of_nonneg_right harea (integral_nonneg fun x => sq_nonneg _))

private theorem siteMass_sum_sq {R : ℕ} [NeZero R] {r A V : ℝ} {f : E2 → ℝ}
    (hf : IsFieldBV f A V) (hr : 0 < r) (hR : 2 * (A * r + 1) ≤ R) :
    ∑ s : Site R R, siteMass R r f s ^ 2 ≤ r⁻¹ ^ 2 * (eLpNorm f 2 volume).toReal ^ 2 := by
  classical
  have hsum : ∑ s : Site R R, ∫ x in supportCell R r A s, f x ^ 2 ≤ ∫ x, f x ^ 2 := by
    simp_rw [← integral_indicator (measurableSet_supportCell R r A _)]
    rw [← integral_finsetSum _ (fun s _ =>
      hf.2.2.1.integrable_sq.indicator (measurableSet_supportCell R r A s))]
    refine integral_mono (integrable_finsetSum _ fun s _ =>
      hf.2.2.1.integrable_sq.indicator (measurableSet_supportCell R r A s))
      hf.2.2.1.integrable_sq fun x => ?_
    rw [Finset.sum_eq_single (rescaledSite R r x)]
    · exact Set.indicator_le_self' (fun _ _ => sq_nonneg _) _
    · intro s _ hs
      rw [Set.indicator_of_notMem (show x ∉ supportCell R r A s from fun h => hs.symm h.2)]
    · simp
  have hnorm : (eLpNorm f 2 volume).toReal ^ 2 = ∫ x, f x ^ 2 := by
    rw [hf.2.2.1.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by ring, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]
  rw [hnorm]
  calc
    _ ≤ ∑ s : Site R R, r⁻¹ ^ 2 * ∫ x in supportCell R r A s, f x ^ 2 :=
      Finset.sum_le_sum fun s _ => siteMass_sq_le hf hr hR s
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)

private theorem spinAverage_frame {n R : ℕ} [NeZero R] (β r B : ℝ) (f : E2 → ℝ)
    (q : Config (Site R R) n) (s : Site R R) (i : Fin n) :
    spinAverage β r B f (FormCalc.frame q (s, i)) =
      (Real.sqrt (β / mobilityScale n β B) * siteMass R r f s) •
        tang (q s : Amb n) (basisVec i) := by
  classical
  simp only [spinAverage, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    FormCalc.frame, FormCalc.ambFrame]
  rw [Finset.sum_eq_single s]
  · simp [ambient]
  · intro t _ ht
    simp [Pi.single, Function.update, ht]
  · simp

private theorem spinAverage_trace_le {n R : ℕ} [NeZero R] {β r B : ℝ} (hβ : 0 < β)
    (f : E2 → ℝ) (q : Config (Site R R) n) :
    (fieldGamma (pointTime β r) (spinAverage β r B f) (spinAverage β r B f) q).trace ≤
      pointTime β r * (n : ℝ) * (Real.sqrt (β / mobilityScale n β B)) ^ 2 *
        ∑ s : Site R R, siteMass R r f s ^ 2 := by
  classical
  let G : (Site R R → Amb n) →L[ℝ] Amb n := spinAverage β r B f
  let T := pointTime β r
  have hT : 0 ≤ T := by dsimp [T, pointTime]; positivity
  have he : (fieldGamma T G G q).trace =
      T * ∑ a : Site R R × Fin n, ‖G (FormCalc.frame q a)‖ ^ 2 := by
    simp only [fieldGamma, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, mobJacobian,
      Matrix.of_apply, G.fderiv, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, pow_two]
  change (fieldGamma T G G q).trace ≤ _
  rw [he]
  have hframe (a : Site R R × Fin n) :
      ‖G (FormCalc.frame q a)‖ ^ 2 ≤
        (Real.sqrt (β / mobilityScale n β B) * siteMass R r f a.1) ^ 2 := by
    obtain ⟨s, i⟩ := a
    rw [show G = spinAverage β r B f from rfl, spinAverage_frame, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    have h := (ExpSquareTangent.norm_tang_le (q s) (basisVec i)).trans_eq
      (show ‖(basisVec i : Amb n)‖ = 1 by simp [basisVec])
    have hsq : ‖tang (q s : Amb n) (basisVec i)‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (tang (q s : Amb n) (basisVec i))]
    exact mul_le_of_le_one_right (sq_nonneg _) hsq
  calc
    _ ≤ T * ∑ a : Site R R × Fin n,
        (Real.sqrt (β / mobilityScale n β B) * siteMass R r f a.1) ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hframe a) hT
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [mul_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring

end SigmaModel.FieldIncrement

namespace SigmaModel

theorem FieldDirectGradient.proof : FieldDirectGradient.Stmt := by
  intro n
  refine ⟨(n : ℝ) + 1, by positivity, ?_⟩
  intro R _ β r B A hβ hr hB _ hR f V hf
  refine ⟨FieldIncrement.spinAverage β r B f,
    FieldIncrement.spinAverage_eq β r B hf.2.1, fun q => ?_⟩
  have hr' : 0 < r := by linarith
  have hθ : 0 < mobilityScale n β B := by
    unfold mobilityScale
    exact Real.rpow_pos_of_pos (div_pos hB hβ) _
  have hmass := FieldIncrement.siteMass_sum_sq hf hr' hR
  have htrace := FieldIncrement.spinAverage_trace_le (r := r) (B := B) hβ f q
  have hscale : pointTime β r * (n : ℝ) * (Real.sqrt (β / mobilityScale n β B)) ^ 2 *
      (r⁻¹ ^ 2 * (eLpNorm f 2 volume).toReal ^ 2) =
      (n : ℝ) * ((Real.sqrt (mobilityScale n β B))⁻¹ * (eLpNorm f 2 volume).toReal) ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg hβ.le hθ.le), mul_pow, inv_pow, inv_pow, Real.sq_sqrt hθ.le,
      pointTime]
    field_simp
  have hbound := htrace.trans (mul_le_mul_of_nonneg_left hmass (by
    unfold pointTime; positivity))
  rw [hscale] at hbound
  have hn : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h := Real.sqrt_le_sqrt (hbound.trans (mul_le_mul_of_nonneg_right hn (sq_nonneg _)))
  rw [← mul_pow, Real.sqrt_sq (by positivity)] at h
  simpa only [mul_assoc] using h

end SigmaModel
