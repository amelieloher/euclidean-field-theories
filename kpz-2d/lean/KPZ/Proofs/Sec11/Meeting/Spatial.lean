module

public import KPZ.Proofs.Sec11.Meeting.Tails
import KPZ.Proofs.Sec11.Window.Mesh
import KPZ.Proofs.Sec11.Window.Laws
import KPZ.Proofs.Closed.StrongLimitExistsAndFixedTimePropertiesHolds

/-! # Spatial discretization of the meeting-interval gain -/

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace

namespace KPZ.MeetingProof

@[expose] public section

/-- The gain on the unit interval. -/
noncomputable def gain (L : Landscape) := landscapeGain L 0 1 zero_lt_one

/-- The two bounds of the window lemma with the times fixed to zero and one. -/
def UnitWindow (L : Landscape) (U δ β D : ℝ) : Prop :=
  (∀ x y, |gain L x y| ≤ U * (1 + ‖x‖ + ‖y‖) ^ β) ∧
  ∀ M : ℝ, 1 ≤ M → ∀ x y x' y' : Plane, ‖x‖ ≤ M → ‖y‖ ≤ M →
    ‖x'‖ ≤ M → ‖y'‖ ≤ M → ‖x - x'‖ + ‖y - y'‖ ≤ 1 →
    |landscapeValue L 0 1 zero_lt_one x y - landscapeValue L 0 1 zero_lt_one x' y'| ≤
      (U * M) ^ D * (‖x - x'‖ + ‖y - y'‖) ^ (δ / 6)

theorem unit_window (h2 : strong_limit_window_bounds.Stmt)
    {η : Mollifier} {Cw δ cStar G β : ℝ} (hw : 1 ≤ Cw)
    (hg : HasUniformGrowthBounds η Cw δ cStar G) (hβ : 0 < β)
    (hβ' : β ≤ δ / (2 + 2 * cStar)) :
    ∃ D d : ℝ, 0 < D ∧ 0 < d ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Ω → Landscape × LimitHeight), IsStrongLimit η Cw P Z →
      ∃ U : Ω → ℝ, (∀ ω, 1 ≤ U ω) ∧
        (∀ v ≥ 1, P {ω | v < U ω} ≤ ENNReal.ofReal (D * Real.exp (-(v ^ d)))) ∧
        ∀ᵐ ω ∂P, UnitWindow (Z ω).1 (U ω) δ β D := by
  obtain ⟨D,d,hD,hd,h⟩ := h2 η Cw δ cStar G β hw hg hβ hβ'
  refine ⟨D,d,hD,hd,?_⟩
  intro Ω _ P _ Z hZ
  have h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨U, _, hU, ht, hW⟩ := h Ω P Z hZ (Icc 0 1) ordConnected_Icc
    (fun s hs t ht => by linarith [hs.1, ht.2])
  refine ⟨U, hU, ht, ?_⟩
  filter_upwards [hW] with ω hw'
  constructor
  · intro x y
    simpa [gain] using hw'.1 0 1 zero_lt_one h0 h1 x y
  · intro M hM x y x' y' hx hy hx' hy' hdist
    have hM' : 1 / M ≤ 1 := (div_le_iff₀ (by positivity)).2 (by simpa using hM)
    simpa using hw'.2 M 0 1 0 1 zero_lt_one zero_lt_one hM h0 h1 h0 h1
      (by simpa using hM') (by simpa using hM') x y x' y' hx hy hx' hy'
      (by simpa using hdist)

end

private theorem unit_shear (L : Landscape) (e x y : Plane) :
    gain (shearLandscape e L) x y = gain L x (y - e) := by
  unfold gain landscapeGain landscapeValue
  simp only [shearLandscape, ContinuousMap.add_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, zero_smul, one_smul, sub_zero, mul_one]
  rw [show x - (y - e) = (x - y) + e by abel, norm_add_sq_real,
    inner_sub_left, inner_sub_right, real_inner_comm x e, real_inner_comm y e]
  ring

private theorem gain_law {η : Mollifier} {Cw : ℝ} (hw : 1 ≤ Cw)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Ω → Landscape × LimitHeight} (hZ : IsStrongLimit η Cw P Z)
    (x y : Plane) (u : ℝ) :
    P {ω | u ≤ gain (Z ω).1 x y} = ENNReal.ofReal (originTail P (fun ω => (Z ω).1) u) := by
  rw [ofReal_originTail]
  have hm := hZ.choose_spec.2.1
  obtain ⟨htr, hsh⟩ :=
    ((strong_limit_exists_and_fixed_time_properties_holds η Cw hw).2 Ω P Z hZ).2.2.2.2.2
  have hA (x y : Plane) : MeasurableSet {L : Landscape | u ≤ gain L x y} :=
    measurableSet_le measurable_const (WindowProof.measurable_gain_eval 0 1 zero_lt_one x y)
  have he := WindowProof.measure_translate_eq hm (htr 0 x) (hA 0 (y - x))
  simp only [mem_ofPred_eq, gain, WindowProof.gain_translate, add_zero, zero_add, sub_add_cancel] at he
  refine he.trans ?_
  let e := x - y
  have hs : Measurable (shearLandscape e) := by unfold shearLandscape; fun_prop
  let A := {L : Landscape | u ≤ gain L 0 0}
  have heq : P {ω | u ≤ gain (shearLandscape e (Z ω).1) 0 0} =
      P {ω | u ≤ gain (Z ω).1 0 0} := by
    calc
      _ = (P.map (fun ω => shearLandscape e (Z ω).1)) A :=
        (Measure.map_apply (hs.comp hm.fst) (hA 0 0)).symm
      _ = (P.map (fun ω => (Z ω).1)) A := by rw [hsh]
      _ = _ := Measure.map_apply hm.fst (hA 0 0)
  simp only [unit_shear, zero_sub, e, neg_sub] at heq
  simpa only [gain] using heq

private theorem gain_round_error (L : Landscape) (x y x' y' : Plane) {R τ : ℝ}
    (hR : 1 ≤ R) (hτ : 0 < τ) (hτR : τ ≤ 1 / (16 * R))
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hd : ‖x - x'‖ + ‖y - y'‖ ≤ τ)
    (hval : |landscapeValue L 0 1 zero_lt_one x y -
      landscapeValue L 0 1 zero_lt_one x' y'| ≤ 1) :
    gain L x y ≤ gain L x' y' + 2 := by
  have htd : τ * (16 * R) ≤ 1 := (le_div_iff₀ (by positivity)).mp hτR
  have ht1 : τ ≤ 1 := by nlinarith
  have hnorm : ‖(x - y) - (x' - y')‖ ≤ τ := by
    rw [show (x - y) - (x' - y') = (x - x') - (y - y') by abel]
    exact (norm_sub_le _ _).trans hd
  have hsub := (abs_norm_sub_norm_le (x - y) (x' - y')).trans hnorm
  have h₁ : ‖x - y‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
  have h₂ : ‖x' - y'‖ ≤ 2 * R + 1 := by linarith [(abs_le.mp hsub).1]
  have hh := mul_le_mul (abs_le.mp hsub).2
    (show ‖x - y‖ + ‖x' - y'‖ ≤ 5 * R by linarith)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) hτ.le
  unfold gain landscapeGain
  norm_num
  nlinarith only [hh, htd, (abs_le.mp hval).2]

/-- A common spatial mesh bounds all large gains on a disk, up to the window exception. -/
public theorem disk_tail {η : Mollifier} {Cw : ℝ} (hw : 1 ≤ Cw)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Ω → Landscape × LimitHeight} (hZ : IsStrongLimit η Cw P Z)
    {U : Ω → ℝ} {δ β D v R τ : ℝ}
    (hW : ∀ᵐ ω ∂P, UnitWindow (Z ω).1 (U ω) δ β D)
    (hU : ∀ ω, 1 ≤ U ω) (hδ : 0 < δ) (hD : 0 < D) (hR : 1 ≤ R)
    (hτ : 0 < τ) (hτR : τ ≤ 1 / (16 * R)) (hmod : (v * (2 * R)) ^ D * τ ^ (δ / 6) ≤ 1)
    (u : ℝ) :
    P {ω | ∃ x y : Plane, ‖x‖ ≤ R ∧ ‖y‖ ≤ R ∧ u + 2 ≤ gain (Z ω).1 x y} ≤
      P {ω | v < U ω} + ENNReal.ofReal ((20 * R / τ) ^ 4 *
        originTail P (fun ω => (Z ω).1) u) := by
  classical
  have ht : τ ≤ 1 := hτR.trans ((div_le_iff₀ (by positivity)).2 (by linarith))
  obtain ⟨N, f, hN, hf⟩ := WindowProof.plane_mesh R (τ / 4) hR (by positivity) (by linarith)
  let A := ⋃ j : (Fin 2 → Fin N) × (Fin 2 → Fin N), {ω | u ≤ gain (Z ω).1 (f j.1) (f j.2)}
  have hA : P A ≤ ENNReal.ofReal ((20 * R / τ) ^ 4 * originTail P (fun ω => (Z ω).1) u) := by
    apply (measure_iUnion_le _).trans
    simp_rw [gain_law hw P hZ, tsum_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    rw [← pow_add, show (2 + 2 : ℕ) = 4 by decide, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_pow (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hN' : (N : ℝ) ≤ 20 * R / τ := hN.trans_eq (by ring)
    gcongr
    exact ENNReal.toReal_nonneg
  refine (measure_mono_ae (t := {ω | v < U ω} ∪ A) ?_).trans
    ((measure_union_le _ _).trans (add_le_add_right hA _))
  filter_upwards [hW] with ω hwin
  rintro ⟨x,y,hx,hy,hxy⟩
  by_cases hv : v < U ω
  · exact Or.inl hv
  · obtain ⟨i,hi⟩ := hf x hx
    obtain ⟨j,hj⟩ := hf y hy
    have hd : ‖x - f i‖ + ‖y - f j‖ ≤ τ := by linarith
    have hi' : ‖f i‖ ≤ 2 * R := by linarith [(abs_le.mp (abs_norm_sub_norm_le x (f i))).1]
    have hj' : ‖f j‖ ≤ 2 * R := by linarith [(abs_le.mp (abs_norm_sub_norm_le y (f j))).1]
    have hm := hwin.2 (2 * R) (by linarith) x y (f i) (f j)
      (by linarith) (by linarith) hi' hj' (hd.trans ht)
    have hval := hm.trans (le_trans ?_ hmod)
    swap
    · have hUv : U ω ≤ v := le_of_not_gt hv
      have hv₁ := (hU ω).trans hUv
      have hU₀ := zero_le_one.trans (hU ω)
      gcongr
    exact Or.inr (mem_iUnion.mpr ⟨(i,j), by
      have he := gain_round_error (Z ω).1 x y (f i) (f j) hR hτ hτR hx hy hd hval
      change u ≤ gain (Z ω).1 (f i) (f j)
      linarith only [hxy, he]⟩)

end KPZ.MeetingProof
