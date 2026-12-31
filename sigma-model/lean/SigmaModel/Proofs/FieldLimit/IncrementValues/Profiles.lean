module

public import SigmaModel.Statements.FieldLimit.Increments
public import SigmaModel.Proofs.Bg.Lattice.Cell.SmoothTranslationVariation
public import SigmaModel.Proofs.Bg.Lattice.Cell.Geometry
public import SigmaModel.Proofs.Loc.History.Translation
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.Floor

/-! Profile changes for the zero-mass comparison in FieldIncrementValues, L8139–L8143. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldIncrementValuesAux

theorem anchor_bv {h : E2 → ℝ} (hh : IsAnchorWeight h) :
    ∃ V : ℝ, IsFieldBV h 1 V ∧ eLpNorm h 1 volume = 1 := by
  have hc := hh.smooth.continuous
  have hcs : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E2) 1)
      (fun x hx => by
        rw [mem_closedBall_zero_iff]
        by_contra hn
        exact hx (hh.support x (lt_of_not_ge hn)))
  have hi : Integrable h := hc.integrable_of_hasCompactSupport hcs
  have hd : ContDiff ℝ 1 h := hh.smooth.of_le (by simp)
  have hdc := hd.continuous_fderiv one_ne_zero
  have hds := hcs.fderiv (𝕜 := ℝ)
  have hdi : Integrable (fderiv ℝ h) := hdc.integrable_of_hasCompactSupport hds
  have hv := (Bg.SmoothTranslationVariation.proof h hd).1 hdi
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E2) 1).exists_bound_of_continuousOn
    hc.continuousOn
  have hbound (x : E2) : ‖h x‖ ≤ max K 0 := by
    by_cases hx : x ∈ Metric.closedBall (0 : E2) 1
    · exact (hK x hx).trans (le_max_left _ _)
    · rw [hh.support x (lt_of_not_ge (fun he => hx (mem_closedBall_zero_iff.mpr he))), norm_zero]
      exact le_max_right _ _
  refine ⟨∫ x, ‖fderiv ℝ h x‖, ⟨hc.measurable, hi,
    hc.memLp_of_hasCompactSupport hcs, integral_nonneg fun _ => norm_nonneg _,
    hh.support, ⟨max K 0, fun x => by simpa [Real.norm_eq_abs] using hbound x⟩, hv⟩, ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hi]
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (hh.nonneg _)]
  rw [hh.integral]
  norm_num

theorem zero_mass_profile {h f : E2 → ℝ} {A V W : ℝ}
    (hh : IsAnchorWeight h) (hb : IsFieldBV h 1 W) (hf : IsFieldBV f A V)
    (hl : eLpNorm f 1 volume ≤ 1) :
    let c := ∫ x, f x
    let g := fun x => f x - c * h x
    |c| ≤ 1 ∧ IsFieldBV g (max A 1) (V + W) ∧
      eLpNorm g 1 volume ≤ 2 ∧ (∫ x, g x) = 0 := by
  dsimp
  obtain ⟨hm, hi, hp, hv, hs, ⟨K, hK⟩, ht⟩ := hf
  obtain ⟨hmh, hih, hph, hw, hsh, ⟨J, hJ⟩, hth⟩ := hb
  let c := ∫ x, f x
  have hc : |c| ≤ 1 := by
    have h := norm_integral_le_integral_norm (μ := volume) f
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg (f _))]
    have he : ENNReal.ofReal (∫ x, ‖f x‖) = eLpNorm f 1 volume := by
      rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_enorm hi]
    rw [he]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hl
  have hg (x : E2) : |f x - c * h x| ≤ K + |c| * J := by
    exact (abs_sub _ _).trans (by rw [abs_mul]; gcongr; exact hK x; exact hJ x)
  refine ⟨hc, ⟨hm.sub (measurable_const.mul hmh), hi.sub (hih.const_mul c),
    hp.sub (hph.const_smul c), add_nonneg hv hw, ?_, ⟨_, hg⟩, ?_⟩, ?_, ?_⟩
  · intro x hx
    change f x - c * h x = 0
    rw [hs x ((le_max_left _ _).trans_lt hx), hsh x ((le_max_right _ _).trans_lt hx)]
    ring
  · intro a
    have hd : Integrable (fun x => |f (x + a) - f x|) :=
      ((hi.comp_add_right a).sub hi).abs
    have he : Integrable (fun x => |h (x + a) - h x|) :=
      ((hih.comp_add_right a).sub hih).abs
    calc
      _ ≤ ∫ x, |f (x + a) - f x| + |c| * |h (x + a) - h x| := by
        apply integral_mono (((hi.sub (hih.const_mul c)).comp_add_right a).sub
          (hi.sub (hih.const_mul c))).abs (hd.add (he.const_mul _))
        intro x
        change |f (x + a) - c * h (x + a) - (f x - c * h x)| ≤
          |f (x + a) - f x| + |c| * |h (x + a) - h x|
        rw [show f (x + a) - c * h (x + a) - (f x - c * h x) =
          (f (x + a) - f x) - c * (h (x + a) - h x) by ring]
        exact (abs_sub _ _).trans_eq (by rw [abs_mul])
      _ ≤ _ := by
        rw [integral_add hd (he.const_mul _), integral_const_mul]
        have h1 := ht a
        have h2 := mul_le_mul_of_nonneg_left (hth a) (abs_nonneg c)
        have h3 := mul_le_mul_of_nonneg_right hc (mul_nonneg hw (norm_nonneg a))
        nlinarith
  · have hh1 : eLpNorm h 1 volume = 1 := by
      rw [eLpNorm_one_eq_lintegral_enorm hih.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_enorm hih]
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (hh.nonneg _)]
      rw [hh.integral]
      norm_num
    refine (eLpNorm_sub_le (μ := volume) (f := f) (g := fun x => c * h x)
      (p := 1) le_rfl).trans ?_
    rw [show (fun x => c * h x) = c • h from rfl, eLpNorm_const_smul, hh1, mul_one]
    have he : ‖c‖ₑ ≤ 1 := by
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_one.mpr hc
    exact (add_le_add hl he).trans_eq (by norm_num)
  · rw [integral_sub hi (hih.const_mul c), integral_const_mul, hh.integral]
    ring

/-- Affine change of variables on the plane, including the Jacobian. -/
theorem planar_affine_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E2 → E) {d : ℝ} (hd : 0 < d) (u : E2) :
    (∫ y, d ^ 2 • F (d • (y - u))) = ∫ x, F x := by
  rw [integral_smul]
  have ht := integral_add_right_eq_self (μ := (volume : Measure E2))
    (fun y => F (d • y)) (-u)
  simp only [← sub_eq_add_neg] at ht
  rw [ht, Measure.integral_comp_smul_of_nonneg volume F d (hR := hd.le),
    finrank_euclideanSpace_fin, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hd.ne'), one_smul]

/-- A bounded measurable test supported in a ball is in every Lp. -/
theorem memLp_of_bounded_support {f : E2 → ℝ} (hm : Measurable f) {A K : ℝ}
    (hs : ∀ y, A < ‖y‖ → f y = 0) (hb : ∀ y, ‖f y‖ ≤ K) (p : ℝ≥0∞) :
    MemLp f p volume := by
  let S := Metric.closedBall (0 : E2) A
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have : IsFiniteMeasure ((volume : Measure E2).restrict S) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact (isCompact_closedBall (0 : E2) A).measure_lt_top⟩
  have hbound : MemLp f p ((volume : Measure E2).restrict S) :=
    MemLp.of_bound hm.aestronglyMeasurable K (ae_of_all _ hb)
  have h : MemLp (S.indicator f) p (volume : Measure E2) :=
    (memLp_indicator_iff_restrict hS).mpr hbound
  have he : S.indicator f = f := by
    funext y
    by_cases hy : y ∈ S
    · simp [hy]
    · rw [Set.indicator_of_notMem hy, hs y]
      exact lt_of_not_ge (fun hz => hy (mem_closedBall_zero_iff.mpr hz))
  rwa [he] at h

/-- Variation and mass of the scaled, shifted density. -/
theorem affine_profile {f : E2 → ℝ} {A V d : ℝ} (hf : IsFieldBV f A V)
    (hd : 1 ≤ d) (hA : A ≤ d) {u : E2} (hu : ‖u‖ ≤ 1) :
    let g := fun y : E2 => d ^ 2 * f (d • (y - u))
    IsFieldBV g 2 (d * V) ∧ eLpNorm g 1 volume = eLpNorm f 1 volume ∧
      (∫ y, g y) = ∫ x, f x := by
  obtain ⟨hm, hi, hp, hv, hs, ⟨K, hK⟩, ht⟩ := hf
  have hd' : 0 < d := by linarith
  let g := fun y : E2 => d ^ 2 * f (d • (y - u))
  have hg : Measurable g := measurable_const.mul (hm.comp (by fun_prop))
  have hgs : ∀ y, 2 < ‖y‖ → g y = 0 := by
    intro y hy
    have hnorm := norm_add_le (y - u) u
    rw [sub_add_cancel] at hnorm
    have hbig : A < ‖d • (y - u)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd']
      nlinarith
    simp only [g, hs _ hbig, mul_zero]
  have hgb (y : E2) : ‖g y‖ ≤ d ^ 2 * K := by
    simp only [g, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg d)]
    exact mul_le_mul_of_nonneg_left (hK _) (sq_nonneg _)
  have hgLp (p : ℝ≥0∞) : MemLp g p volume := memLp_of_bounded_support hg hgs hgb p
  have hgi := memLp_one_iff_integrable.mp (hgLp 1)
  refine ⟨⟨hg, hgi, hgLp 2, by positivity, hgs,
    ⟨d ^ 2 * K, fun y => by exact hgb y⟩, ?_⟩, ?_, ?_⟩
  · intro a
    have he (y : E2) : |g (y + a) - g y| =
        d ^ 2 • |f (d • (y - u) + d • a) - f (d • (y - u))| := by
      dsimp [g]
      rw [show y + a - u = y - u + a by abel, smul_add, ← mul_sub, abs_mul,
        abs_of_nonneg (sq_nonneg d)]
    change (∫ y, |g (y + a) - g y|) ≤ _
    simp_rw [he]
    rw [planar_affine_integral (fun x => |f (x + d • a) - f x|) hd' u]
    exact (ht (d • a)).trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd']; ring)
  · rw [eLpNorm_one_eq_lintegral_enorm hgi.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hgi,
      ← ofReal_integral_norm_eq_lintegral_enorm hi]
    congr 1
    simp_rw [show ∀ y, ‖g y‖ = d ^ 2 • ‖f (d • (y - u))‖ from fun y => by
      simp [g, Real.norm_eq_abs, smul_eq_mul]]
    exact planar_affine_integral (fun x => ‖f x‖) hd' u
  · exact planar_affine_integral f hd' u

/-- A test of mass zero carried by the zero cell has a zero level average. -/
theorem zero_coarse {n R L k : ℕ} {β B : ℝ} {S : ℕ → ℝ} {f : E2 → ℝ}
    (hm : ∫ x, f x = 0)
    (hs : ∀ x, x ∉ Bg.gridCell 0 1 0 → f x = 0)
    (q : Config (Site R R) n) (hL : 0 < (L : ℝ)) :
    fieldLevelAverage L β ((L : ℝ) ^ k) B S k f q = 0 := by
  have hw (z : Lattice) : fieldWeight 1 f z = 0 := by
    unfold fieldWeight Bg.cellMass
    by_cases hz : z = 0
    · subst z
      rw [← integral_indicator (Bg.Cell.measurableSet_gridCell 0 1 0)]
      convert hm using 1
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ Bg.gridCell 0 1 0
      · simp [hx]
      · rw [Set.indicator_of_notMem hx, hs x hx]
    · apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      exact hs x (fun h => Set.disjoint_left.mp
        (Bg.Cell.disjoint_gridCell 0 zero_lt_one hz) hx h)
  unfold fieldLevelAverage
  rw [div_self (pow_ne_zero _ hL.ne')]
  simp only [hw, zero_smul, tsum_zero, smul_zero]

/-- Measurable microscopic read. -/
theorem measurable_rescaledSite (R : ℕ) (r : ℝ) : Measurable (rescaledSite R r) := by
  have hf (i : Fin 2) : Measurable fun x : E2 => ((⌊r * x i⌋ : ℤ) : ZMod R) :=
    (measurable_of_countable fun k : ℤ => (k : ZMod R)).comp
      (Int.measurable_floor.comp (by fun_prop))
  exact (hf 0).prodMk (hf 1)

theorem integrable_spin {n R : ℕ} [NeZero R] {f : E2 → ℝ} (hf : Integrable f)
    (r c : ℝ) (q : Config (Site R R) n) :
    Integrable fun x => f x • (c • (q (rescaledSite R r x) : Amb n)) := by
  have hq := measurable_subtype_coe.comp
    ((measurable_of_countable q).comp (measurable_rescaledSite R r))
  refine (hf.abs.mul_const |c|).mono
    (hf.1.smul (hq.const_smul c).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  simp [norm_smul]

theorem continuous_value {n R : ℕ} [NeZero R] {f : E2 → ℝ} (hf : Integrable f)
    (β r B : ℝ) : Continuous (fieldSpinValue (R := R) (n := n) β r B f) := by
  let c := Real.sqrt (β / mobilityScale n β B)
  change Continuous (fun q : Config (Site R R) n =>
    ∫ x, f x • (c • (q (rescaledSite R r x) : Amb n)))
  refine continuous_of_dominated (bound := fun x => |f x| * |c|) ?_ ?_
    (hf.abs.mul_const _) ?_
  · exact fun q => (integrable_spin hf r c q).aestronglyMeasurable
  · intro q
    exact ae_of_all _ fun x => by simp [norm_smul]
  · exact ae_of_all _ fun x => by fun_prop

/-- A rescaled and translated profile reads exactly the same spins. -/
theorem affine_spinValue {n R : ℕ} [NeZero R] (β r B' d : ℝ)
    (hd : 0 < d) (u : E2) (z : ℤ) (hz : ∀ i, (r * d) * u i = z)
    (f : E2 → ℝ) (q : Config (Site R R) n) :
    let g := fun y : E2 => d ^ 2 * f (d • (y - u))
    let q' : Config (Site R R) n := fun a => q (a - ((z : ZMod R), (z : ZMod R)))
    fieldSpinValue β (r * d) B' g q' =
      Real.sqrt (β / mobilityScale n β B') • ∫ x, f x • (q (rescaledSite R r x) : Amb n) := by
  dsimp only
  unfold fieldSpinValue rescaledField
  have hsite (y : E2) :
      rescaledSite R (r * d) y - ((z : ZMod R), (z : ZMod R)) =
        rescaledSite R r (d • (y - u)) := by
    have he (i : Fin 2) : ⌊r * d * y i⌋ - z = ⌊r * (d • (y - u)) i⌋ := by
      have harg : r * d * y i = r * (d • (y - u)) i + (z : ℝ) := by
        change r * d * y i = r * (d * (y i - u i)) + (z : ℝ)
        rw [← hz i]
        ring
      rw [harg, Int.floor_add_intCast, add_sub_cancel_right]
    apply Prod.ext
    · change (⌊r * d * y 0⌋ : ZMod R) - (z : ZMod R) = _
      rw [← Int.cast_sub, he 0]
      rfl
    · change (⌊r * d * y 1⌋ : ZMod R) - (z : ZMod R) = _
      rw [← Int.cast_sub, he 1]
      rfl
  simp_rw [hsite, mul_smul]
  rw [planar_affine_integral (fun x => f x •
    (Real.sqrt (β / mobilityScale n β B') • (q (rescaledSite R r x) : Amb n))) hd u]
  simp_rw [smul_comm (f _) (Real.sqrt (β / mobilityScale n β B'))]
  rw [integral_smul]

/-- Translation preserves the microscopic law. -/
theorem translate_law {n R : ℕ} [NeZero R] (hn : 3 ≤ n) (β : ℝ) (a : Site R R) :
    MeasurePreserving (fun (q : Config (Site R R) n) x => q (x - a))
      (torusLaw β R R n) (torusLaw β R R n) := by
  have h := LocMicroscopicTranslation.proof n hn (Periods.square R R) β (-a)
  change (periodLaw (Bg.reduceSite R R) n β).map
    (fun q x => q (x + -a)) = periodLaw (Bg.reduceSite R R) n β at h
  rw [periodLaw_reduceSite] at h
  exact ⟨Measurable.of_eval fun _ => measurable_pi_apply _, by simpa [sub_eq_add_neg] using h⟩

/-- A zero-mass test supported near the origin is shifted into the zero cell. -/
theorem centered_profile_support {f : E2 → ℝ} {A d : ℝ}
    (hs : ∀ x, A < ‖x‖ → f x = 0) (hd : 0 < d) (hA : A < d / 2)
    (u : E2) (hu : ∀ i, u i = 1 / 2) :
    ∀ y, y ∉ Bg.gridCell 0 1 0 → d ^ 2 * f (d • (y - u)) = 0 := by
  intro y hy
  by_contra hn
  have hnorm : ‖d • (y - u)‖ ≤ A := le_of_not_gt fun h =>
    hn (by rw [hs _ h, mul_zero])
  apply hy
  rw [Bg.Cell.mem_gridCell_iff 0 y zero_lt_one 0]
  intro i
  simp only [PiLp.zero_apply, sub_zero, div_one, Pi.zero_apply]
  rw [Int.floor_eq_iff]
  norm_num
  have hc := PiLp.norm_apply_le (d • (y - u)) i
  change |d * (y i - u i)| ≤ ‖d • (y - u)‖ at hc
  rw [hu, abs_mul, abs_of_pos hd] at hc
  have hh := (le_div_iff₀ hd).2 (by nlinarith [hc.trans hnorm] :
    |y i - 1 / 2| * d ≤ A)
  have hlt : |y i - 1 / 2| < 1 / 2 := hh.trans_lt ((div_lt_iff₀ hd).2 (by linarith))
  have := abs_lt.mp hlt
  constructor <;> linarith

/-- The level-zero cell average reads exactly the microscopic spin field. -/
theorem level_zero_value {n R : ℕ} [NeZero R] (L : ℕ) {β r B : ℝ}
    (hβ : β ≠ 0) (hr : 0 < r) {S : ℕ → ℝ} (hS : S 0 = β)
    {f : E2 → ℝ} (hf : Integrable f) (q : Config (Site R R) n) :
    fieldLevelAverage L β r B S 0 f q = fieldSpinValue β r B f q := by
  classical
  let a := Real.sqrt (β / mobilityScale n β B)
  have hs : mobAmplitude n β (S 0) = 1 := by
    rw [hS, mobAmplitude, spinAmplitude, div_self hβ, Real.one_rpow]
  have hsq (z : Site R R) : square z 1 = {z} := by
    simp [square]
  unfold fieldLevelAverage
  simp only [pow_zero, hs, mul_one, hsq, mobMean, Finset.card_singleton, Nat.cast_one,
    inv_one, one_smul, Finset.sum_singleton]
  change a • (∑' z : Lattice, fieldWeight (1 / r) f z •
    (q (fieldCorner R R 1 z) : Amb n)) = _
  let G : E2 → Amb n := fun x => f x • (a • (q (rescaledSite R r x) : Amb n))
  have hG := integrable_spin hf r a q
  have hg := hasSum_integral_iUnion
    (Bg.Cell.measurableSet_gridCell (0 : E2) (1 / r))
    (Bg.Cell.disjoint_gridCell 0 (one_div_pos.mpr hr)) hG.integrableOn
  rw [Bg.Cell.iUnion_gridCell 0 (one_div_pos.mpr hr), Measure.restrict_univ] at hg
  have he (z : Lattice) :
      (∫ x in Bg.gridCell 0 (1 / r) z, G x) =
        a • (fieldWeight (1 / r) f z • (q (fieldCorner R R 1 z) : Amb n)) := by
    have hsite (x : E2) (hx : x ∈ Bg.gridCell 0 (1 / r) z) :
        rescaledSite R r x = fieldCorner R R 1 z := by
      have h := (Bg.Cell.mem_gridCell_iff 0 x (one_div_pos.mpr hr) z).mp hx
      simp only [PiLp.zero_apply, sub_zero, div_div_eq_mul_div, div_one] at h
      have he' (i : Fin 2) : ⌊r * x i⌋ = z i := by simpa [mul_comm] using h i
      unfold rescaledSite fieldCorner
      change ((⌊r * x 0⌋ : ZMod R), (⌊r * x 1⌋ : ZMod R)) =
        (((1 * z 0 : ℤ) : ZMod R), ((1 * z 1 : ℤ) : ZMod R))
      simp [he']
    calc
      _ = ∫ x in Bg.gridCell 0 (1 / r) z, f x •
          (a • (q (fieldCorner R R 1 z) : Amb n)) := by
        apply setIntegral_congr_fun (Bg.Cell.measurableSet_gridCell 0 _ _)
        intro x hx
        simp [G, hsite x hx]
      _ = _ := by rw [integral_smul_const, smul_comm]; rfl
  change HasSum (fun z : Lattice => ∫ x in Bg.gridCell 0 (1 / r) z, G x)
    (∫ x, G x) at hg
  simp_rw [he] at hg
  change _ = ∫ x, G x
  rw [← hg.tsum_eq, tsum_const_smul'']

end SigmaModel.FieldIncrementValuesAux
