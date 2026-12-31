module

public import Phi44.Defs.S8a.Symbols
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Four-dimensional momentum integral

For the continuum estimate in `p.fixed`, line 2434, a radial integrable
majorant with respect to the maximum norm gives the logarithmic bound.
-/

open Filter MeasureTheory Set

namespace Phi44.Proofs.Fixed

private noncomputable def radialMajorant (ε r : ℝ) : ℝ :=
  2 * ε / (r ^ 2 * (r ^ 2 + ε))

private theorem radial_weight {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    r ^ 3 * radialMajorant ε r = ε * (2 * r / (r ^ 2 + ε)) := by
  unfold radialMajorant
  field_simp [hr.ne', show r ^ 2 + ε ≠ 0 by positivity]

private theorem radial_integral {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun q : Fin 4 → ℝ => radialMajorant ε ‖q‖) (Metric.ball 0 4) ∧
    (∫ q : Fin 4 → ℝ in Metric.ball 0 4, radialMajorant ε ‖q‖) =
      (4 * volume.real (Metric.ball (0 : Fin 4 → ℝ) 1)) * (ε * Real.log (1 + 16 / ε)) := by
  let f : ℝ → ℝ := fun r => 2 * r / (r ^ 2 + ε)
  have hc : Continuous f := by
    exact (continuous_const.mul continuous_id).div
      (continuous_id.pow 2 |>.add continuous_const) (fun _ => by positivity)
  have hint : IntervalIntegrable f volume 0 4 := hc.intervalIntegrable _ _
  have hio : IntegrableOn (fun r => ε * f r) (Ioo (0 : ℝ) 4) :=
    (hint.1.mono_set Ioo_subset_Ioc_self).const_mul ε
  have hdim : Module.finrank ℝ (Fin 4 → ℝ) = 4 := by simp
  have hlog :
      (∫ r in (0 : ℝ)..4, f r) = Real.log (1 + 16 / ε) := by
    have hd (r : ℝ) : HasDerivAt (fun x => Real.log (x ^ 2 + ε)) (f r) r := by
      have hp := (hasDerivAt_pow 2 r).add_const ε
      convert hp.log (by positivity) using 1
      simp only [f, Nat.cast_ofNat]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hint,
      ← Real.log_div (by positivity) (by positivity)]
    congr 1
    norm_num
    rw [add_div, div_self hε.ne', add_comm]
  constructor
  · rw [integrableOn_fun_norm_addHaar volume, hdim]
    refine (integrableOn_congr_fun (fun r hr => ?_) measurableSet_Ioo).2 hio
    simpa only [smul_eq_mul] using radial_weight hε hr.1
  · let G : ℝ → ℝ := (Iio (4 : ℝ)).indicator (radialMajorant ε)
    have hG : (fun q : Fin 4 → ℝ => G ‖q‖) =
        (Metric.ball (0 : Fin 4 → ℝ) 4).indicator (fun q => radialMajorant ε ‖q‖) := by
      ext q
      simp [G, indicator, Metric.mem_ball, dist_zero_right]
    rw [← integral_indicator measurableSet_ball, ← hG, integral_fun_norm_addHaar volume,
      hdim]
    have hrestrict :
        (∫ r in Ioi (0 : ℝ), r ^ 3 * G r) = ∫ r in Ioo (0 : ℝ) 4, ε * f r := by
      calc
        _ = ∫ r in Ioi (0 : ℝ), (Iio (4 : ℝ)).indicator (fun r => r ^ 3 * radialMajorant ε r) r := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro r _
          simp only [G, indicator]
          split <;> simp
        _ = ∫ r in Ioo (0 : ℝ) 4, r ^ 3 * radialMajorant ε r := by
          rw [setIntegral_indicator measurableSet_Iio, inter_comm (Ioi _), Iio_inter_Ioi]
        _ = _ := setIntegral_congr_fun measurableSet_Ioo fun r hr => radial_weight hε hr.1
    simp only [show (4 : ℕ) - 1 = 3 by decide, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    rw [hrestrict, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4), hlog]
    ring

private theorem min_le_radial {ε a r : ℝ} (hε : 0 < ε) (hr : 0 < r) (ha : r ^ 2 ≤ a) :
    min a⁻¹ (ε / a ^ 2) ≤ radialMajorant ε r := by
  have hs : 0 < r ^ 2 := pow_pos hr _
  have ha' := hs.trans_le ha
  have hsplit : min a⁻¹ (ε / a ^ 2) ≤ min (r ^ 2)⁻¹ (ε / (r ^ 2) ^ 2) :=
    min_le_min (inv_anti₀ hs ha)
      (div_le_div_of_nonneg_left hε.le (pow_pos hs _) (pow_le_pow_left₀ hs.le ha _))
  refine hsplit.trans ?_
  unfold radialMajorant
  by_cases h : r ^ 2 ≤ ε
  · refine (min_le_left _ _).trans ?_
    have hd : 0 < r ^ 2 * (r ^ 2 + ε) := by positivity
    apply (le_div_iff₀ hd).2
    rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    linarith only [h]
  · refine (min_le_right _ _).trans ?_
    apply (div_le_div_iff₀ (pow_pos hs _) (by positivity)).2
    have hh : 0 ≤ ε * (r ^ 2) * (r ^ 2 - ε) := by
      exact mul_nonneg (mul_nonneg hε.le hs.le) (sub_nonneg.mpr (le_of_not_ge h))
    nlinarith only [hh]

/-- The box integral of the symbol majorant in `p.fixed`, line 2434. -/
public theorem momentum_integral_bound :
    ∃ C ≥ (0 : ℝ), ∀ ε ≥ 0,
      IntegrableOn (fun q : Fin 4 → ℝ => min (∑ j, q j ^ 2)⁻¹ (ε / (∑ j, q j ^ 2) ^ 2))
          momentumBox ∧
      (∫ q in momentumBox, min (∑ j, q j ^ 2)⁻¹ (ε / (∑ j, q j ^ 2) ^ 2)) ≤
        C * (ε * Real.log (2 + ε⁻¹)) := by
  let K := 4 * volume.real (Metric.ball (0 : Fin 4 → ℝ) 1)
  have hK : 0 ≤ K := by unfold K Measure.real; positivity
  refine ⟨5 * K, by positivity, fun ε hε => ?_⟩
  rcases hε.eq_or_lt with rfl | hε
  · have hz (q : Fin 4 → ℝ) : min (∑ j, q j ^ 2)⁻¹ (0 / (∑ j, q j ^ 2) ^ 2) = 0 := by
      rw [zero_div, min_eq_right]
      positivity
    simp only [hz, integrableOn_zero, integral_zero, zero_mul, mul_zero, le_refl, and_self]
  let F : (Fin 4 → ℝ) → ℝ := fun q => min (∑ j, q j ^ 2)⁻¹ (ε / (∑ j, q j ^ 2) ^ 2)
  have hmeas : Measurable F := by
    dsimp only [F]
    fun_prop
  have hF (q : Fin 4 → ℝ) : 0 ≤ F q :=
    le_min (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
  have hmajor (q : Fin 4 → ℝ) : F q ≤ radialMajorant ε ‖q‖ := by
    by_cases hq : q = 0
    · simp [hq, F, radialMajorant]
    have hn : 0 < ‖q‖ := norm_pos_iff.mpr hq
    apply min_le_radial hε hn
    have hnorm : ‖q‖ ≤ √(∑ j, q j ^ 2) := by
      apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
      intro j
      have hsum : 0 ≤ ∑ j, q j ^ 2 := by positivity
      rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) hsum, sq_abs]
      exact Finset.single_le_sum (f := fun j => q j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hbox : momentumBox ⊆ Metric.ball (0 : Fin 4 → ℝ) 4 := by
    intro q hq
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 4)]
    intro j
    rw [Real.norm_eq_abs]
    exact (abs_le.mpr (hq j (mem_univ j))).trans_lt Real.pi_lt_four
  obtain ⟨hi, hI⟩ := radial_integral hε
  have hiF : IntegrableOn F (Metric.ball 0 4) := by
    refine hi.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    simpa only [Real.norm_of_nonneg (hF q)] using hmajor q
  refine ⟨hiF.mono_set hbox, ?_⟩
  calc
    (∫ q in momentumBox, F q) ≤ ∫ q in Metric.ball 0 4, F q :=
      setIntegral_mono_set hiF (ae_of_all _ hF) (Eventually.of_forall hbox)
    _ ≤ ∫ q : Fin 4 → ℝ in Metric.ball 0 4, radialMajorant ε ‖q‖ :=
      integral_mono hiF hi hmajor
    _ = K * (ε * Real.log (1 + 16 / ε)) := hI
    _ ≤ 5 * K * (ε * Real.log (2 + ε⁻¹)) := by
      have hpos : 0 < 2 + ε⁻¹ := by positivity
      have hle : Real.log (1 + 16 / ε) ≤ 5 * Real.log (2 + ε⁻¹) := by
        calc
          _ ≤ Real.log (16 * (2 + ε⁻¹)) := by
            apply Real.log_le_log (by positivity)
            rw [div_eq_mul_inv]
            linarith
          _ = 4 * Real.log 2 + Real.log (2 + ε⁻¹) := by
            rw [Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) hpos.ne',
              show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
            norm_num
          _ ≤ _ := by
            have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
              (le_add_of_nonneg_right (inv_nonneg.mpr hε.le) : (2 : ℝ) ≤ 2 + ε⁻¹)
            linarith only [hh]
      calc
        _ ≤ K * (ε * (5 * Real.log (2 + ε⁻¹))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hε.le) hK
        _ = _ := by ring

/-- The representative in the momentum box of a torus frequency. -/
@[expose] public noncomputable def centeredMomentum {N : ℕ} (j : TorusSite N) : Fin 4 → ℝ :=
  fun k => 2 * (Real.pi / N) * ((j k).valMinAbs : ℝ)

private theorem abs_lift_le_half {N : ℕ} [NeZero N] (j : ZMod N) :
    |(j.valMinAbs : ℝ)| ≤ (N : ℝ) / 2 := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have h := ZMod.natAbs_valMinAbs_le j
  have hh : j.valMinAbs.natAbs * 2 ≤ N := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).1 h
  exact (le_div_iff₀ two_pos).2 ((by exact_mod_cast hh) : (j.valMinAbs.natAbs : ℝ) * 2 ≤ N)

public theorem centeredMomentum_mem {N : ℕ} [NeZero N] (j : TorusSite N) :
    centeredMomentum j ∈ momentumBox := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  intro k _
  apply abs_le.mp
  rw [centeredMomentum, abs_mul, abs_of_nonneg (by positivity)]
  calc
    _ ≤ 2 * (Real.pi / (N : ℝ)) * ((N : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left (abs_lift_le_half (j k)) (by positivity)
    _ = _ := by field_simp

private theorem abs_cast_lift_ge_one_of_ne_zero {N : ℕ} {j : ZMod N} (h : j ≠ 0) :
    1 ≤ |(j.valMinAbs : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.add_one_le_iff.mpr (abs_pos.mpr ((ZMod.valMinAbs_eq_zero _).not.mpr h))

/-- The normalized grid sum in line 2434 has the same logarithmic bound
as the continuum integral. The disjoint half-open cells lie in the momentum box. -/
public theorem momentum_grid_bound :
    ∃ C ≥ (0 : ℝ), ∀ (N : ℕ) [NeZero N], ∀ ε ≥ 0,
    (N : ℝ)⁻¹ ^ 4 * (∑ j ∈ Finset.univ.erase (0 : TorusSite N),
      min (∑ k, centeredMomentum j k ^ 2)⁻¹ (ε / (∑ k, centeredMomentum j k ^ 2) ^ 2)) ≤
      C * (ε * Real.log (2 + ε⁻¹)) := by
  classical
  obtain ⟨C, hC, hI⟩ := momentum_integral_bound
  refine ⟨C / Real.pi ^ 4, div_nonneg hC (by positivity), ?_⟩
  intro N _ ε hε
  let s : ℝ := Real.pi / N
  let A (q : Fin 4 → ℝ) := ∑ k, q k ^ 2
  let F (q : Fin 4 → ℝ) := min (A q)⁻¹ (ε / (A q) ^ 2)
  let J := Finset.univ.erase (0 : TorusSite N)
  let lower (j : TorusSite N) (k : Fin 4) := s * ((j k).valMinAbs : ℝ) - s / 2
  let upper (j : TorusSite N) (k : Fin 4) := s * ((j k).valMinAbs : ℝ) + s / 2
  let cell (j : TorusSite N) := Set.pi Set.univ (fun k => Ioc (lower j k) (upper j k))
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hs : 0 < s := by unfold s; positivity
  have hs_le_pi : s ≤ Real.pi := div_le_self Real.pi_pos.le hN1
  have hp (j : TorusSite N) (k : Fin 4) :
      centeredMomentum j k / 2 = s * ((j k).valMinAbs : ℝ) := by
    unfold centeredMomentum s
    ring
  have hsquare (j : TorusSite N) (hj : j ∈ J) : 4 * s ^ 2 ≤ A (centeredMomentum j) := by
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    obtain ⟨k, hk⟩ : ∃ k, j k ≠ 0 := by
      by_contra! h
      exact hj0 (funext h)
    have hpos := abs_cast_lift_ge_one_of_ne_zero hk
    have hq : 2 * s ≤ |centeredMomentum j k| := by
      rw [show centeredMomentum j k = (2 * s) * ((j k).valMinAbs : ℝ) by rfl,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * s)]
      exact le_mul_of_one_le_right (by positivity) hpos
    have hsum : |centeredMomentum j k| ^ 2 ≤ A (centeredMomentum j) := by
      rw [sq_abs]
      exact Finset.single_le_sum (f := fun k => centeredMomentum j k ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    have hsq := pow_le_pow_left₀ (show 0 ≤ 2 * s by positivity) hq 2
    nlinarith only [hsq, hsum]
  have hmeas (j : TorusSite N) : MeasurableSet (cell j) :=
    MeasurableSet.pi finite_univ.countable (fun _ _ => measurableSet_Ioc)
  have hclose (j : TorusSite N) {q : Fin 4 → ℝ} (hq : q ∈ cell j) (k : Fin 4) :
      |q k - centeredMomentum j k / 2| ≤ s / 2 := by
    rw [hp, abs_le]
    have h := hq k (mem_univ k)
    change lower j k < q k ∧ q k ≤ upper j k at h
    dsimp only [lower, upper] at h
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hsub (j : TorusSite N) : cell j ⊆ momentumBox := by
    intro q hq k hk
    apply abs_le.mp
    have hp' := abs_le.mpr (centeredMomentum_mem j k hk)
    have htriangle := abs_sub_le (q k) (centeredMomentum j k / 2) 0
    simp only [sub_zero, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at htriangle
    linarith only [htriangle, hclose j hq k, hp', hs_le_pi]
  have hdis : Set.Pairwise (↑J : Set (TorusSite N)) (fun i j => Disjoint (cell i) (cell j)) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro q hi hj
    obtain ⟨k, hk⟩ : ∃ k, i k ≠ j k := by
      by_contra! h
      exact hij (funext h)
    have hne := ZMod.injective_valMinAbs.ne hk
    have hi' := hi k (mem_univ k)
    have hj' := hj k (mem_univ k)
    change lower i k < q k ∧ q k ≤ upper i k at hi'
    change lower j k < q k ∧ q k ≤ upper j k at hj'
    dsimp only [lower, upper] at hi' hj'
    rcases lt_or_gt_of_ne hne with h | h
    · have h' : (1 : ℝ) + ((i k).valMinAbs : ℝ) ≤ ((j k).valMinAbs : ℝ) := by
        exact_mod_cast (show 1 + (i k).valMinAbs ≤ (j k).valMinAbs by omega)
      linarith only [mul_le_mul_of_nonneg_left h' hs.le, hi'.2, hj'.1]
    · have h' : (1 : ℝ) + ((j k).valMinAbs : ℝ) ≤ ((i k).valMinAbs : ℝ) := by
        exact_mod_cast (show 1 + (j k).valMinAbs ≤ (i k).valMinAbs by omega)
      linarith only [mul_le_mul_of_nonneg_left h' hs.le, hj'.2, hi'.1]
  have hvolume (j : TorusSite N) : volume.real (cell j) = s ^ 4 := by
    unfold Measure.real cell
    rw [Real.volume_pi_Ioc_toReal (fun k => by dsimp only [lower, upper]; linarith only [hs])]
    have hdiff (k : Fin 4) : upper j k - lower j k = s := by unfold upper lower; ring
    simp only [hdiff, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcell_bound (j : TorusSite N) (hj : j ∈ J) {q : Fin 4 → ℝ} (hq : q ∈ cell j) :
      F (centeredMomentum j) ≤ F q := by
    have hApos : 0 < A q := by
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      obtain ⟨k, hk⟩ : ∃ k, j k ≠ 0 := by
        by_contra! h
        exact hj0 (funext h)
      have hqk : q k ≠ 0 := by
        intro hz
        have hclose' := hclose j hq k
        rw [hp, hz, zero_sub, abs_neg, abs_mul, abs_of_pos hs] at hclose'
        have hh := mul_le_mul_of_nonneg_left (abs_cast_lift_ge_one_of_ne_zero hk) hs.le
        linarith only [hclose', hh, hs]
      exact (sq_pos_of_ne_zero hqk).trans_le
        (Finset.single_le_sum (f := fun k => q k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
    have hA : A q ≤ A (centeredMomentum j) := by
      have hk (k : Fin 4) :
          q k ^ 2 ≤ centeredMomentum j k ^ 2 / 2 + s ^ 2 / 2 := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) (hclose j hq k) 2
        rw [sq_abs] at hsq
        nlinarith only [hsq, sq_nonneg (q k - centeredMomentum j k)]
      calc
        A q ≤ ∑ k : Fin 4, (centeredMomentum j k ^ 2 / 2 + s ^ 2 / 2) :=
          Finset.sum_le_sum fun k _ => hk k
        _ = A (centeredMomentum j) / 2 + 2 * s ^ 2 := by
          simp [A, Finset.sum_add_distrib, Finset.sum_div]
          ring
        _ ≤ _ := by linarith only [hsquare j hj]
    exact min_le_min (inv_anti₀ hApos hA)
      (div_le_div_of_nonneg_left hε (pow_pos hApos _) (pow_le_pow_left₀ hApos.le hA _))
  have hF (q : Fin 4 → ℝ) : 0 ≤ F q := by
    have hh : 0 ≤ A q := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact le_min (inv_nonneg.mpr hh) (div_nonneg hε (sq_nonneg _))
  have hUnion : (⋃ j ∈ J, cell j) ⊆ momentumBox :=
    iUnion₂_subset fun j _ => hsub j
  obtain ⟨hIF, hset⟩ := hI ε hε
  have hcells (j : TorusSite N) (hj : j ∈ J) :
      s ^ 4 * F (centeredMomentum j) ≤ ∫ q in cell j, F q := by
    rw [← hvolume, ← smul_eq_mul, ← setIntegral_const]
    have hfinite : volume (cell j) ≠ ⊤ := by
      unfold cell
      rw [Real.volume_pi_Ioc]
      exact (ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top)).ne
    exact setIntegral_mono_on (integrableOn_const hfinite) (hIF.mono_set (hsub j)) (hmeas j)
      (fun q hq => hcell_bound j hj hq)
  have hsum : s ^ 4 * ∑ j ∈ J, F (centeredMomentum j) ≤ C * (ε * Real.log (2 + ε⁻¹)) := by
    calc
      _ ≤ ∑ j ∈ J, ∫ q in cell j, F q := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hcells
      _ = ∫ q in ⋃ j ∈ J, cell j, F q :=
        (integral_biUnion_finset J (fun j _ => hmeas j) hdis (fun j _ => hIF.mono_set (hsub j))).symm
      _ ≤ ∫ q in momentumBox, F q :=
        setIntegral_mono_set hIF (ae_of_all _ hF) (Eventually.of_forall hUnion)
      _ ≤ _ := hset
  change (N : ℝ)⁻¹ ^ 4 * ∑ j ∈ J, F (centeredMomentum j) ≤
    C / Real.pi ^ 4 * (ε * Real.log (2 + ε⁻¹))
  have hp4 : 0 < Real.pi ^ 4 := by positivity
  calc
    _ = (s ^ 4 * ∑ j ∈ J, F (centeredMomentum j)) / Real.pi ^ 4 := by
      unfold s
      rw [div_pow]
      field_simp
    _ ≤ _ := (div_le_div_of_nonneg_right hsum hp4.le).trans_eq (by ring)

end Phi44.Proofs.Fixed
