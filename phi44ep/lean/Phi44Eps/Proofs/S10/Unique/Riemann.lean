module

public import Phi44Eps.Proofs.S10.Calculus.Localize
public import Phi44Eps.Defs.P1a.Scaling
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Phi44Eps.Proofs.S10.ZeroSourceForm.Grid
import Phi44Eps.Proofs.S10.Unique.Tests

/-!
# Riemann sums of products of functions in `C_c(ℝ³)`

Paper `paper/phi44eps.tex`, lines 3420–3423 and 3536. The midpoint rule of (e.fix.zero) needs two derivatives. For `q₁, …, q_m ∈ C_c(ℝ³)` the sums `R⁻³ ∑_x ∏ q_i(x/R + z_i)` converge to `∫ ∏ q_i(a + z_i) da`, uniformly in
the configuration `z`, since the functions are uniformly continuous. The cells are those of `Phi44Eps.Proofs.S10.ZeroSourceForm.Grid`, and the proof follows `midpoint_bound` there.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FixedUnique

private theorem finite_near {R : ℝ} (hR : 0 < R) (b : Space) (r : ℝ) : {x : Site | ‖scaledSite R x - b‖ ≤ r}.Finite := by
  let L : ℤ := ⌈R * (r + ‖b‖)⌉
  refine (Set.Finite.pi' (fun _ : Fin 3 => Set.finite_Icc (-L) L)).subset ?_
  intro x hx k
  have hx' : ‖scaledSite R x‖ ≤ r + ‖b‖ := calc
    _ = ‖(scaledSite R x - b) + b‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left hx _)
  have hc := (PiLp.norm_apply_le (scaledSite R x) k).trans hx'
  change ‖R⁻¹ * (x k : ℝ)‖ ≤ _ at hc
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hR)] at hc
  have h : |(x k : ℝ)| ≤ R * (r + ‖b‖) := by rwa [inv_mul_le_iff₀ hR] at hc
  have h' := abs_le.mp (h.trans (Int.le_ceil (R * (r + ‖b‖))))
  exact ⟨by exact_mod_cast h'.1, by exact_mod_cast h'.2⟩

private theorem cell_bound {R : ℝ} (hR : 0 < R) {f : Space → ℝ} (hf : Continuous f) {δ : ℝ} (hd : ∀ a c, ‖a - c‖ ≤ 2 / R → |f a - f c| ≤ δ) (x : Site) :
    ‖R ^ (-3 : ℝ) * f (scaledSite R x) - ∫ y in ZeroSourceForm.gridCell R x, f y‖ ≤ δ * R ^ (-3 : ℝ) := by
  let S := ZeroSourceForm.gridCell R x
  have hv : volume S = ENNReal.ofReal (R ^ (-3 : ℝ)) := ZeroSourceForm.gridCell_volume hR x
  have hvr : (volume : Measure Space).real S = R ^ (-3 : ℝ) := by
    rw [Measure.real, hv, ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _)]
  have hS : S ⊆ Metric.closedBall (scaledSite R x) (2 / R) := fun y hy => by
    simpa [Metric.mem_closedBall, dist_eq_norm] using ZeroSourceForm.gridCell_dist hR x hy
  have hi {g : Space → ℝ} (hg : Continuous g) : IntegrableOn g S := (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set hS
  have he : (∫ y in S, (f (scaledSite R x) - f y)) = R ^ (-3 : ℝ) * f (scaledSite R x) - ∫ y in S, f y := by
    rw [integral_sub (hi continuous_const) (hi hf), integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, ← Measure.real_def, hvr]
  rw [← he, ← hvr]
  refine norm_setIntegral_le_of_norm_le_const (by rw [hv]; exact ENNReal.ofReal_lt_top) fun y hy => ?_
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact hd _ _ (ZeroSourceForm.gridCell_dist hR x hy)

/-- The Riemann sum of a function with a support of radius `r`, by its oscillation `δ` at the distance `2/R`. -/
private theorem riemann_bound {R : ℝ} (hR : 1 ≤ R) {f : Space → ℝ} (hf : Continuous f) (b : Space) {r : ℝ} (hs : ∀ y, r < ‖y - b‖ → f y = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ a c, ‖a - c‖ ≤ 2 / R → |f a - f c| ≤ δ) :
    |R ^ (-3 : ℝ) * ∑' x : Site, f (scaledSite R x) - ∫ y, f y| ≤ δ * (volume : Measure Space).real (Metric.closedBall 0 (r + 4)) := by
  classical
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  let s := (finite_near hR0 b (r + 2)).toFinset
  let U := ⋃ x ∈ s, ZeroSourceForm.gridCell R x
  have hb2 : 2 / R ≤ 2 := (div_le_iff₀ hR0).mpr (by linarith)
  have hmem (x : Site) : x ∈ s ↔ ‖scaledSite R x - b‖ ≤ r + 2 := Set.Finite.mem_toFinset _
  have hx0 (x : Site) (hx : x ∉ s) : f (scaledSite R x) = 0 := hs _ (by have := not_le.mp (fun h => hx ((hmem x).mpr h)); linarith)
  have hU : U ⊆ Metric.closedBall b (r + 4) := by
    intro y hy
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 := ZeroSourceForm.gridCell_dist hR0 x hy
    have h2 := (hmem x).mp hx
    calc ‖y - b‖ = ‖(y - scaledSite R x) + (scaledSite R x - b)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hz (y : Space) (hy : y ∉ U) : f y = 0 := by
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (show y ∈ ⋃ x : Site, ZeroSourceForm.gridCell R x by rw [ZeroSourceForm.gridCell_cover hR0]; trivial)
    have hxs : x ∉ s := fun hs => hy (Set.mem_iUnion₂.mpr ⟨x, hs, hx⟩)
    have h1 := not_le.mp (fun h => hxs ((hmem x).mpr h))
    have h2 := ZeroSourceForm.gridCell_dist hR0 x hx
    refine hs y ?_
    have ht : ‖scaledSite R x - b‖ ≤ ‖y - scaledSite R x‖ + ‖y - b‖ := by
      calc _ = ‖(scaledSite R x - y) + (y - b)‖ := by rw [sub_add_sub_cancel]
        _ ≤ _ := by rw [norm_sub_rev y (scaledSite R x)]; exact norm_add_le _ _
    linarith
  have hfc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall b r) fun y hy => by
    by_contra hn
    exact hy (hs y (by simpa [Metric.mem_closedBall, dist_eq_norm] using hn))
  have hfi : Integrable f volume := hf.integrable_of_hasCompactSupport hfc
  have hdis : Set.PairwiseDisjoint (↑s : Set Site) (ZeroSourceForm.gridCell R) := fun _ _ _ _ h => ZeroSourceForm.gridCell_disjoint hR0 h
  have hmeasure : (volume : Measure Space) U = ∑ x ∈ s, ENNReal.ofReal (R ^ (-3 : ℝ)) := by
    rw [measure_biUnion_finset hdis (fun x _ => ZeroSourceForm.gridCell_measurable R x)]
    exact sum_congr rfl fun x _ => ZeroSourceForm.gridCell_volume hR0 x
  have hvol : ∑ x ∈ s, R ^ (-3 : ℝ) ≤ (volume : Measure Space).real (Metric.closedBall 0 (r + 4)) := by
    have h := measure_mono hU (μ := (volume : Measure Space))
    rw [hmeasure, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.rpow_nonneg hR0.le _), Measure.addHaar_closedBall_center (volume : Measure Space) b] at h
    have ht := ENNReal.toReal_mono (measure_closedBall_lt_top (μ := (volume : Measure Space)) (x := 0) (r := r + 4)).ne h
    rwa [ENNReal.toReal_ofReal (sum_nonneg fun _ _ => Real.rpow_nonneg hR0.le _)] at ht
  have hi : ∫ y, f y = ∑ x ∈ s, ∫ y in ZeroSourceForm.gridCell R x, f y := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, integral_biUnion_finset s (fun x _ => ZeroSourceForm.gridCell_measurable R x) hdis (fun _ _ => hfi.integrableOn)]
  rw [tsum_eq_sum hx0, hi, mul_sum, ← sum_sub_distrib]
  calc _ ≤ ∑ x ∈ s, ‖R ^ (-3 : ℝ) * f (scaledSite R x) - ∫ y in ZeroSourceForm.gridCell R x, f y‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ s, δ * R ^ (-3 : ℝ) := sum_le_sum fun x _ => cell_bound hR0 hf hd x
    _ = δ * ∑ x ∈ s, R ^ (-3 : ℝ) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hvol hδ

/-- The oscillation of a product of bounded functions. -/
private theorem abs_prod_sub_le {ι : Type*} (s : Finset ι) {u v : ι → ℝ} {M δ : ℝ} (hM : 1 ≤ M) (hu : ∀ i, |u i| ≤ M) (hv : ∀ i, |v i| ≤ M) (h : ∀ i, |u i - v i| ≤ δ) :
    |∏ i ∈ s, u i - ∏ i ∈ s, v i| ≤ #s * M ^ #s * δ := by
  classical
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hδ : 0 ≤ δ := (abs_nonneg _).trans (h i)
    have h1 : |∏ i ∈ s, v i| ≤ M ^ #s := by
      rw [abs_prod]
      exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hv j).trans_eq (by rw [prod_const])
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi]
    calc |u i * ∏ i ∈ s, u i - v i * ∏ i ∈ s, v i| = |u i * (∏ i ∈ s, u i - ∏ i ∈ s, v i) + (u i - v i) * ∏ i ∈ s, v i| := by ring_nf
      _ ≤ |u i| * |∏ i ∈ s, u i - ∏ i ∈ s, v i| + |u i - v i| * |∏ i ∈ s, v i| := (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ M * (#s * M ^ #s * δ) + δ * M ^ #s := add_le_add (mul_le_mul (hu i) ih (abs_nonneg _) hM0) (mul_le_mul (h i) h1 (abs_nonneg _) hδ)
      _ ≤ M * (#s * M ^ #s * δ) + M * (δ * M ^ #s) := add_le_add_right (le_mul_of_one_le_left (by positivity) hM) _
      _ = _ := by push_cast; ring

/-- A common bound of finitely many functions in `C_c(ℝ³)`. -/
theorem exists_tuple_bound {m : ℕ} {q : Fin m → Space → ℝ} (hq : ∀ i, IsCc (q i)) : ∃ M : ℝ, 1 ≤ M ∧ ∀ i z, |q i z| ≤ M := by
  choose a M ha hM h1 h2 using fun i => exists_cube (hq i)
  exact ⟨1 + ∑ i, M i, le_add_of_nonneg_right (sum_nonneg fun i _ => hM i), fun i z =>
    (h2 i z).trans ((single_le_sum (fun j _ => hM j) (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))⟩

/-- **Riemann sums, uniformly in the configuration.** -/
theorem exists_riemann {m : ℕ} (hm : 0 < m) {q : Fin m → Space → ℝ} (hq : ∀ i, IsCc (q i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ R : ℝ, r ≤ R → ∀ z : Fin m → Space, |R ^ (-3 : ℝ) * ∑' x : Site, ∏ i, q i (scaledSite R x + z i) - KernelNorm.tupleInt q z| ≤ δ := by
  obtain ⟨M, hM, hqM⟩ := exists_tuple_bound hq
  let i₀ : Fin m := ⟨0, hm⟩
  obtain ⟨r₀, hr₀⟩ := (hq i₀).2.isBounded.subset_closedBall (0 : Space)
  set V := (volume : Measure Space).real (Metric.closedBall 0 (r₀ + 4)) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set η := δ / (m * M ^ m * (V + 1)) with hη
  have hM0 : 0 < M := one_pos.trans_le hM
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hη0 : 0 < η := by positivity
  have huc (i : Fin m) : ∃ d > (0 : ℝ), ∀ a c, dist a c < d → dist (q i a) (q i c) < η := Metric.uniformContinuous_iff.1 ((hq i).2.uniformContinuous_of_continuous (hq i).1) η hη0
  choose d hd hdq using huc
  obtain ⟨r, hr⟩ : ∃ r : ℝ, ∀ i, 4 / d i ≤ r := ⟨∑ i, 4 / d i, fun i => single_le_sum (f := fun i => 4 / d i) (fun j _ => (div_pos (by norm_num) (hd j)).le) (mem_univ i)⟩
  refine ⟨max 1 r, le_max_left _ _, fun R hR z => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hosc (a c : Space) (hac : ‖a - c‖ ≤ 2 / R) : |∏ i, q i (a + z i) - ∏ i, q i (c + z i)| ≤ m * M ^ m * η := by
    refine (abs_prod_sub_le univ hM (fun i => hqM i _) (fun i => hqM i _) fun i => ?_).trans_eq (by rw [card_univ, Fintype.card_fin])
    refine (hdq i (a + z i) (c + z i) ?_).le
    rw [dist_add_right, dist_eq_norm]
    refine hac.trans_lt ?_
    have h1 := (hr i).trans ((le_max_right _ _).trans hR)
    rw [div_le_iff₀ (hd i)] at h1
    rw [div_lt_iff₀ hR0]
    linarith
  have key := riemann_bound hR1 (f := fun a => ∏ i, q i (a + z i)) (continuous_finsetProd _ fun i _ => (hq i).1.comp (by fun_prop)) (-z i₀) (r := r₀) (fun y hy => ?_) (by positivity) hosc
  · refine key.trans ?_
    calc m * M ^ m * η * V ≤ m * M ^ m * η * (V + 1) := by gcongr; linarith
      _ = δ := by rw [hη]; field_simp
  · refine prod_eq_zero (mem_univ i₀) (image_eq_zero_of_notMem_tsupport fun h => ?_)
    have h1 := mem_closedBall_zero_iff.1 (hr₀ h)
    rw [sub_neg_eq_add] at hy
    linarith

/-- A tuple of functions in `C_c(ℝ³)`. -/
theorem isTuple {m : ℕ} {q : Fin m → Space → ℝ} (hq : ∀ i, IsCc (q i)) (j : Fin m) : ∃ M : ℝ, KernelNorm.IsTuple q j M := by
  obtain ⟨M, hM, h⟩ := exists_tuple_bound hq
  exact ⟨M, fun i => (hq i).1, hM, h, (hq j).1.integrable_of_hasCompactSupport (hq j).2⟩

end Phi44Eps.Proofs.FixedUnique
