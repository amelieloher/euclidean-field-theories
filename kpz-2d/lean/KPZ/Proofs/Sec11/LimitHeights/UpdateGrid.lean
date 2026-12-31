module

import KPZ.Proofs.Sec11.LimitMaximum.Anchor
public import KPZ.Proofs.Sec11.LimitHeights.Rescale
public import KPZ.Proofs.Sec11.LimitHeights.Grid
import KPZ.Proofs.Sec11.Kernels.GridCut
import KPZ.Proofs.Sec11.Kernels.Growth
import KPZ.Proofs.Sec11.Kernels.Short

/-! The removal error is small simultaneously at the deterministic mesh points
used in Step 1 of the proof of Theorem 11.1. A mesh of size `T⁻¹` has the required count and tends
to zero. -/

public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.LimitHeights

variable {η : Mollifier} {Cw δ cStar G : ℝ} (B : StationaryScale η Cw)

abbrev updateGrid (M : ℝ) := Fin 2 → Fin (2 * ⌈M / B.T⁻¹⌉₊ + 1)

@[expose] def updateGridPoint (M : ℝ) (i : updateGrid B M) : Plane :=
  gridPoint ⌈M / B.T⁻¹⌉₊ B.T⁻¹ i

private theorem grid_tail (hg : HasUniformGrowthBounds η Cw δ cStar G)
    {S : ℕ → StationaryScale η Cw} (hS : IsJointScaling η (fun n => (S n).toKernelScale))
    {M C d : ℝ} (hM : 1 ≤ M) (hC : 0 ≤ C) (hd : 0 < d)
    (L : ∀ n, updateGrid (S n) M → (S n).Ω → ℝ)
    (hL : ∀ᶠ n in atTop, ∀ i, ∀ z, 0 ≤ z →
      (S n).P {ω | z < |L n i ω|} ≤ ENNReal.ofReal (C * Real.exp (-z))) :
    Tendsto (fun n => (S n).P (⋃ i, {ω | d * (S n).size η (S n).T < |L n i ω|}))
      atTop (𝓝 0) := by
  let c := d * G⁻¹
  have hc : 0 < c := mul_pos hd (inv_pos.mpr (zero_lt_one.trans_le hg.2.2.2.1))
  let D := (10 * M) ^ 2 * C
  let U := fun n => ((S n).T / 2) ^ δ
  have hT : Tendsto (fun n => (S n).T / 2) atTop atTop := by
    simpa only [div_eq_mul_inv] using hS.1.atTop_mul_const (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  have hU : Tendsto U atTop atTop := (tendsto_rpow_atTop hg.1).comp hT
  have hl := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / δ) c hc).comp hU
  have hlim : Tendsto (fun n => D * (U n ^ (2 / δ) * Real.exp (-c * U n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (tendsto_const_nhds (x := D)).mul hl
  have hu : Tendsto (fun n => ENNReal.ofReal (D * (U n ^ (2 / δ) * Real.exp (-c * U n))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hlim
  refine tendsto_const_nhds.squeeze' hu (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hS.1.eventually_ge_atTop 2, hL] with n hn htail
  let W := S n
  let A := W.size η W.T
  have hT₀ : 0 < W.T := by linarith [show 2 ≤ W.T from hn]
  have hpow : U n ^ (2 / δ) = (W.T / 2) ^ (2 : ℕ) := by
    change ((W.T / 2) ^ δ) ^ (2 / δ) = _
    rw [← Real.rpow_mul (by positivity), show δ * (2 / δ) = 2 by field_simp [hg.1.ne']]
    norm_num
  have hA : G⁻¹ * U n ≤ A := KernelEstimates.size_lower W.toKernelScale hg hn
  have hcard : (Fintype.card (updateGrid W M) : ℝ) ≤ (5 * (M * W.T)) ^ 2 := by
    unfold updateGrid
    rw [div_inv_eq_mul]
    exact grid_card_le (one_le_mul_of_one_le_of_one_le hM (by linarith [show 2 ≤ W.T from hn]))
  calc
    _ ≤ ∑ i : updateGrid W M, W.P {ω | d * A < |L n i ω|} :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : updateGrid W M, ENNReal.ofReal (C * Real.exp (-(d * A))) :=
      Finset.sum_le_sum fun i _ => htail i _ (mul_nonneg hd.le (size_pos W _).le)
    _ = ENNReal.ofReal ((Fintype.card (updateGrid W M) : ℝ) * (C * Real.exp (-(d * A)))) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rfl
    _ ≤ ENNReal.ofReal ((5 * (M * W.T)) ^ 2 * (C * Real.exp (-c * U n))) := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul hcard _ (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
      dsimp only [c]
      linarith only [mul_le_mul_of_nonneg_left hA hd.le]
    _ = _ := by rw [hpow]; congr 1; dsimp [D]; ring

private theorem laplace_small (hg : HasUniformGrowthBounds η Cw δ cStar G)
    {S : ℕ → StationaryScale η Cw} (hS : IsJointScaling η (fun n => (S n).toKernelScale))
    {D e : ℝ} (hD : 0 < D) (he : 0 < e) :
    ∀ᶠ n in atTop, 1 / (S n).size η (S n).T ≤ e ∧
      Real.log (D * ((S n).radius η ^ 2)) / (S n).size η (S n).T ≤ e := by
  have hA := KernelEstimates.size_tendsto_atTop hg hS
  have hl : Tendsto (fun n => Real.log ((S n).size η (S n).T) / (S n).size η (S n).T)
      atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hA
  filter_upwards [hA.eventually_ge_atTop (1 / e), hS.1.eventually_ge_atTop 2,
    KernelEstimates.eventually_log_small hg hS hD (half_pos he),
    hl.eventually_lt_const (half_pos he)] with n ha ht hd hl'
  let W := S n
  have hA' := size_pos W W.T
  have ht' : 0 < W.T := by linarith [show 2 ≤ W.T from ht]
  refine ⟨?_, ?_⟩
  · have hh := (div_le_iff₀ he).1 ha
    exact (div_le_iff₀ hA').2 (by simpa only [mul_comm] using hh)
  · rw [KernelEstimates.radius_sq W.toKernelScale η ht'.le, ← mul_assoc,
      Real.log_mul (mul_pos hD ht').ne' hA'.ne', add_div]
    have hh := div_le_div_of_nonneg_right (le_abs_self (Real.log (D * W.T))) hA'.le
    linarith only [hh, hd, hl']

theorem grid_update (hw : 1 ≤ Cw) (hg : HasUniformGrowthBounds η Cw δ cStar G)
    {S : ℕ → StationaryScale η Cw} (hS : IsJointScaling η (fun n => (S n).toKernelScale))
    {M R s t e α : ℝ} (hM : 1 ≤ M) (hR : 0 ≤ R) (hst : s < t) (he : 0 < e) (hα : α ≤ 1) :
    ∃ E : ∀ n, Set (S n).Ω, Tendsto (fun n => (S n).P (E n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ᵐ ω ∂(S n).P, ω ∉ E n →
        spatialWeight (S n) (lag (S n) s) 0 1 ω ≤ ENNReal.ofReal R →
        weightedGain α (fun x y => (S n).gain η s t x y ω) ≤ ENNReal.ofReal R →
        ∀ i : updateGrid (S n) M, let y := updateGridPoint (S n) M i
          ‖y‖ < M + 1 →
          |(S n).heightSlice (lag (S n) t) ω y - maximum (S n) (lag (S n) s) s t ω y| ≤ 2 * e := by
  classical
  obtain ⟨C, hC, hdel⟩ := scaled_deletion (η := η) hw
  have hes : ∀ᶠ n in atTop, 0 < (S n).T ∧ (S n).T * s + 2 ≤ (S n).T * t :=
    ((hS.1.eventually_ge_atTop 1).mono fun _ hn => zero_lt_one.trans_le hn).and
      (KernelEstimates.eventually_admissible _ hS hst)
  let L (n : ℕ) (i : updateGrid (S n) M) :=
    if h : 0 < (S n).T ∧ (S n).T * s + 2 ≤ (S n).T * t then
      (hdel (S n) s t h.1 h.2 (updateGridPoint (S n) M i)).choose
    else fun _ => 0
  let E (n : ℕ) := ⋃ i, {ω | e * (S n).size η (S n).T < |L n i ω|}
  have hL : ∀ᶠ n in atTop, ∀ i z, 0 ≤ z →
      (S n).P {ω | z < |L n i ω|} ≤ ENNReal.ofReal (C * Real.exp (-z)) := by
    filter_upwards [hes] with n hn i z hz
    simp only [L, dite_eq_left hn]
    exact (hdel (S n) s t hn.1 hn.2 (updateGridPoint (S n) M i)).choose_spec.1 z hz
  refine ⟨E, grid_tail hg hS hM hC.le he L hL, ?_⟩
  let N := confineRadius (M + 1) s t R
  let κ := 1 / (4 * (t - s))
  let D := Real.pi * (N ^ 2 + 1 / κ)
  have hk : 0 < κ := by dsimp [κ]; positivity [sub_pos.mpr hst]
  have hD : 0 < D := by dsimp [D]; positivity [Real.pi_pos]
  filter_upwards [hes, laplace_small hg hS hD he] with n hn hd
  let B := S n
  let A := B.size η B.T
  have hid : ∀ᵐ ω ∂B.P, ∀ i : updateGrid B M,
      let y := updateGridPoint B M i
      let f := fun x => Real.exp (A * objective B (lag B s) s t ω y x)
      Integrable f → 0 < (∫ x, f x) →
        B.heightSlice (lag B t) ω y = L n i ω / A + Real.log (B.radius η ^ 2 * ∫ x, f x) / A := by
    apply ae_all_iff.mpr
    intro i
    simp only [L, dite_eq_left hn]
    exact (hdel B s t hn.1 hn.2 (updateGridPoint B M i)).choose_spec.2
  filter_upwards [hid, periodic_ae B (B.T * lag B s), KPZ.stationaryScale_heightSlice_apply_ae B
    (lag B s)]
    with ω hω hper hval hE hW hG i
  dsimp only
  intro hy
  let y := updateGridPoint B M i
  obtain ⟨_, _, hi, hp, hlo, hhi⟩ := attained_laplace B hn.1 hn.2 hst
    (by linarith : 1 ≤ M + 1) hR hα hW hG hper hval (y := y) hy
  have heq := hω i hi hp
  have hr : |L n i ω| ≤ e * A := le_of_not_gt fun h =>
    hE (mem_iUnion.mpr ⟨i, h⟩)
  have hA : 0 < A := size_pos B B.T
  have hdef : |L n i ω / A| ≤ e := by
    rw [abs_div, abs_of_pos hA]
    exact (div_le_iff₀ hA).mpr hr
  have hup : Real.log (Real.pi * B.radius η ^ 2 *
      (N ^ 2 + 1 / (A * κ))) / A ≤ e := by
    have hR₀ := radius_pos B hn.1
    have hf : 0 < Real.pi * B.radius η ^ 2 * (N ^ 2 + 1 / (A * κ)) := by positivity
    refine le_trans (div_le_div_of_nonneg_right (Real.log_le_log hf ?_) hA.le) hd.2
    change Real.pi * B.radius η ^ 2 * (N ^ 2 + 1 / (A * κ)) ≤
      D * B.radius η ^ 2
    calc
      _ ≤ Real.pi * B.radius η ^ 2 * (N ^ 2 + 1 / κ) :=
        mul_le_mul_of_nonneg_left (add_le_add_right
          (one_div_le_one_div_of_le hk (le_mul_of_one_le_left hk.le (size_ge_one B B.T))) _)
          (by positivity)
      _ = _ := by dsimp only [D]; ring
  have hlower : -e ≤ Real.log (B.radius η ^ 2 * ∫ x, Real.exp
      (A * objective B (lag B s) s t ω y x)) / A - maximum B (lag B s) s t ω y := by
    have hh : 1 / A ≤ e := hd.1
    exact (by simpa only [neg_div] using neg_le_neg hh : -e ≤ -1 / A).trans hlo
  rw [heq]
  have hd' := abs_le.mp hdef
  exact abs_le.mpr ⟨by linarith only [hlower, hd'.1], by linarith only [hhi.trans hup, hd'.2]⟩

end KPZ.LimitHeights
