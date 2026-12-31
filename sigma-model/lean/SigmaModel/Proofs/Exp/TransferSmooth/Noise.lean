module

public import SigmaModel.Proofs.Exp.TransferSmooth.FieldTransport
public import SigmaModel.Proofs.Exp.TransferSmooth.FieldGaussian

/-! The Gaussian change of variables for `DensityTransferSmooth` (L1333, L1507–L1514). -/

public section

namespace SigmaModel.TransferSmooth

open MeasureTheory Set GaussianCoordinates

noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ}

@[expose] def fieldRotation (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) :
    (ι → Amb n) →L[ℝ] (ι → Amb n) :=
  ContinuousLinearMap.pi fun i => (R i).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj i)

omit [Fintype ι] in
theorem fieldRotation_apply (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (v : ι → Amb n) (i : ι) :
    fieldRotation R v i = R i (v i) := rfl

theorem fieldRotation_norm (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (v : ι → Amb n) :
    ‖fieldRotation R v‖ = ‖v‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
    intro i
    rw [fieldRotation_apply, (R i).norm_map]
    exact norm_le_pi_norm _ _
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    rw [← (R i).norm_map (v i), ← fieldRotation_apply]
    exact norm_le_pi_norm _ _

@[expose] def noiseChange (T : ι → Sph n) (S : Finset ι) (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (g : ℝ) (m v : ι → Amb n) : ι → Amb n :=
  g⁻¹ • (fieldRotation R (transferField T S R v) - m)

@[expose] def spinSample (T : ι → Sph n) (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (g : ℝ) (m w : ι → Amb n) : Config ι n :=
  fun i => chartSpin (rotSpin (R i) (T i)) (m i + g • w i)

open Classical in
@[expose] def fixedRead (T : ι → Sph n) (S : Finset ι) (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (v : ι → Amb n) : Config ι n :=
  fun i => if i ∈ S then chartSpin (T i) (v i) else rotSpin (R i) (chartSpin (T i) (v i))

omit [Fintype ι] in
theorem noiseChange_injOn (T : ι → Sph n) (S : Finset ι) (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    {g : ℝ} (hg : g ≠ 0) (m : ι → Amb n) {c : ℝ} (hc : c ≤ 1)
    (hR : ∀ i ∈ S, ∀ v : Amb n, ‖tang (T i : Amb n) v‖ < c →
      0 < inner ℝ (T i : Amb n) ((R i).symm (chartSpin (T i) v : Amb n))) :
    InjOn (noiseChange T S R g m) (heldDomain T S c) := by
  intro v hv w hw h
  have h' := congrArg (fun u : ι → Amb n => g • u) h
  simp only [noiseChange, smul_smul, mul_inv_cancel₀ hg, one_smul] at h'
  have he := congrArg (fun u : ι → Amb n => u + m) h'
  simp only [sub_add_cancel] at he
  apply transferField_injOn T S R hc hR hv hw
  funext i
  exact (R i).injective (congrFun he i)

omit [Fintype ι] in
theorem spinSample_noiseChange (T : ι → Sph n) (S : Finset ι)
    (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) {g : ℝ} (hg : g ≠ 0) (m v : ι → Amb n)
    (hR : ∀ i ∈ S, 0 < inner ℝ (T i : Amb n)
      ((R i).symm (chartSpin (T i) (v i) : Amb n))) :
    spinSample T R g m (noiseChange T S R g m v) = fixedRead T S R v := by
  classical
  funext i
  apply Subtype.ext
  have h : m i + g • noiseChange T S R g m v i =
      R i (transferField T S R v i) := by
    rw [noiseChange, Pi.smul_apply, Pi.sub_apply, smul_smul, mul_inv_cancel₀ hg, one_smul,
      fieldRotation_apply]
    abel
  simp only [spinSample, h]
  rw [chartSpin_linearIsometry (R i) (T i) (rotSpin (R i) (T i)) rfl]
  by_cases hi : i ∈ S
  · simp only [transferField, fixedRead, hi, ite_true]
    rw [chartSpin_holdCoord _ _ _ (hR i hi), (R i).apply_symm_apply]
  · simp [transferField, fixedRead, hi, rotSpin]

/-- The noise transformed to the fixed moving frames. -/
@[expose] def reverseNoise (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (g : ℝ) (m w : ι → Amb n) : ι → Amb n :=
  fun i => (R i).symm (m i + g • w i)

omit [Fintype ι] in
theorem noiseChange_reverse (T : ι → Sph n) (S : Finset ι)
    (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) {g : ℝ} (hg : g ≠ 0) (m w v : ι → Amb n)
    (h : transferField T S R v = reverseNoise R g m w) :
    noiseChange T S R g m v = w := by
  funext i
  simp only [noiseChange, h, Pi.smul_apply, Pi.sub_apply, fieldRotation_apply, reverseNoise,
    LinearIsometryEquiv.apply_symm_apply]
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hg, one_smul]

omit [Fintype ι] in
theorem spinSample_reverse (T : ι → Sph n) (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (g : ℝ) (m w : ι → Amb n) (i : ι) :
    (spinSample T R g m w i : Amb n) =
      R i (chartSpin (T i) (reverseNoise R g m w i) : Amb n) := by
  simp only [spinSample, reverseNoise]
  rw [← chartSpin_linearIsometry (R i) (T i) (rotSpin (R i) (T i)) rfl,
    (R i).apply_symm_apply]

omit [Fintype ι] in
/-- A small change of parent preserves the principal graph branch on the fixed cylinder. -/
theorem noiseChange_good (T : ι → Sph n) (S : Finset ι)
    (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (h : ∀ i ∈ S, ‖R i (T i : Amb n) - T i‖ < 1 / 8) :
    ∀ i ∈ S, ∀ v : Amb n, ‖tang (T i : Amb n) v‖ < 1 / 3 →
      0 < inner ℝ (T i : Amb n) ((R i).symm (chartSpin (T i) v : Amb n)) := by
  intro i hi v hv
  let q : Sph n := rotSpin (R i).symm (chartSpin (T i) v)
  change 0 < inner ℝ (T i : Amb n) (q : Amb n)
  apply inner_pos_of_chord_le_one
  have he : ‖(q : Amb n) - T i‖ =
      ‖(chartSpin (T i) v : Amb n) - R i (T i : Amb n)‖ := by
    rw [← (R i).norm_map, map_sub]
    change ‖R i ((R i).symm (chartSpin (T i) v : Amb n)) - R i (T i : Amb n)‖ = _
    rw [(R i).apply_symm_apply]
  rw [he]
  have hb := norm_sub_le_norm_sub_add_norm_sub (chartSpin (T i) v : Amb n)
    (T i : Amb n) (R i (T i : Amb n))
  rw [norm_sub_rev (T i : Amb n)] at hb
  have hc := chord_chartSpin_le (hv.le.trans (by norm_num : (1 / 3 : ℝ) ≤ 1))
  linarith [h i hi]

omit [Fintype ι] in
/-- Every spin sample within the prescribed held-spin cap comes from the fixed cylinder. -/
theorem noiseChange_coverage (T : ι → Sph n) (S : Finset ι)
    (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) {g : ℝ} (hg : g ≠ 0) (m w : ι → Amb n)
    (hR : ∀ i ∈ S, ‖R i (T i : Amb n) - T i‖ < 1 / 8)
    (hw : ∀ i ∈ S, ‖(spinSample T R g m w i : Amb n) - R i (T i : Amb n)‖ ≤ 1 / 8) :
    w ∈ noiseChange T S R g m '' heldDomain T S (1 / 3) := by
  let w' := reverseNoise R g m w
  have hcover : w' ∈ transferField T S R '' heldDomain T S (1 / 3) := by
    apply transferField_coverage
    intro i hi
    have he := spinSample_reverse T R g m w i
    have hchord : ‖R i (chartSpin (T i) (w' i) : Amb n) - T i‖ < 1 / 4 := by
      have hh := norm_sub_le_norm_sub_add_norm_sub (spinSample T R g m w i : Amb n)
        (R i (T i : Amb n)) (T i : Amb n)
      rw [← he]
      linarith [hw i hi, hR i hi]
    have hprincipal : ‖tang (T i : Amb n) (w' i)‖ ≤ 1 := by
      by_contra hn
      have hh := hw i hi
      rw [he, chartSpin, dite_eq_right hn] at hh
      change ‖R i (-(T i : Amb n)) - R i (T i : Amb n)‖ ≤ 1 / 8 at hh
      rw [← map_sub, (R i).norm_map] at hh
      rw [show -(T i : Amb n) - T i = (-2 : ℝ) • (T i : Amb n) by
        rw [neg_smul, two_smul]; abel, norm_smul, norm_eq_of_mem_sphere] at hh
      norm_num at hh
    let q : Sph n := rotSpin (R i) (chartSpin (T i) (w' i))
    have hp := inner_pos_of_chord_le_one (T i) q (hchord.le.trans (by norm_num))
    have ht : ‖tang (T i : Amb n) (q : Amb n)‖ < 1 / 3 := by
      have heq : tang (T i : Amb n) (q : Amb n) =
          tang (T i : Amb n) ((q : Amb n) - T i) := by
        have hzero : tang (T i : Amb n) (T i : Amb n) = 0 := by simp [tang]
        change tangL (T i : Amb n) (q : Amb n) = tangL (T i : Amb n) ((q : Amb n) - T i)
        rw [map_sub, show tangL (T i : Amb n) (T i : Amb n) = 0 from hzero, sub_zero]
      rw [heq]
      exact ((SpinOutput.project_norm_le (T i) ((q : Amb n) - T i)).trans_lt hchord).trans
        (by norm_num)
    exact ⟨hprincipal, hp, ht⟩
  obtain ⟨v, hv, h⟩ := hcover
  exact ⟨v, hv, noiseChange_reverse T S R hg m w v h⟩

/-- Smoothness of the spatial change on its principal cylinder. -/
theorem noiseChange_spatial_smooth (T : ι → Sph n) (S : Finset ι)
    (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (g : ℝ) (m : ι → Amb n)
    {v : ι → Amb n} {r : WithTop ℕ∞} (hv : v ∈ heldDomain T S (1 / 3)) :
    ContDiffAt ℝ r (noiseChange T S R g m) v := by
  have h := transferField_contDiffAt T S (fun _ => R) (r := r) (fun _ => contDiffAt_const)
    (contDiffAt_id (x := v)) (fun i hi => (hv i hi).trans (by norm_num : (1 / 3 : ℝ) < 1))
  exact (((fieldRotation R).contDiff.contDiffAt.comp v h).sub contDiffAt_const).const_smul _

end

end SigmaModel.TransferSmooth

