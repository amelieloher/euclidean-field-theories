module

public import SigmaModel.Proofs.Mob.Closeness.Recursion

/-! The radial input to the normalization estimate at L5291–L5303. -/

public section

open MeasureTheory
open scoped ENNReal
namespace SigmaModel.MobClose

open MobTelescope

noncomputable section

/-- The radial test for normalization, as in Mob/Radial/TrialRadial.lean. -/
theorem normalization_test (n : ℕ) :
    MobRadialTest (fun x : Amb n => ‖x‖⁻¹ • x) fun u => (Real.sqrt u)⁻¹ := by
  refine ⟨measurable_norm.inv.smul measurable_id, ⟨1, zero_le_one, 0, fun x => ?_⟩,
    1 / 2, by norm_num, ?_, fun x _ => by simp only [Real.sqrt_sq (norm_nonneg _)]⟩
  · rw [pow_zero, mul_one, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  · intro u hu
    have : 0 < u := by have := hu.1; norm_num at this; linarith
    exact ((Real.contDiffAt_sqrt this.ne').inv (Real.sqrt_pos.2 this).ne').contDiffWithinAt

variable {n L t w j : ℕ} [NeZero L] {ρ : ℝ → ℝ} {c β : ℝ} {B : ℕ → ℝ}

private theorem selected_geometry (D : CellData n L t w ρ c B j) (hn : 3 ≤ n)
    {i : ℕ} (hi : i ≤ j) (hi0 : i ≠ 0)
    (hrem : ∀ l ≤ j, IsRemaining n β ((L : ℝ) ^ l) (B l))
    (hcγ : 4 * stiffGamma n L + 1 ≤ c) :
    let k := costNextLevel B i
    B k - B i ≤ 4 * stiffGamma n L * (B i) ^ (2 / 3 : ℝ) ∧ B k ≤ 2 * B i := by
  dsimp only
  let k := costNextLevel B i
  have hk := (next_lt B hi0).le
  have hb := (D.scale i hi).1
  have hg := SpinPredictionBounds.gamma_pos hn D.side
  have hspace := (SpinPredictionBounds.remaining_spacing hn D.side
    (hrem k (hk.trans hi)) (hrem i hi) hk hb.le).2
  have hstep := selected_gap_le (B := B) (i := i) hb.le
  have h₁ : B k - B i ≤ 4 * stiffGamma n L * B i ^ (2 / 3 : ℝ) := by
    nlinarith only [hspace, mul_le_mul_of_nonneg_left hstep
      (show 0 ≤ 2 * stiffGamma n L by positivity)]
  refine ⟨h₁, ?_⟩
  have he := epsilon_pos (show 0 < B i by linarith)
  have heq := epsilon_mul (show 0 < B i by linarith)
  have hcal : 4 * stiffGamma n L * mobEpsilon (B i) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hcγ he.le
    nlinarith only [hh, (D.scale i hi).2, he.le]
  rw [← heq] at h₁
  nlinarith only [h₁, mul_le_mul_of_nonneg_right hcal (show 0 ≤ B i by linarith)]

/-- The high-order radial estimate is needed only on full steps. At level zero
the radial coefficient and the singleton direction give the exact identity. -/
theorem local_from_radial (D : CellData n L t w ρ c B j) (hn : 3 ≤ n)
    {μ : Measure (Config (Site t w) n)} {p : ℝ} (hp : 1 ≤ p)
    {i : ℕ} (hi : i ≤ j) (hi0 : i ≠ 0)
    (hrem : ∀ l ≤ j, IsRemaining n β ((L : ℝ) ^ l) (B l))
    (hβ : 0 < β) (hcγ : 4 * stiffGamma n L + 1 ≤ c)
    (α : ℕ → ℝ) (hα : α 0 = 1) (R : ℕ)
    {gap CM CR Ca : ℝ} (hgap : 0 < gap) (hCM : 0 ≤ CM) (hCR : 0 ≤ CR) (hCa : 0 ≤ Ca)
    (hcal : Ca / B i ≤ mobEpsilon (B i))
    (hlog : gap * Real.log (2 * B i) ≤ B i ^ (2 / 3 : ℝ))
    (hmean : ∀ a : Site t w, eLpNorm (fun q =>
      mobMean (mobAmplitude n β (B i)) (square a (L ^ i)) q - meanDir q (square a (L ^ i)))
        (ENNReal.ofReal (p * (3 * (R + 1 : ℝ)))) μ ≤ ENNReal.ofReal (CM / B i))
    (hrad : let k := costNextLevel B i
      k ≠ 0 → gap * Real.log (B k) ≤ ((i - k : ℕ) : ℝ) →
      |α k - 1| ≤ Ca / B k ∧ ∀ a : Site t w,
      eLpNorm (fun q => mobAverage a (L ^ k) (L ^ (i - k)) (fun a' =>
        let x := mobMean (mobAmplitude n β (B k)) (square a' (L ^ k)) q
        ‖x‖⁻¹ • x - α k • x)) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (CR * (B k) ^ (-(R + 1 : ℝ)))) :
    ∀ a : Site t w, eLpNorm (fun q =>
        mobNormalize ρ c (B i) (cellV (L := L) B i a q) - cellE L i a q)
      (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal ((2 * CR + 2 * (CM / c) ^ (3 * (R + 1 : ℝ))) * (B i)⁻¹ ^ (R + 1)) := by
  let k := costNextLevel B i
  have hk := (next_lt B hi0).le
  have hb := (D.scale i hi).1
  have hbp : 0 < B i := by linarith
  have hbk := D.anti k i hk hi
  have hbkp := hbp.trans_le hbk
  obtain ⟨hspace, hdouble⟩ := selected_geometry D hn hi hi0 hrem hcγ
  have hcoef : 1 - mobEpsilon (B i) ≤ α k := by
    by_cases hk0 : k = 0
    · rw [hk0, hα]
      linarith [epsilon_pos hbp]
    · have hl := Real.log_le_log hbkp hdouble
      have hgap' := (mul_le_mul_of_nonneg_left hl hgap.le).trans
        (hlog.trans (gap_full (B := B) hk0))
      have ha := (hrad hk0 hgap').1
      have ha' := (div_le_div_of_nonneg_left hCa hbp hbk).trans hcal
      linarith [(abs_le.mp (ha.trans ha')).1]
  let v := α k * (mobAmplitude n β (B i) / mobAmplitude n β (B k))
  have hv : 1 - c * mobEpsilon (B i) ≤ v := calibrated_ratio hn hb.le hβ hbk
    (SpinPredictionBounds.gamma_pos hn D.side) hspace hcγ (D.scale i hi).2 hcoef
  intro a
  apply local_bound D hp hi hi0 a hβ R hCM hCR hv (hmean a)
  by_cases hk0 : k = 0
  · have hB0 := remaining_zero hn (hrem 0 (Nat.zero_le _))
    have hz (q : Config (Site t w) n) : cellV (L := L) B i a q -
        v • mobMean (mobAmplitude n β (B i)) (square a (L ^ i)) q = 0 := by
      have h := radial_zero D hi hi0 hk0 hβ hB0 a q
      have hk0' : costNextLevel B i = 0 := hk0
      rw [hk0'] at h
      simpa only [v, hk0, hα] using h
    simp_rw [hz]
    change eLpNorm (0 : Config (Site t w) n → Amb n) _ μ ≤ _
    simp
  · have hl := Real.log_le_log hbkp hdouble
    have hgap' := (mul_le_mul_of_nonneg_left hl hgap.le).trans
      (hlog.trans (gap_full (B := B) hk0))
    have h := (hrad hk0 hgap').2 a
    have hamp : 0 < mobAmplitude n β (B k) := by
      unfold mobAmplitude spinAmplitude
      exact Real.rpow_pos_of_pos (div_pos hbkp hβ) _
    change eLpNorm (fun q => mobAverage a (L ^ k) (L ^ (i - k)) (fun a' =>
      ‖mobMean (mobAmplitude n β (B k)) (square a' (L ^ k)) q‖⁻¹ •
        mobMean (mobAmplitude n β (B k)) (square a' (L ^ k)) q -
        α k • mobMean (mobAmplitude n β (B k)) (square a' (L ^ k)) q)) _ μ ≤ _ at h
    simp_rw [← MobMeanProof.dir_eq_normalized_mean hamp] at h
    have heq (q : Config (Site t w) n) :
        mobAverage a (L ^ k) (L ^ (i - k)) (fun a' => meanDir q (square a' (L ^ k)) -
          α k • mobMean (mobAmplitude n β (B k)) (square a' (L ^ k)) q) =
          cellV (L := L) B i a q -
          v • mobMean (mobAmplitude n β (B i)) (square a (L ^ i)) q :=
      radial_identity D hi hi0 hβ a (α k) q
    simp_rw [heq] at h
    refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hCR))
    rw [← Nat.cast_add_one, inv_pow_rpow hbkp]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hbkp.le) (inv_anti₀ hbp hbk) _

end
end SigmaModel.MobClose
