module

public import KPZ.Proofs.Sec08.MomentKernels.DriftHeat
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import KPZ.Proofs.Weak.SmallTorus.DriftHeat

/-!
# Summing the small dyadic intervals

Copy of `lean/KPZ/Proofs/Sec08/MomentKernels/DriftIntegral.lean` (original paper)
for tori of side `1 ≤ l` in place of `4 ≤ l`, in the namespace `KPZ.SmallTorus` under the
same names, for paper 1, Lemma A.4 (`l.de.pairs`). The
hypothesis on `l` enters only through `KPZ.SmallTorus.resolvent_shifted_heat_bounds`
(`Proofs/Weak/SmallTorus/HeatBounds.lean`), which has the same conclusion for `1 ≤ l`.

The geometric sum for times below the square of the starting distance in
Step 5 of the proof of Lemma 8.4.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.SmallTorus

private theorem moments_dyadic_cover (T : ℝ) :
    Ioc 0 T ⊆ ⋃ j : ℕ, Ioc (T * (1 / 2 : ℝ) ^ (j + 1)) (T * (1 / 2 : ℝ) ^ j) := by
  let A (j : ℕ) := T * (1 / 2 : ℝ) ^ j
  have htend : Tendsto A atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul T
  intro s hs
  have hex : ∃ n, A n < s := (htend.eventually (Iio_mem_nhds hs.1)).exists
  have h0 : Nat.find hex ≠ 0 := by
    intro hn
    have := Nat.find_spec hex
    rw [hn] at this
    exact (not_lt.mpr hs.2) (by simpa only [A, pow_zero, mul_one] using this)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have h₁ : A (j + 1) < s := by simpa only [hj] using Nat.find_spec hex
  have h₂ : s ≤ A j := le_of_not_gt (Nat.find_min hex (hj.symm ▸ Nat.lt_succ_self j))
  exact mem_iUnion.mpr ⟨j, h₁, h₂⟩

private theorem moments_dyadic_sqrt {T : ℝ} (hT : 0 < T) (j : ℕ) :
    Real.sqrt (T * (1 / 2 : ℝ) ^ (j + 1)) ≤ Real.sqrt T * (3 / 4 : ℝ) ^ j := by
  rw [Real.sqrt_mul hT.le]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have he : (1 / 2 : ℝ) ^ (j + 1) ≤ ((3 / 4 : ℝ) ^ j) ^ 2 := by
    rw [← pow_mul, mul_comm j, pow_mul, pow_succ]
    exact (mul_le_of_le_one_right (by positivity) (by norm_num)).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  simpa only [Real.sqrt_sq (by positivity : 0 ≤ (3 / 4 : ℝ) ^ j)] using Real.sqrt_le_sqrt he

public theorem moments_heat_drift_early {l : ℝ≥0∞} (hl : 1 ≤ l) {T : ℝ}
    (hT : 0 < T) (hT₂ : T ≤ 2) (x α : Plane)
    (hu : 0 < torusNorm l x) (hTu : T ≤ torusNorm l x ^ 2) :
    (∫⁻ s in Ioc 0 T, moments_cellHeat l (2 * s) (x + s • α)) ≤ ENNReal.ofReal 8192 := by
  let F (s : ℝ) := moments_cellHeat l (2 * s) (x + s • α)
  let A (j : ℕ) := T * (1 / 2 : ℝ) ^ j
  let C := (2048 : ℝ) * Real.sqrt T / torusNorm l x
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hb (j : ℕ) : (∫⁻ s in Ioc (A (j + 1)) (A j), F s) ≤
      ENNReal.ofReal (C * (3 / 4 : ℝ) ^ j) := by
    have ha : 0 < A (j + 1) := by dsimp only [A]; positivity
    have he : A j = 2 * A (j + 1) := by simp only [A, pow_succ]; ring
    have ha₁ : A (j + 1) ≤ 1 := by
      have hh : A j ≤ T := mul_le_of_le_one_right hT.le
        (pow_le_one₀ (by norm_num) (by norm_num))
      linarith only [he, hh, hT₂]
    rw [he, ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
    refine (moments_heat_drift_dyadic hl ha ha₁ x α hu).trans ?_
    apply ENNReal.ofReal_le_ofReal
    dsimp only [C]
    rw [div_mul_eq_mul_div, mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (moments_dyadic_sqrt hT j) (by norm_num)) hu.le
  let f (j : ℕ) := C * (3 / 4 : ℝ) ^ j
  have hf (j : ℕ) : 0 ≤ f j := mul_nonneg hC (by positivity)
  have hgeom : Summable (fun j : ℕ => (3 / 4 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  calc
    _ ≤ ∫⁻ s in ⋃ j, Ioc (A (j + 1)) (A j), F s := lintegral_mono_set (moments_dyadic_cover T)
    _ ≤ ∑' j, ∫⁻ s in Ioc (A (j + 1)) (A j), F s := lintegral_iUnion_le _ _
    _ ≤ ∑' j, ENNReal.ofReal (f j) := ENNReal.tsum_le_tsum hb
    _ = ENNReal.ofReal (C * 4) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hf (hgeom.mul_left C)]
      simp only [f, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num : (3 / 4 : ℝ) < 1)]
      congr 1
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hh := Real.sqrt_le_sqrt hTu
      rw [Real.sqrt_sq hu.le] at hh
      have hm := (div_le_one hu).mpr hh
      dsimp only [C]
      rw [mul_div_assoc]
      linarith only [hm]

end KPZ.SmallTorus
