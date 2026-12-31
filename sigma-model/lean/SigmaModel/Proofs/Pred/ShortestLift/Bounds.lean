module

public import SigmaModel.Proofs.Drift.MapRegularity.Localization
public import SigmaModel.Proofs.Obs.FreeStep.Amplitude
public import SigmaModel.Defs.Drift.Tensors
public import SigmaModel.Proofs.Obs.Loads.Distance

/-! Exponential lattice sums and a strip-symbol mass estimate, P2:L3011. -/

public section

open scoped ENNReal

namespace SigmaModel.Pred.ShortestLift

open FreeStep

/-- The graph-length exponential is summable at any positive decay rate. -/
theorem summable_stepNorm_exp {a : ℝ} (ha : 0 < a) :
    Summable (fun z : Lattice => Real.exp (-a * stepNorm z)) :=
  (DriftMapRegularity.summable_exp_lattice ha).of_nonneg_of_le (fun _ => by positivity)
    fun z => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (ObsLoads.euclNorm_le_stepNorm z) (neg_nonpos.mpr ha.le))

/-- The graph-length exponential remains summable with a quadratic polynomial weight. -/
theorem summable_stepNorm_poly_exp {a : ℝ} (ha : 0 < a) :
    Summable (fun z : Lattice => (1 + (stepNorm z : ℝ)) ^ 2 *
      Real.exp (-a * stepNorm z)) := by
  let b := a / 2
  let M := 2 + 4 / b ^ 2
  have hb : 0 < b := by dsimp [b]; positivity
  have h (s : ℝ) (hs : 0 ≤ s) : (1 + s)^2 ≤ M * Real.exp (b * s) := by
    have hu := Real.pow_div_factorial_le_exp (b * s) (by positivity) 2
    norm_num at hu
    have hv : s ^ 2 ≤ (2 / b^2) * Real.exp (b*s) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < b^2 by positivity)]
      nlinarith only [hu]
    have h₁ := Real.one_le_exp (mul_nonneg hb.le hs)
    calc
      (1 + s)^2 ≤ 2 + 2 * s^2 := by nlinarith [sq_nonneg (s - 1)]
      _ ≤ 2 * Real.exp (b*s) + 2 * ((2 / b^2) * Real.exp (b*s)) :=
        add_le_add (by linarith) (mul_le_mul_of_nonneg_left hv (by norm_num))
      _ = M * Real.exp (b*s) := by dsimp [M]; ring
  refine ((summable_stepNorm_exp hb).mul_left M).of_nonneg_of_le
    (fun _ => by positivity) fun z => ?_
  calc
    _ ≤ M * Real.exp (b * stepNorm z) * Real.exp (-a * stepNorm z) :=
      mul_le_mul_of_nonneg_right (h _ (by positivity)) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [b]; ring

private theorem latticeSize_eq (z : Lattice) : latticeSize z = (stepNorm z : ℝ) := by
  simp [latticeSize, stepNorm, Fin.sum_univ_two, Nat.cast_natAbs, Int.cast_abs]

private theorem cosine_le {h : ℝ} {p : Fin 2 → ℂ} (hp : ∀ i, |(p i).im| ≤ h)
    (z : Lattice) : ‖Complex.cos (∑ i, p i * (z i : ℂ))‖ ≤
      Real.exp (h * stepNorm z) := by
  have h₁ := wave_tilt_norm hp z
  have h₂ := wave_tilt_norm hp (-z)
  rw [latticeSize_eq] at h₁ h₂
  rw [ObsLoads.stepNorm_neg] at h₂
  have he : Complex.cos (∑ i, p i * (z i : ℂ)) =
      (Bg.latticeWave p z + Bg.latticeWave p (-z)) / 2 := by
    simp only [Complex.cos, Bg.latticeWave, Pi.neg_apply, Int.cast_neg, mul_neg,
      Finset.sum_neg_distrib]
    rw [mul_comm Complex.I _, neg_mul]
  rw [he, norm_div]
  norm_num
  linarith [norm_add_le (Bg.latticeWave p z) (Bg.latticeWave p (-z))]

/-- The weighted absolute mass bounds the cosine strip symbol of any real kernel. -/
theorem stripNorm_le_weighted_sum {h M : ℝ} {κ : Lattice → ℝ}
    (hs : Summable (fun z => |κ z| * Real.exp (h * stepNorm z)))
    (hm : (∑' z, |κ z| * Real.exp (h * stepNorm z)) ≤ M) :
    driftStripNorm κ h ≤ ENNReal.ofReal M := by
  unfold driftStripNorm
  refine iSup₂_le fun p hp => ENNReal.ofReal_le_ofReal ?_
  let f z := (κ z : ℂ) * Complex.cos (∑ i, p i * (z i : ℂ))
  have hd (z : Lattice) : ‖f z‖ ≤ |κ z| * Real.exp (h * stepNorm z) := by
    dsimp [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (cosine_le (fun i => (hp i).le) z) (abs_nonneg _)
  have hf := hs.of_nonneg_of_le (fun z => norm_nonneg (f z)) hd
  exact (norm_tsum_le_tsum_norm hf).trans ((hf.tsum_le_tsum hd hs).trans hm)

end SigmaModel.Pred.ShortestLift
