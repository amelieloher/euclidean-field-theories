module

public import KPZ.Proofs.Sec08.MomentKernels.HeatCell
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec05.Kernel.GaussianSum
import KPZ.Proofs.Sec09a.LocalTest.TorusPacking
import KPZ.Proofs.Sec08.Resolvent.Weight
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Foundations.Weight.Lattice

/-!
# Gaussian envelope for a designated contact

At Step 3 of the proof of Proposition 5.10 the bridge covariance is (T/(1+T)).
We bound its doubled covariance kernel by the envelope with covariance
(2T), which has mass one in the torus cell.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.Designated

/-- Gaussian factor on the two incoming lifted means. -/
@[expose] public noncomputable def centreWeight (l : ℝ≥0∞) (T : ℝ) (x y : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-torusNorm l (x - y) ^ 2 / (16 * T)))

public theorem measurable_centreWeight (l : ℝ≥0∞) (T : ℝ) :
    Measurable (fun p : Plane × Plane => centreWeight l T p.1 p.2) := by
  have h := (Metric.continuous_infDist_pt (lattice l)).comp (continuous_fst.sub continuous_snd)
  unfold centreWeight
  exact (Real.continuous_exp.comp ((h.pow 2).neg.div_const (16 * T))).measurable.ennreal_ofReal

public theorem centreWeight_le_one (l : ℝ≥0∞) {T : ℝ} (hT : 0 < T) (x y : Plane) :
    centreWeight l T x y ≤ 1 := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

public theorem measurable_cellHeat (l : ℝ≥0∞) (s : ℝ) : Measurable (moments_cellHeat l s) := by
  apply moments_periodizeENN_measurable
  unfold heatKernel
  fun_prop

public theorem cellHeat_eq {l : ℝ≥0∞} (hl : l.toReal ≠ 0) {s : ℝ}
    (hs : 0 < s) (x : Plane) :
    ENNReal.ofReal (periodize l (heatKernel s) x) = moments_cellHeat l s x :=
  moments_periodizeENN_ofReal l (resolvent_heatKernel_nonneg hs.le) (freeHeat_summable hl hs x)

public theorem exists_envelope_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ {l : ℝ≥0∞} {T : ℝ}, 1 ≤ l.toReal → 0 < T → T ≤ 1 →
      ∀ x, moments_cellHeat l (2 * T) x ≤ ENNReal.ofReal (B / T) := by
  obtain ⟨B, hB, hB'⟩ := Kernel.periodicGaussSum_bound
  refine ⟨(1 + B) / (4 * Real.pi), by positivity, ?_⟩
  intro l T hl hT hT₁ x
  have hL := (zero_lt_one.trans_le hl).ne'
  have hex : periodize l (heatKernel (2 * T)) x =
      (4 * Real.pi * T)⁻¹ * periodicGaussSum l (Real.sqrt T) x := by
    unfold periodize periodicGaussSum
    rw [← tsum_mul_left]
    apply tsum_congr
    intro β
    rw [Real.sq_sqrt hT.le, heatKernel,
      show 2 * Real.pi * (2 * T) = 4 * Real.pi * T by ring, show 2 * (2 * T) = 4 * T by ring]
  rw [← cellHeat_eq hL (by positivity), hex]
  apply ENNReal.ofReal_le_ofReal
  have hh := (hB' hl (Real.sqrt_pos.mpr hT) (Real.sqrt_le_one.mpr hT₁) x).2
  rw [Real.sq_sqrt hT.le] at hh
  calc
    _ ≤ (4 * Real.pi * T)⁻¹ * (1 + B * T) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ (4 * Real.pi * T)⁻¹ * (1 + B) := by gcongr; exact mul_le_of_le_one_right hB hT₁
    _ = _ := by ring

private theorem torusNorm_le_liftNorm (l : ℝ≥0∞) (z : Plane) (β : lattice l) :
    torusNorm l z ≤ ‖z + β‖ := by
  have h := Metric.infDist_le_dist_of_mem (x := z) (WeightAux.neg_mem_lattice β.property)
  simpa only [torusNorm, dist_eq_norm, sub_neg_eq_add] using h

private theorem heatKernel_le_envelope {T : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1)
    (u : Plane) {r : ℝ} (hr : 0 ≤ r) (hru : r ≤ ‖u‖) :
    heatKernel (T / (1 + T)) u ≤
      (4 * Real.exp (-r ^ 2 / (4 * T))) * heatKernel (2 * T) u := by
  unfold heatKernel
  rw [mul_mul_mul_comm, ← Real.exp_add]
  apply mul_le_mul
  · calc
      _ = (1 + T) * (2 * Real.pi * T)⁻¹ := by field_simp
      _ ≤ 2 * (2 * Real.pi * T)⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by field_simp; ring
  · apply Real.exp_le_exp.mpr
    have hu := pow_le_pow_left₀ hr hru 2
    have hv : T / (1 + T) ≤ T := div_le_self hT.le (by linarith)
    calc
      _ ≤ -‖u‖ ^ 2 / (2 * T) :=
        by have hs : 0 < 2 * (T / (1 + T)) := by positivity
           simpa only [neg_div] using neg_le_neg
             (div_le_div_of_nonneg_left (sq_nonneg ‖u‖) hs
               (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 2)))
      _ ≤ -r ^ 2 / (4 * T) + -‖u‖ ^ 2 / (2 * (2 * T)) := by
        field_simp
        linarith only [hu]
  · positivity
  · positivity

private theorem cellHeat_le_envelope {l : ℝ≥0∞} {T : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1)
    (z : Plane) :
    moments_cellHeat l (T / (1 + T)) z ≤
      ENNReal.ofReal (4 * Real.exp (-torusNorm l z ^ 2 / (4 * T))) *
        moments_cellHeat l (2 * T) z := by
  unfold moments_cellHeat moments_periodizeENN
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun β => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (heatKernel_le_envelope hT hT₁ _ Metric.infDist_nonneg
    (torusNorm_le_liftNorm l z β))

/-- If the two output points are in contact, their joint bridge density
pays a Gaussian factor of the distance between the centres. -/
public theorem cellHeat_pair_le {l : ℝ≥0∞} {T : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1)
    (m n y z : Plane) (hclose : torusNorm l (y - z) ≤ Real.sqrt T / 4) :
    moments_cellHeat l (T / (1 + T)) (y - m) * moments_cellHeat l (T / (1 + T)) (z - n) ≤
      ENNReal.ofReal (16 * Real.exp (1 / 128)) * centreWeight l T m n *
        (moments_cellHeat l (2 * T) (y - m) * moments_cellHeat l (2 * T) (z - n)) := by
  let a := torusNorm l (y - m)
  let b := torusNorm l (z - n)
  let c := torusNorm l (m - n)
  let r := Real.sqrt T
  have hc : c ≤ a + b + r / 4 := by
    have h₁ := LocalTest.local_torusNorm_add_le l (m - y) ((y - z) + (z - n))
    have h₂ := LocalTest.local_torusNorm_add_le l (y - z) (z - n)
    rw [show (m - y) + ((y - z) + (z - n)) = m - n by abel,
      show m - y = -(y - m) by abel, resolvent_torusNorm_neg] at h₁
    dsimp only [c, a, b, r]
    linarith only [h₁, h₂, hclose]
  have hcs := pow_le_pow_left₀ (show 0 ≤ c from Metric.infDist_nonneg) hc 2
  have hr := Real.sq_sqrt hT.le
  have hs : c ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) + T / 8 := by
    change r ^ 2 = T at hr
    nlinarith only [hcs, hr, sq_nonneg (a - b), sq_nonneg (a + b - r / 4)]
  have he : -a ^ 2 / (4 * T) + -b ^ 2 / (4 * T) ≤ 1 / 128 + -c ^ 2 / (16 * T) := by
    field_simp
    linarith only [hs]
  calc
    _ ≤ _ * _ := mul_le_mul' (cellHeat_le_envelope hT hT₁ (y - m))
      (cellHeat_le_envelope hT hT₁ (z - n))
    _ = (ENNReal.ofReal (4 * Real.exp (-a ^ 2 / (4 * T))) *
      ENNReal.ofReal (4 * Real.exp (-b ^ 2 / (4 * T)))) *
      (moments_cellHeat l (2 * T) (y - m) * moments_cellHeat l (2 * T) (z - n)) := by
      dsimp only [a, b]
      ac_rfl
    _ ≤ _ := by
      refine mul_le_mul_left ?_ _
      change _ ≤ ENNReal.ofReal (16 * Real.exp (1 / 128)) * ENNReal.ofReal (Real.exp (-c ^ 2 / (16 * T)))
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = 16 * Real.exp (-a ^ 2 / (4 * T) + -b ^ 2 / (4 * T)) := by rw [Real.exp_add]; ring
        _ ≤ 16 * Real.exp (1 / 128 + -c ^ 2 / (16 * T)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num)
        _ = _ := by rw [Real.exp_add, mul_assoc]

end KPZ.Designated
