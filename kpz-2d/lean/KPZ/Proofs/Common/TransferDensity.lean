module

public import KPZ.Statements.Sec05.Basic
import KPZ.Proofs.Sec05.Free.Heat
import KPZ.Proofs.Sec08.MomentKernels.Periodized
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.Analysis.Real.Pi.Bounds
import KPZ.Proofs.Common.Lattice
import KPZ.Proofs.Common.GaussianKernels

/-!
# Uniform Gaussian transfer density bound

The Gaussian mixture used in Step 2 of the proof of Proposition 5.13 follows by completing the
square for each pair of lifts. The planar identity is the one used in the proof of Lemma 5.12.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ

private theorem heat_kernel_dilate (s : ℝ) (x : Plane) :
    heatKernel s x = 16 * heatKernel (16 * s) ((4 : ℝ) • x) := by
  unfold heatKernel
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  have he : -((4 : ℝ) * ‖x‖) ^ 2 / (2 * (16 * s)) = -‖x‖ ^ 2 / (2 * s) := by ring
  rw [he, ← mul_assoc]
  congr 1
  by_cases hs : s = 0
  · simp [hs]
  field_simp

private theorem heat_periodized_small {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) {l : ℝ≥0∞}
    (hl : 1 ≤ l) (x : Plane) : periodize l (heatKernel s) x ≤ 48 / s := by
  let L : ℝ≥0∞ := 4 * l
  have hL : 4 ≤ L := by
    calc
      (4 : ℝ≥0∞) = 4 * 1 := by rw [mul_one]
      _ ≤ L := by dsimp only [L]; gcongr
  have hLr : L.toReal = 4 * l.toReal := by
    simp only [L, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  let e : lattice l ≃ lattice L :=
    { toFun := fun β => ⟨(4 : ℝ) • (β : Plane), by
        obtain ⟨m, hm⟩ := β.2
        refine ⟨m, ?_⟩
        rw [← hm]
        change L.toReal • (WithLp.toLp 2 (fun i => (m i : ℝ)) : Plane) =
          (4 : ℝ) • (l.toReal • (WithLp.toLp 2 (fun i => (m i : ℝ)) : Plane))
        rw [hLr, mul_smul]⟩
      invFun := fun β => ⟨(1 / 4 : ℝ) • (β : Plane), by
        obtain ⟨m, hm⟩ := β.2
        refine ⟨m, ?_⟩
        rw [← hm, hLr, smul_smul, show (1 / 4 : ℝ) * (4 * l.toReal) = l.toReal by ring]⟩
      left_inv := fun β => Subtype.ext (by
        change (1 / 4 : ℝ) • ((4 : ℝ) • (β : Plane)) = β.1
        rw [smul_smul, show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_smul])
      right_inv := fun β => Subtype.ext (by
        change (4 : ℝ) • ((1 / 4 : ℝ) • (β : Plane)) = β.1
        rw [smul_smul, show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_smul]) }
  have he (β : lattice l) : (e β : Plane) = (4 : ℝ) • (β : Plane) := rfl
  have h₀ (β : lattice l) :
      heatKernel s (x - β) = 16 * heatKernel (16 * s) ((4 : ℝ) • x - (e β : Plane)) := by
    rw [he, ← smul_sub, ← heat_kernel_dilate]
  have hbound := (resolvent_shifted_heat_bounds hL (s := 8 * s)
    (by positivity) ((4 : ℝ) • x)).2
  rw [show 2 * (8 * s) = 16 * s by ring] at hbound
  have hperiod : periodize l (heatKernel s) x =
      16 * periodize L (heatKernel (16 * s)) ((4 : ℝ) • x) := by
    unfold periodize
    simp_rw [h₀]
    rw [tsum_mul_left, e.tsum_eq (fun β => heatKernel (16 * s) ((4 : ℝ) • x - β))]
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h₁ : s ≤ 4 * Real.pi * (8 * s) := by nlinarith
  have h₂ : s ≤ Real.sqrt (Real.pi * (8 * s)) := by
    refine (sq_le_sq₀ hs.le (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hπ)]
  have h₃ : 1 ≤ 1 / s := (le_div_iff₀ hs).mpr (by simpa using hs₁)
  rw [hperiod]
  calc
    _ ≤ 16 * (1 / (4 * Real.pi * (8 * s)) + 1 / Real.sqrt (Real.pi * (8 * s)) + 1) := by
      gcongr
    _ ≤ 16 * (1 / s + 1 / s + 1 / s) := by
      have hA := one_div_le_one_div_of_le hs h₁
      have hB := one_div_le_one_div_of_le hs h₂
      linarith
    _ = _ := by ring

/-- At time gap at most one, the reverse free density is bounded by an absolute
constant divided by the time gap. -/
public theorem transferDensity_le_inv_gap {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r t : ℝ} (hr : 1 ≤ r) (hrt : r < t) (hgap : t ≤ r + 1) (z y : Plane) :
    transferDensity l r t z y ≤ 96 / (t - r) := by
  let s := t - r
  let a := r * s / t
  have hr₀ := zero_lt_one.trans_le hr
  have ht := hr₀.trans hrt
  have hs : 0 < s := sub_pos.mpr hrt
  have ha : 0 < a := div_pos (mul_pos hr₀ hs) ht
  have hrs : r + s = t := by dsimp only [s]; ring
  have has : a ≤ s := (div_le_iff₀ ht).mpr (by nlinarith)
  have ha₁ : a ≤ 1 := has.trans (by dsimp only [s]; linarith)
  have hsa : s ≤ 2 * a := by
    dsimp only [a]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ ht).mpr
    have hh : t ≤ 2 * r := by linarith
    calc
      s * t ≤ s * (2 * r) := mul_le_mul_of_nonneg_left hh hs.le
      _ = _ := by ring
  have hL := (ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne).ne'
  let p (u : ℝ) (x : Plane) := ENNReal.ofReal (heatKernel u x)
  let P (u : ℝ) (x : Plane) := ENNReal.ofReal (periodize l (heatKernel u) x)
  have hP (u : ℝ) (hu : 0 < u) (x : Plane) : P u x = ∑' β : lattice l, p u (x + β) :=
    moments_periodizeENN_ofReal l (resolvent_heatKernel_nonneg hu.le) (freeHeat_summable hL hu x)
  have hPminus (u : ℝ) (hu : 0 < u) (x : Plane) : P u x = ∑' β : lattice l, p u (x - β) := by
    unfold P p periodize
    exact ENNReal.ofReal_tsum_of_nonneg (fun β => resolvent_heatKernel_nonneg hu.le _)
      (freeHeat_summable hL hu x)
  have hbound (x : Plane) : P a x ≤ ENNReal.ofReal (48 / a) :=
    ENNReal.ofReal_le_ofReal (heat_periodized_small ha ha₁ hl _)
  have hmix : P r y * P s (y - z) =
      ∑' β : lattice l, p t (z - β) * P a (y - (r / t) • (z - β)) := by
    rw [hP r hr₀ y, hP s hs (y - z), ← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left]
    have hreindex (γ : lattice l) :
        (∑' β : lattice l, p r (y + γ) * p s (y - z + β)) =
          ∑' β : lattice l, p r (y + γ) * p s (y + γ - (z - β)) := by
      let e : lattice l ≃ lattice l :=
        { toFun := fun β => ⟨γ.1 + β.1, KPZ.add_mem_lattice γ.2 β.2⟩
          invFun := fun β => ⟨β.1 - γ.1, by
            rw [sub_eq_add_neg]
            exact KPZ.add_mem_lattice β.2 (WeightAux.neg_mem_lattice γ.2)⟩
          left_inv := fun β => Subtype.ext (by dsimp; abel)
          right_inv := fun β => Subtype.ext (by dsimp; abel) }
      rw [← e.tsum_eq (fun β => p r (y + γ) * p s (y - z + β))]
      apply tsum_congr
      intro β
      congr 2
      change y - z + (γ.1 + β.1) = y + γ.1 - (z - β.1)
      abel
    simp_rw [hreindex]
    rw [ENNReal.tsum_comm]
    apply tsum_congr
    intro β
    rw [hP a ha, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro γ
    simp only [p, ← ENNReal.ofReal_mul (resolvent_heatKernel_nonneg hr₀.le _),
      ← ENNReal.ofReal_mul (resolvent_heatKernel_nonneg ht.le _)]
    rw [KPZ.heatKernel_mul_sub hr₀ hs, hrs]
    have he : y + γ.1 - (r / t) • (z - β.1) = y - (r / t) • (z - β.1) + γ.1 := by abel
    rw [he]
  have H : P r y * P s (y - z) ≤ P t z * ENNReal.ofReal (48 / a) := by
    rw [hmix, hPminus t ht z, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun β => by gcongr; exact hbound _
  have hp := freeHeat_periodized_pos hL ht z
  have hn := freeHeat_periodized_pos hL hr₀ y
  have htr := freeHeat_periodized_pos hL hs (y - z)
  unfold P at H
  rw [← ENNReal.ofReal_mul hn.le, ← ENNReal.ofReal_mul hp.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at H
  unfold transferDensity
  calc
    _ = periodize l (heatKernel r) y * periodize l (heatKernel s) (y - z) /
        periodize l (heatKernel t) z := by ring
    _ ≤ 48 / a := (div_le_iff₀ hp).mpr (H.trans_eq (mul_comm _ _))
    _ ≤ 96 / (t - r) := by
      apply (div_le_div_iff₀ ha hs).2
      linarith

end KPZ
