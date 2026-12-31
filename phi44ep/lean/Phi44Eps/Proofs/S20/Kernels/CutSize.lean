module

public import Phi44Eps.Statements.S20.KernelStatements
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S8.Cutoff.Profile
import Phi44Eps.Proofs.S20.Kernels.Heat
import Phi44Eps.Proofs.S20.Kernels.Periodic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The size of the kernel of `D_r` on the torus

The target is `cutKernelSize` (`paper/phi44eps.tex`, e.DR, lines 179, 9060, 9237). The heat kernel at the time `t ≥ r²` has the first moment `≤ C √t`, which gives the first moment of `D_r` since `α > 1`.
With `ρ = r + |x|` it is at most `C min(ρ⁻³, t^{3/2} ρ⁻⁶)`: for `t ≤ N²` by the bounds of the heat kernel, and for `t ≥ N²` since the value at the origin decreases in `t` and `ρ ≤ 3N`. The integral over
`t` is then `O(ρ^{-3-α})`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs

namespace LowerKernel

variable {N : ℕ} [NeZero N]

private theorem continuous_torusHeatKernel (x : TorusSite N) : Continuous fun t => torusHeatKernel N t x := by
  unfold torusHeatKernel torusLaplaceKernel
  fun_prop

/-- The heat kernel of the torus is largest at the origin, where it decreases in time. -/
private theorem torusHeatKernel_le_zero {s t : ℝ} (hst : s ≤ t) (x : TorusSite N) : torusHeatKernel N t x ≤ torusHeatKernel N s 0 := by
  have h0 : torusRep (0 : TorusSite N) = 0 := by
    funext i
    simp [torusRep]
  simp only [torusHeatKernel, torusLaplaceKernel, h0]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
  have h1 : momentumDot (torusMomentum k) 0 = 0 := by simp [momentumDot]
  rw [h1, Real.cos_zero, mul_one]
  refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)).trans (Real.exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_right (neg_le_neg hst) (Fourier.lapSymbol_nonneg _)

/-- The two bounds of the heat kernel at the times `σ² ≥ r²`. -/
private theorem heat_min_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (r σ : ℝ), 1 ≤ r → r ≤ N → r ≤ σ → ∀ x : TorusSite N,
    torusHeatKernel N (σ ^ 2) x ≤ C * (σ ^ 3 / (r + torusNorm x) ^ 6) ∧ torusHeatKernel N (σ ^ 2) x ≤ C * ((r + torusNorm x) ^ 3)⁻¹ := by
  obtain ⟨C, hC, h⟩ := heatPower_le 0 0 6
  have key : ∀ (N : ℕ) [NeZero N] (σ : ℝ), 1 ≤ σ → σ ≤ N → ∀ x : TorusSite N, torusHeatKernel N (σ ^ 2) x ≤ C * (σ ^ 3 / (σ + torusNorm x) ^ 6) := by
    intro N _ σ hσ hσN x
    have hσ0 : 0 < σ := one_pos.trans_le hσ
    have h1 := (le_abs_self _).trans (h N σ hσ hσN [] rfl x)
    simp only [pow_zero, one_mul, diffs_nil, add_zero] at h1
    rw [torusHeat_eq] at h1
    refine h1.trans_eq ?_
    have h2 : wt σ x = (σ + torusNorm x) / σ := by
      unfold wt
      field_simp
    have h3 : 0 < σ + torusNorm x := add_pos_of_pos_of_nonneg hσ0 (torusNorm_nonneg x)
    rw [h2]
    field_simp
  refine ⟨729 * C, by positivity, fun N _ r σ hr hrN hrσ x => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have hσ0 : 0 < σ := hr0.trans_le hrσ
  have hN : (0 : ℝ) < N := hr0.trans_le hrN
  have hx := torusNorm_nonneg x
  set ρ : ℝ := r + torusNorm x with hρ
  have hρ0 : 0 < ρ := by positivity
  rcases le_total σ N with hσN | hσN
  · have h1 := key N σ (hr.trans hrσ) hσN x
    have h2 : ρ ≤ σ + torusNorm x := by rw [hρ]; gcongr
    have hp : 0 < σ + torusNorm x := by positivity
    constructor
    · calc _ ≤ C * (σ ^ 3 / (σ + torusNorm x) ^ 6) := h1
        _ ≤ C * (σ ^ 3 / ρ ^ 6) := by gcongr
        _ ≤ 729 * C * (σ ^ 3 / ρ ^ 6) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith
    · have h3 : σ ^ 3 / (σ + torusNorm x) ^ 6 ≤ (ρ ^ 3)⁻¹ := by
        calc σ ^ 3 / (σ + torusNorm x) ^ 6 ≤ (σ + torusNorm x) ^ 3 / (σ + torusNorm x) ^ 6 := by gcongr; linarith
          _ = ((σ + torusNorm x) ^ 3)⁻¹ := by field_simp
          _ ≤ _ := by gcongr
      calc _ ≤ C * (σ ^ 3 / (σ + torusNorm x) ^ 6) := h1
        _ ≤ C * (ρ ^ 3)⁻¹ := by gcongr
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith
  · have h1 := (torusHeatKernel_le_zero (pow_le_pow_left₀ hN.le hσN 2) x).trans (key N N (by linarith) le_rfl 0)
    rw [torusNorm_zero, add_zero] at h1
    have h2 : ρ ≤ 3 * N := by
      rw [hρ]
      linarith [torusNorm_le_side x]
    have h3 : (N : ℝ) ^ 3 / N ^ 6 = ((N : ℝ) ^ 3)⁻¹ := by field_simp
    rw [h3] at h1
    have h4 : ((N : ℝ) ^ 3)⁻¹ ≤ 27 * (ρ ^ 3)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
      calc ρ ^ 3 ≤ (3 * N) ^ 3 := by gcongr
        _ = _ := by ring
    have h5 : (ρ ^ 3)⁻¹ ≤ 27 * (σ ^ 3 / ρ ^ 6) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      have he : (ρ ^ 3)⁻¹ * ρ ^ 6 = ρ ^ 3 := by field_simp
      calc (ρ ^ 3)⁻¹ * ρ ^ 6 = ρ ^ 3 := he
        _ ≤ (3 * (N : ℝ)) ^ 3 := by gcongr
        _ = 27 * (N : ℝ) ^ 3 := by ring
        _ ≤ _ := by gcongr
    have hq : 0 < (ρ ^ 3)⁻¹ := by positivity
    constructor
    · calc _ ≤ C * ((N : ℝ) ^ 3)⁻¹ := h1
        _ ≤ C * (27 * (27 * (σ ^ 3 / ρ ^ 6))) := by gcongr; linarith
        _ = _ := by ring
    · calc _ ≤ C * ((N : ℝ) ^ 3)⁻¹ := h1
        _ ≤ C * (27 * (ρ ^ 3)⁻¹) := by gcongr
        _ ≤ _ := by nlinarith [mul_pos hC hq]

private theorem heat_integrable {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) (x : TorusSite N) :
    IntegrableOn (fun t => torusHeatKernel N t x * t ^ (-1 - β)) (Ioi a) := by
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -1 - β) (by linarith) ha)
    ((continuous_torusHeatKernel x).measurable.mul (by fun_prop)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => ?_))
  have ht0 : 0 < t := ha.trans ht
  have hp : 0 ≤ t ^ (-1 - β) := by positivity
  have h0 := Kernels.torusHeatKernel_nonneg N ht0.le x
  rw [Real.norm_of_nonneg (mul_nonneg h0 hp)]
  refine mul_le_of_le_one_left hp ?_
  rw [← Kernels.sum_torusHeatKernel N t]
  exact Finset.single_le_sum (f := fun x => torusHeatKernel N t x) (fun y _ => Kernels.torusHeatKernel_nonneg N ht0.le y) (Finset.mem_univ x)

/-- The first moment. -/
private theorem moment_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], ∀ ε ∈ Icc (0 : ℝ) (1 / 5), ∀ r : ℝ, 1 ≤ r →
    ∑ x : TorusSite N, torusNorm x * torusCutKernel N ε r x ≤ C * r * cutMass ε r := by
  obtain ⟨C, hC, h⟩ := wsum_heat_le 1
  refine ⟨4 * C, by positivity, fun N _ ε hε r hr => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have hr2 : 0 < r ^ 2 := by positivity
  obtain ⟨hβ, hβ1⟩ := Cutoff.half_alphaExp_bounds hε.1 hε.2
  set β := alphaExp ε / 2 with hβdef
  have hα : alphaExp ε = 2 * β := by rw [hβdef]; ring
  have hG : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (by linarith)
  have hc := Cutoff.subordConst_pos hε.1 hε.2
  have hheat (t : ℝ) (ht : r ^ 2 < t) : ∑ x : TorusSite N, torusNorm x * torusHeatKernel N t x ≤ C * t ^ (1 / 2 : ℝ) := by
    have ht0 : 0 < t := hr2.trans ht
    have hs : 1 ≤ √t := Real.one_le_sqrt.mpr ((one_le_pow₀ hr).trans ht.le)
    have h1 := h N √t hs
    rw [Real.sq_sqrt ht0.le] at h1
    rw [← Real.sqrt_eq_rpow, mul_comm C]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg t))
    rw [wsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hK := Kernels.torusHeatKernel_nonneg N ht0.le x
    have hs0 : 0 < √t := one_pos.trans_le hs
    rw [abs_of_nonneg hK, pow_one, mul_left_comm, mul_comm (torusNorm x)]
    refine mul_le_mul_of_nonneg_left ?_ hK
    unfold wt
    rw [mul_add, mul_div_cancel₀ _ hs0.ne', mul_one]
    exact le_add_of_nonneg_left hs0.le
  have hint (x : TorusSite N) := (heat_integrable (β := β) (by linarith) hr2 x).const_mul (torusNorm x)
  have h1 : ∑ x : TorusSite N, torusNorm x * torusCutKernel N ε r x =
      subordConst ε * ∫ t in Ioi (r ^ 2), ∑ x : TorusSite N, torusNorm x * (torusHeatKernel N t x * t ^ (-1 - β)) := by
    rw [integral_finsetSum _ fun x _ => hint x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_const_mul, torusCutKernel, ← hβdef]
    ring
  have hi2 : IntegrableOn (fun t : ℝ => C * t ^ (-(1 / 2) - β)) (Ioi (r ^ 2)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hr2).const_mul C
  have h2 : ∫ t in Ioi (r ^ 2), ∑ x : TorusSite N, torusNorm x * (torusHeatKernel N t x * t ^ (-1 - β)) ≤ ∫ t in Ioi (r ^ 2), C * t ^ (-(1 / 2) - β) := by
    refine setIntegral_mono_on (integrable_finsetSum _ fun x _ => hint x) hi2 measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := hr2.trans ht
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (hheat t ht) (Real.rpow_nonneg ht0.le _)).trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add ht0]
    congr 2
    ring
  have h3 : ∫ t in Ioi (r ^ 2), C * t ^ (-(1 / 2) - β) = C * (r * r ^ (-(2 * β)) / (β - 1 / 2)) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hr2, KernelBounds.sq_rpow hr0]
    have : r ^ (2 * (-(1 / 2) - β + 1)) = r * r ^ (-(2 * β)) := by
      nth_rw 2 [← Real.rpow_one r]
      rw [← Real.rpow_add hr0]
      congr 1
      ring
    rw [this, show -(1 / 2) - β + 1 = -(β - 1 / 2) by ring, neg_div_neg_eq]
  have hp : 0 < r ^ (-(2 * β)) := by positivity
  have h4 : r * r ^ (-(2 * β)) / (β - 1 / 2) ≤ 4 * (r * r ^ (-(2 * β))) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_pos hr0 hp]
  rw [h1]
  calc _ ≤ subordConst ε * (C * (4 * (r * r ^ (-(2 * β))))) := by
        refine mul_le_mul_of_nonneg_left (h2.trans (h3.le.trans ?_)) hc.le
        gcongr
    _ = β * (4 * C * r * cutMass ε r) := by
        rw [subordConst, cutMass, ← hβdef, hα]
        ring
    _ ≤ _ := by
        refine mul_le_of_le_one_left ?_ (by linarith)
        unfold cutMass
        rw [← hβdef]
        positivity

/-- The pointwise bound. -/
private theorem point_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], ∀ ε ∈ Icc (0 : ℝ) (1 / 5), ∀ r : ℝ, 1 ≤ r → r ≤ N → ∀ x : TorusSite N,
    torusCutKernel N ε r x ≤ C * cutMass ε r * (r ^ (-3 : ℝ) * (1 + torusNorm x / r) ^ (-3 - alphaExp ε)) := by
  obtain ⟨C, hC, h⟩ := heat_min_le
  refine ⟨4 * C, by positivity, fun N _ ε hε r hr hrN x => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have hr2 : 0 < r ^ 2 := by positivity
  obtain ⟨hβ, hβ1⟩ := Cutoff.half_alphaExp_bounds hε.1 hε.2
  set β := alphaExp ε / 2 with hβdef
  have hα : alphaExp ε = 2 * β := by rw [hβdef]; ring
  have hG : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (by linarith)
  have hc := Cutoff.subordConst_pos hε.1 hε.2
  have hx := torusNorm_nonneg x
  set ρ : ℝ := r + torusNorm x with hρ
  have hrρ : r ≤ ρ := by rw [hρ]; linarith
  have hρ0 : 0 < ρ := hr0.trans_le hrρ
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hle : r ^ 2 ≤ ρ ^ 2 := by gcongr
  have hb (t : ℝ) (ht : r ^ 2 < t) : torusHeatKernel N t x ≤ C * (ρ ^ 6)⁻¹ * t ^ (3 / 2 : ℝ) ∧ torusHeatKernel N t x ≤ C * (ρ ^ 3)⁻¹ := by
    have ht0 : 0 < t := hr2.trans ht
    have h1 := h N r √t hr hrN (Real.le_sqrt_of_sq_le ht.le) x
    rw [Real.sq_sqrt ht0.le, ← hρ] at h1
    have h2 : √t ^ 3 = t ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      norm_num
    rw [h2] at h1
    exact ⟨h1.1.trans_eq (by ring), h1.2⟩
  have hint := heat_integrable (β := β) (by linarith) hr2 x
  have hsplit : ∫ t in Ioi (r ^ 2), torusHeatKernel N t x * t ^ (-1 - β) =
      (∫ t in Ioc (r ^ 2) (ρ ^ 2), torusHeatKernel N t x * t ^ (-1 - β)) + ∫ t in Ioi (ρ ^ 2), torusHeatKernel N t x * t ^ (-1 - β) := by
    rw [← Ioc_union_Ioi_eq_Ioi hle, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hle))]
  have hi1 : IntegrableOn (fun t : ℝ => C * (ρ ^ 6)⁻¹ * t ^ (1 / 2 - β)) (Ioc 0 (ρ ^ 2)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hρ2.le).mp (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
  have h1 : ∫ t in Ioc (r ^ 2) (ρ ^ 2), torusHeatKernel N t x * t ^ (-1 - β) ≤ 2 * C * ρ ^ (-3 - 2 * β) := by
    calc _ ≤ ∫ t in Ioc (r ^ 2) (ρ ^ 2), C * (ρ ^ 6)⁻¹ * t ^ (1 / 2 - β) := by
          refine setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self) (hi1.mono_set (Ioc_subset_Ioc_left hr2.le)) measurableSet_Ioc fun t ht => ?_
          have ht0 : 0 < t := hr2.trans ht.1
          refine (mul_le_mul_of_nonneg_right (hb t ht.1).1 (Real.rpow_nonneg ht0.le _)).trans_eq ?_
          rw [mul_assoc (C * _), ← Real.rpow_add ht0]
          congr 2
          ring
      _ ≤ ∫ t in Ioc 0 (ρ ^ 2), C * (ρ ^ 6)⁻¹ * t ^ (1 / 2 - β) :=
          setIntegral_mono_set hi1 ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht => by
            have := ht.1.le
            positivity)) (Ioc_subset_Ioc_left hr2.le).eventuallyLE
      _ = C * (ρ ^ (-3 - 2 * β) / (3 / 2 - β)) := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le hρ2.le, integral_rpow (Or.inl (by linarith)),
            Real.zero_rpow (by linarith), sub_zero, KernelBounds.sq_rpow hρ0, show (1 / 2 - β + 1) = 3 / 2 - β by ring]
          have : (ρ ^ 6)⁻¹ * ρ ^ (2 * (3 / 2 - β)) = ρ ^ (-3 - 2 * β) := by
            rw [← Real.rpow_natCast, ← Real.rpow_neg hρ0.le, ← Real.rpow_add hρ0]
            congr 1
            push_cast
            ring
          rw [← this]
          ring
      _ ≤ C * (2 * ρ ^ (-3 - 2 * β)) := by
          refine mul_le_mul_of_nonneg_left ?_ hC.le
          have hp : 0 < ρ ^ (-3 - 2 * β) := by positivity
          rw [div_le_iff₀ (by linarith)]
          nlinarith
      _ = _ := by ring
  have hi2 : IntegrableOn (fun t : ℝ => C * (ρ ^ 3)⁻¹ * t ^ (-1 - β)) (Ioi (ρ ^ 2)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hρ2).const_mul _
  have h2 : ∫ t in Ioi (ρ ^ 2), torusHeatKernel N t x * t ^ (-1 - β) ≤ 2 * C * ρ ^ (-3 - 2 * β) := by
    calc _ ≤ ∫ t in Ioi (ρ ^ 2), C * (ρ ^ 3)⁻¹ * t ^ (-1 - β) := by
          refine setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi hle)) hi2 measurableSet_Ioi fun t ht => ?_
          exact mul_le_mul_of_nonneg_right (hb t (hle.trans_lt ht)).2 (Real.rpow_nonneg (hρ2.trans ht).le _)
      _ = C * (ρ ^ (-3 - 2 * β) / β) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hρ2, KernelBounds.sq_rpow hρ0, show -1 - β + 1 = -β by ring, neg_div_neg_eq]
          have : (ρ ^ 3)⁻¹ * ρ ^ (2 * -β) = ρ ^ (-3 - 2 * β) := by
            rw [← Real.rpow_natCast, ← Real.rpow_neg hρ0.le, ← Real.rpow_add hρ0]
            congr 1
            push_cast
            ring
          rw [← this]
          ring
      _ ≤ C * (2 * ρ ^ (-3 - 2 * β)) := by
          refine mul_le_mul_of_nonneg_left ?_ hC.le
          have hp : 0 < ρ ^ (-3 - 2 * β) := by positivity
          rw [div_le_iff₀ (by linarith)]
          nlinarith
      _ = _ := by ring
  have h3 : ρ ^ (-3 - 2 * β) = r ^ (-(2 * β)) * (r ^ (-3 : ℝ) * (1 + torusNorm x / r) ^ (-3 - 2 * β)) := by
    have h4 : ρ = r * (1 + torusNorm x / r) := by rw [hρ]; field_simp
    rw [h4, Real.mul_rpow hr0.le (by positivity), ← mul_assoc, ← Real.rpow_add hr0]
    congr 2
    ring
  have hp : 0 < r ^ (-3 : ℝ) * (1 + torusNorm x / r) ^ (-3 - 2 * β) := by positivity
  rw [torusCutKernel, ← hβdef, hα, hsplit]
  calc _ ≤ subordConst ε * (4 * C * ρ ^ (-3 - 2 * β)) := by
        refine mul_le_mul_of_nonneg_left ?_ hc.le
        linarith
    _ = β * (4 * C * cutMass ε r * (r ^ (-3 : ℝ) * (1 + torusNorm x / r) ^ (-3 - 2 * β))) := by
        rw [h3, subordConst, cutMass, ← hβdef, hα]
        ring
    _ ≤ _ := by
        refine mul_le_of_le_one_left ?_ (by linarith)
        have hd : 0 < cutMass ε r := by
          unfold cutMass
          rw [← hβdef]
          positivity
        positivity

end LowerKernel

open LowerKernel

/-- **The kernel of `D_r` on the torus** (`Phi44Eps.CutKernelSize.Stmt`, lines 179, 9060, 9237). -/
theorem cutKernelSize : Phi44Eps.CutKernelSize.Stmt := by
  obtain ⟨C₁, hC₁, h₁⟩ := moment_le
  obtain ⟨C₂, hC₂, h₂⟩ := point_le
  refine ⟨C₁ + C₂, by positivity, fun N _ ε hε r hr => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  obtain ⟨h3, h4⟩ := ((kernelRowSums ε hε).2.2.2 N).2 r hr0
  have hd : 0 ≤ cutMass ε r := by
    rw [← h4]
    exact Finset.sum_nonneg fun x _ => h3 x
  refine ⟨h3, h4, (h₁ N ε hε r hr).trans ?_, fun hrN x => (h₂ N ε hε r hr hrN x).trans ?_⟩
  · gcongr
    linarith
  · have := torusNorm_nonneg x
    gcongr
    linarith

end Phi44Eps.Proofs
