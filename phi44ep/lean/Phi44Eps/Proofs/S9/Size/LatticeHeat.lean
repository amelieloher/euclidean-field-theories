module

public import Phi44Eps.Defs.Core.Kernels
public import Phi44Eps.Proofs.S9.Size.HeatBounds
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S20.Kernels.Heat
import Phi44Eps.Proofs.S20.Kernels.Periodic
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S5.Sources.Test

/-!
# The heat kernel of `ℤ³`

The bounds `HeatBounds` for the heat kernel of `ℤ³` (`exists_latticeBounds`), from (e.ferro.heat), `paper/phi44eps.tex`, line 970, and the distances from a point of `ℝ³` (`latticeView`). The sums over `ℤ³` are limits of sums over
large tori.
-/

public section

open scoped ENNReal

namespace Phi44Eps.Proofs.ObsSize

private theorem heatKernel_neg (t : ℝ) (x : Site) : heatKernel t (-x) = heatKernel t x := by
  have h (p : Space) : momentumDot p (-x) = -momentumDot p x := by simp [momentumDot]
  simp only [heatKernel, laplaceKernel, h, Real.cos_neg]

theorem latticeFamily : HeatFamily heatKernel where
  cont := Kernels.continuous_heatKernel
  nonneg _ ht := Kernels.heatKernel_nonneg ht
  hasSum_one _ ht := Kernels.hasSum_heatKernel ht
  conv _ _ _ ht x := Kernels.hasSum_heatKernel_mul ht x
  even := heatKernel_neg

theorem siteNorm_neg (x : Site) : siteNorm (-x) = siteNorm x := by
  have h := Sources.siteNorm_sub_comm 0 x
  rwa [zero_sub, sub_zero] at h

private theorem siteNorm_single (k : Fin 3) : siteNorm (Pi.single k 1) = 1 := by
  rw [siteNorm_eq, Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (by simp)]
  simp

private theorem weight_pos {s : ℝ} (hs : 1 ≤ s) (x : Site) : 0 < 1 + siteNorm x / s := by
  have := div_nonneg (FiniteSet.siteNorm_nonneg x) (by linarith : (0 : ℝ) ≤ s)
  linarith

/-- The sum of `(1 + |x|/s)⁻⁶` over `ℤ³`. -/
private theorem lattice_riemann {s : ℝ} (hs : 1 ≤ s) : ∑' x : Site, ENNReal.ofReal ((1 + siteNorm x / s) ^ 6)⁻¹ ≤ ENNReal.ofReal (64 * s ^ 3) := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  obtain ⟨n, hn⟩ := FiniteSet.exists_subset_box F
  have hcube (x : Site) (hx : x ∈ F) : InTorusCube (2 * n + 1) x := FiniteSet.inTorusCube_of_mem_box le_rfl (hn hx)
  have hinj := FiniteSet.embedsInTorus_of_cube hcube
  have hw (x : TorusSite (2 * n + 1)) : 0 ≤ (LowerKernel.wt s x ^ 6)⁻¹ := inv_nonneg.2 (pow_nonneg (LowerKernel.wt_pos (by linarith) x).le 6)
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => (inv_pos.2 (pow_pos (weight_pos hs x) 6)).le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ x ∈ F, ((1 + siteNorm x / s) ^ 6)⁻¹ = ∑ x ∈ F, (LowerKernel.wt s (torusProj (2 * n + 1) x) ^ 6)⁻¹ := Finset.sum_congr rfl fun x hx => by
        rw [LowerKernel.wt, FiniteSet.torusNorm_of_cube (hcube x hx)]
    _ = ∑ y ∈ F.image (torusProj (2 * n + 1)), (LowerKernel.wt s y ^ 6)⁻¹ := (Finset.sum_image (f := fun y => (LowerKernel.wt s y ^ 6)⁻¹) hinj).symm
    _ ≤ ∑ y, (LowerKernel.wt s y ^ 6)⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => hw y
    _ ≤ _ := LowerKernel.sum_inv_wt_le hs

/-- (e.ferro.heat) with the weights `(1 + |x|/s)⁻ᴹ`. -/
private theorem lattice_differences (k M : ℕ) : ∃ C > (0 : ℝ), ∀ dirs : List (Fin 3), dirs.length = k → ∀ s, 1 ≤ s → ∀ x : Site,
    |gdiffs (fun k => Pi.single k 1) dirs (heatKernel (s ^ 2)) x| ≤ C * (s ^ (3 + k))⁻¹ * ((1 + siteNorm x / s) ^ M)⁻¹ := by
  obtain ⟨C, hC⟩ := heatKernelBounds.1 k 1 one_pos
  refine ⟨(|C| + 1) * (M.factorial * ((1 : ℝ)⁻¹ ^ M * Real.exp 1)), by positivity, fun dirs hd s hs x => ?_⟩
  have hs0 : 0 < s := by linarith
  have h := hC (s ^ 2) (one_le_pow₀ hs) x dirs hd
  have e1 : (s ^ 2) ^ (-((3 + k : ℝ) / 2)) = (s ^ (3 + k))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le, ← Real.rpow_natCast, ← Real.rpow_neg hs0.le]
    congr 1
    push_cast
    ring
  rw [e1, Real.sqrt_sq hs0.le, one_mul] at h
  have h1 := LowerKernel.one_add_pow_le_exp M one_pos (div_nonneg (FiniteSet.siteNorm_nonneg x) hs0.le)
  rw [one_mul] at h1
  set E : ℝ := M.factorial * ((1 : ℝ)⁻¹ ^ M * Real.exp 1) with hE
  have hE0 : 0 < E := by positivity
  have hw := pow_pos (weight_pos hs x) M
  have h2 : Real.exp (-(siteNorm x / s)) ≤ E * ((1 + siteNorm x / s) ^ M)⁻¹ := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hw, inv_mul_le_iff₀ (Real.exp_pos _), mul_comm (Real.exp _)]
    exact h1
  have h3 : C ≤ |C| + 1 := (le_abs_self C).trans (by linarith)
  have h4 : 0 < (s ^ (3 + k))⁻¹ := by positivity
  calc _ ≤ C * (s ^ (3 + k))⁻¹ * Real.exp (-(siteNorm x / s)) := h
    _ ≤ (|C| + 1) * (s ^ (3 + k))⁻¹ * (E * ((1 + siteNorm x / s) ^ M)⁻¹) := by gcongr
    _ = _ := by ring

/-- **The heat kernel of `ℤ³`.** -/
theorem exists_latticeBounds : ∃ (c W : ℝ) (D : ℕ → ℝ), HeatBounds heatKernel siteNorm (fun k => Pi.single k 1) c W D fun _ => True := by
  choose Ck hCk hk using lattice_differences
  let D : ℕ → ℝ := fun M => Ck 0 M + Ck 1 M + Ck 2 M
  have hle (k M : ℕ) (h : k ≤ 2) : Ck k M ≤ D M := by
    have h1 := hCk 0 M; have h2 := hCk 1 M; have h3 := hCk 2 M
    simp only [D]
    interval_cases k <;> linarith
  have hD0 (M : ℕ) : 0 ≤ D M := (hCk 0 M).le.trans (hle 0 M (by omega))
  have hdiff (M : ℕ) (dirs : List (Fin 3)) (hd : dirs.length ≤ 2) (s : ℝ) (hs : 1 ≤ s) (x : Site) :
      |gdiffs (fun k => Pi.single k 1) dirs (heatKernel (s ^ 2)) x| ≤ D M * (s ^ (3 + dirs.length))⁻¹ * ((1 + siteNorm x / s) ^ M)⁻¹ := by
    have h1 := weight_pos hs x
    have h2 := hle dirs.length M hd
    have h3 : 0 < s := by linarith
    refine (hk dirs.length M dirs rfl s hs x).trans ?_
    gcongr
  have hzero (M : ℕ) (s : ℝ) (hs : 1 ≤ s) (x : Site) : heatKernel (s ^ 2) x ≤ D M * (s ^ 3)⁻¹ * ((1 + siteNorm x / s) ^ M)⁻¹ := (le_abs_self _).trans (hdiff M [] (by simp) s hs x)
  refine ⟨heatKernel 1 0, D 7 * 64, D, ?_⟩
  exact {
    family := latticeFamily
    dist_nonneg := FiniteSet.siteNorm_nonneg
    dist_step := fun k x => by
      have h := Sources.siteNorm_add_le (x + Pi.single k 1) (-Pi.single k 1)
      rwa [add_neg_cancel_right, siteNorm_neg, siteNorm_single] at h
    const_nonneg := hD0
    origin_pos := Kernels.heatKernel_pos one_pos 0
    origin := le_rfl
    length_mono := fun _ _ _ _ => trivial
    weight := fun M s hs x => by
      have h1 := inv_pos.2 (pow_pos (weight_pos hs x) M)
      have h2 : (s ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hs)
      exact (hzero M s hs x).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hD0 M) h2) h1.le)
    first := fun s hs => by
      have hs0 : 0 < s := by linarith
      have h0 : 0 ≤ D 7 * (s ^ 3)⁻¹ := mul_nonneg (hD0 7) (by positivity)
      calc _ ≤ ∑' x : Site, ENNReal.ofReal (D 7 * (s ^ 3)⁻¹) * ENNReal.ofReal ((1 + siteNorm x / s) ^ 6)⁻¹ := ENNReal.tsum_le_tsum fun x => by
            have hw := weight_pos hs x
            rw [← ENNReal.ofReal_mul h0]
            refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (hzero 7 s hs x) hw.le).trans_eq ?_)
            rw [mul_assoc, pow_succ (1 + siteNorm x / s) 6, mul_inv, mul_assoc _ (1 + siteNorm x / s)⁻¹, inv_mul_cancel₀ hw.ne', mul_one, mul_assoc]
        _ ≤ ENNReal.ofReal (D 7 * (s ^ 3)⁻¹) * ENNReal.ofReal (64 * s ^ 3) := by
            rw [ENNReal.tsum_mul_left]
            exact mul_le_mul_right (lattice_riemann hs) _
        _ = _ := by
            rw [← ENNReal.ofReal_mul h0]
            congr 1
            field_simp
    differences := fun M dirs hd s hs _ x => hdiff M dirs hd s hs x
    far := fun r hr _ s hs => ⟨s, hs, hzero 4 s (hr.trans hs)⟩
    riemann := fun s hs => lattice_riemann hs }

/-- The distances from a point of `ℝ³`. -/
theorem latticeView (x : Space) {r B : ℝ} (hr : 1 ≤ r) (hB : 46656 ≤ B) : IsView siteNorm (fun z : Site => ‖siteToSpace z - x‖) r B where
  dist_nonneg _ := norm_nonneg _
  triangle z w := by
    rw [siteNorm_sub, ← norm_sub_rev (siteToSpace w)]
    have h := norm_add_le (siteToSpace w - siteToSpace z) (siteToSpace z - x)
    rwa [sub_add_sub_cancel] at h
  riemann := by
    have hr0 : 0 < r := by linarith
    let x₀ : Site := fun i => ⌊x i⌋
    have h0 : ‖siteToSpace x₀ - x‖ ≤ 2 := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.2 ⟨zero_le_two, ?_⟩
      have h1 (i : Fin 3) : ‖(siteToSpace x₀ - x) i‖ ^ 2 ≤ 1 := by
        have h2 : (siteToSpace x₀ - x) i = (⌊x i⌋ : ℝ) - x i := by simp [siteToSpace, x₀]
        rw [h2, Real.norm_eq_abs, sq_abs]
        have h3 := Int.floor_le (x i)
        have h4 := Int.lt_floor_add_one (x i)
        nlinarith
      rw [Fin.sum_univ_three]
      linarith [h1 0, h1 1, h1 2]
    have h1 (z : Site) : ENNReal.ofReal ((1 + ‖siteToSpace z - x‖ / r) ^ 6)⁻¹ ≤ ENNReal.ofReal 729 * ENNReal.ofReal ((1 + siteNorm (z - x₀) / r) ^ 6)⁻¹ := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hw := weight_pos hr (z - x₀)
      have hv : 0 < 1 + ‖siteToSpace z - x‖ / r := by positivity
      have h2 : siteNorm (z - x₀) ≤ ‖siteToSpace z - x‖ + 2 := by
        rw [siteNorm_sub]
        have h3 := norm_sub_le (siteToSpace z - x) (siteToSpace x₀ - x)
        rw [sub_sub_sub_cancel_right] at h3
        linarith
      have h3 : 1 + siteNorm (z - x₀) / r ≤ 3 * (1 + ‖siteToSpace z - x‖ / r) := by
        have h4 : siteNorm (z - x₀) / r ≤ ‖siteToSpace z - x‖ / r + 2 / r := by rw [← add_div]; exact div_le_div_of_nonneg_right h2 hr0.le
        have h5 : 2 / r ≤ 2 := div_le_self zero_le_two hr
        have h6 : 0 ≤ ‖siteToSpace z - x‖ / r := by positivity
        linarith
      have h4 := pow_le_pow_left₀ hw.le h3 6
      rw [mul_pow, show (3 : ℝ) ^ 6 = 729 by norm_num] at h4
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hw 6), ← div_eq_inv_mul, div_le_iff₀ (pow_pos hv 6)]
      exact h4
    calc _ ≤ ∑' z : Site, ENNReal.ofReal 729 * ENNReal.ofReal ((1 + siteNorm (z - x₀) / r) ^ 6)⁻¹ := ENNReal.tsum_le_tsum h1
      _ ≤ ENNReal.ofReal 729 * ENNReal.ofReal (64 * r ^ 3) := by
          have h2 : ∑' z : Site, ENNReal.ofReal ((1 + siteNorm (z - x₀) / r) ^ 6)⁻¹ = ∑' z : Site, ENNReal.ofReal ((1 + siteNorm z / r) ^ 6)⁻¹ :=
            (Equiv.subRight x₀).tsum_eq fun z => ENNReal.ofReal ((1 + siteNorm z / r) ^ 6)⁻¹
          rw [ENNReal.tsum_mul_left, h2]
          exact mul_le_mul_right (lattice_riemann hr) _
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : 0 < r ^ 3 := by positivity
          nlinarith

end Phi44Eps.Proofs.ObsSize
