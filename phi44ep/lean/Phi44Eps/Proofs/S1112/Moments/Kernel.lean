module

public import Phi44Eps.Defs.Core.Kernels
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Phi44Eps.Proofs.Foundations.Pressure.Cubes
import Phi44Eps.Proofs.S5.Infrared.BoxSum
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S5.KernelBounds.Kinetic
import Phi44Eps.Proofs.S8.Mass.Kernels
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Quadratic forms of the Green function

Paper `paper/phi44eps.tex`, lines 3783–3790 and 3841. For a function `0 ≤ q ≤ A` on a finite set with sum at most `B`, and `ρ ≥ 1`, the bounds of `A⁻¹` give
`∑_y A⁻¹(x-y) q(y) ≤ C (A ρ^α + B ρ^{α-3})` (`exists_green_row_le`). With `q = D_r(x-·)`, `A = C r^{-3-α}`, `B = r^{-α}` and `ρ = r` this is
`⟨D_r(x,·), A⁻¹ D_r(x,·)⟩ ≤ C r^{-3-α}` (`exists_cut_green_cut_le`).
-/

public section

open Finset MeasureTheory

namespace Phi44Eps.Proofs.ScalingMoments

theorem alphaExp_mem {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) : 3 / 2 ≤ alphaExp ε ∧ alphaExp ε ≤ 8 / 5 := by
  unfold alphaExp
  constructor <;> linarith [hε.1, hε.2]

private theorem lt_siteNorm_of_notMem_box {n : ℕ} {x : Site} (hx : x ∉ box n) : (n : ℝ) < siteNorm x := by
  rw [Infrared.mem_box_iff] at hx
  push Not at hx
  obtain ⟨k, hk⟩ := hx
  have h' : (n : ℝ) < |(x k : ℝ)| := by exact_mod_cast hk
  exact h'.trans_le (KernelBounds.abs_coord_le_siteNorm x k)

theorem greenKernel_nonneg {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (w : Site) : 0 ≤ greenKernel ε w := by
  obtain ⟨c, hc, C₂, H₂⟩ := kineticKernelBounds
  rcases eq_or_ne w 0 with rfl | hw
  · exact hc.le.trans (H₂ ε hε).2.2.2.1
  · have hn : 0 ≤ siteNorm w := norm_nonneg _
    exact (by positivity : (0 : ℝ) ≤ c * siteNorm w ^ (alphaExp ε - 3)).trans ((H₂ ε hε).1 w hw).2.2.1

/-- The Green function applied to a bounded function with a bounded sum. -/
theorem exists_green_row_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (S : Finset Site) (q : Site → ℝ) (A B ρ : ℝ), (∀ y, 0 ≤ q y) → (∀ y, q y ≤ A) →
    ∑ y ∈ S, q y ≤ B → 1 ≤ ρ → ∀ x : Site, ∑ y ∈ S, greenKernel ε (x - y) * q y ≤ C * (A * ρ ^ alphaExp ε + B * ρ ^ (alphaExp ε - 3)) := by
  classical
  obtain ⟨C₁, hC₁, H₁⟩ := Infrared.exists_sum_box_greenKernel_le
  obtain ⟨c, hc, C₂, H₂⟩ := kineticKernelBounds
  have hC₂ : 0 ≤ C₂ := by
    obtain ⟨-, -, -, h1, h2⟩ := H₂ 0 ⟨le_rfl, by norm_num⟩
    linarith
  refine ⟨4 * C₁ + C₂, by positivity, fun ε hε S q A B ρ hq hA hB hρ x => ?_⟩
  have hα := alphaExp_mem hε
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hG := greenKernel_nonneg hε
  have hA0 : 0 ≤ A := (hq 0).trans (hA 0)
  have hB0 : 0 ≤ B := (sum_nonneg fun y _ => hq y).trans hB
  set n := ⌈ρ⌉₊ with hn
  have hn1 : 1 ≤ n := Nat.one_le_ceil_iff.2 hρ0
  have hρn : ρ ≤ n := Nat.le_ceil ρ
  have hn2 : (n : ℝ) ≤ 2 * ρ := (Nat.ceil_lt_add_one hρ0.le).le.trans (by linarith)
  rw [← sum_filter_add_sum_filter_not S (fun y => x - y ∈ box n)]
  have near : ∑ y ∈ S with x - y ∈ box n, greenKernel ε (x - y) * q y ≤ 4 * C₁ * (A * ρ ^ alphaExp ε) := by
    calc ∑ y ∈ S with x - y ∈ box n, greenKernel ε (x - y) * q y ≤ ∑ y ∈ S with x - y ∈ box n, greenKernel ε (x - y) * A :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hA y) (hG _)
      _ = (∑ w ∈ (S.filter fun y => x - y ∈ box n).image fun y => x - y, greenKernel ε w) * A := by
          rw [sum_mul, sum_image fun a _ b _ h => sub_right_injective h]
      _ ≤ (∑ w ∈ box n, greenKernel ε w) * A := by
          refine mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ => hG w) hA0
          obtain ⟨y, hy, rfl⟩ := mem_image.1 hw
          exact (mem_filter.1 hy).2
      _ ≤ (C₁ * (4 * ρ ^ alphaExp ε)) * A := by
          refine mul_le_mul_of_nonneg_right ((H₁ ε hε n hn1).trans (mul_le_mul_of_nonneg_left ?_ hC₁)) hA0
          calc (n : ℝ) ^ alphaExp ε ≤ (2 * ρ) ^ alphaExp ε := Real.rpow_le_rpow (by positivity) hn2 (by linarith)
            _ = 2 ^ alphaExp ε * ρ ^ alphaExp ε := Real.mul_rpow (by norm_num) hρ0.le
            _ ≤ 2 ^ (2 : ℝ) * ρ ^ alphaExp ε := by
                gcongr
                · norm_num
                · linarith
            _ = 4 * ρ ^ alphaExp ε := by norm_num
      _ = _ := by ring
  have far : ∑ y ∈ S with x - y ∉ box n, greenKernel ε (x - y) * q y ≤ C₂ * (B * ρ ^ (alphaExp ε - 3)) := by
    calc ∑ y ∈ S with x - y ∉ box n, greenKernel ε (x - y) * q y ≤ ∑ y ∈ S with x - y ∉ box n, C₂ * ρ ^ (alphaExp ε - 3) * q y := by
          refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_right ?_ (hq y)
          have h1 := (mem_filter.1 hy).2
          have h0 : x - y ≠ 0 := fun h => h1 (by rw [h, Infrared.mem_box_iff]; simp)
          refine ((H₂ ε hε).1 _ h0).2.2.2.trans (mul_le_mul_of_nonneg_left ?_ hC₂)
          exact Real.rpow_le_rpow_of_nonpos hρ0 (hρn.trans (lt_siteNorm_of_notMem_box h1).le) (by linarith)
      _ = C₂ * ρ ^ (alphaExp ε - 3) * ∑ y ∈ S with x - y ∉ box n, q y := (mul_sum _ _ _).symm
      _ ≤ C₂ * ρ ^ (alphaExp ε - 3) * B := by
          refine mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ => hq y).trans hB) (by positivity)
      _ = _ := by ring
  have e1 : 0 ≤ A * ρ ^ alphaExp ε := by positivity
  have e2 : 0 ≤ B * ρ ^ (alphaExp ε - 3) := by positivity
  nlinarith [mul_nonneg hC₁ e2, mul_nonneg hC₂ e1]

/-- The quadratic form of the Green function at a bounded function with a bounded sum. -/
theorem exists_green_form_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (S : Finset Site) (q : Site → ℝ) (A B ρ : ℝ), (∀ y, 0 ≤ q y) → (∀ y, q y ≤ A) →
    ∑ y ∈ S, q y ≤ B → 1 ≤ ρ → ∑ x ∈ S, ∑ y ∈ S, q x * greenKernel ε (x - y) * q y ≤ C * (B * (A * ρ ^ alphaExp ε + B * ρ ^ (alphaExp ε - 3))) := by
  obtain ⟨C, hC, H⟩ := exists_green_row_le
  refine ⟨C, hC, fun ε hε S q A B ρ hq hA hB hρ => ?_⟩
  have hA0 : 0 ≤ A := (hq 0).trans (hA 0)
  have hB0 : 0 ≤ B := (sum_nonneg fun y _ => hq y).trans hB
  calc ∑ x ∈ S, ∑ y ∈ S, q x * greenKernel ε (x - y) * q y = ∑ x ∈ S, q x * ∑ y ∈ S, greenKernel ε (x - y) * q y := by
        simp only [mul_sum, mul_assoc]
    _ ≤ ∑ x ∈ S, q x * (C * (A * ρ ^ alphaExp ε + B * ρ ^ (alphaExp ε - 3))) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (H ε hε S q A B ρ hq hA hB hρ x) (hq x)
    _ = (∑ x ∈ S, q x) * (C * (A * ρ ^ alphaExp ε + B * ρ ^ (alphaExp ε - 3))) := (sum_mul _ _ _).symm
    _ ≤ B * (C * (A * ρ ^ alphaExp ε + B * ρ ^ (alphaExp ε - 3))) := mul_le_mul_of_nonneg_right hB (by positivity)
    _ = _ := by ring

/-- `0 ≤ D_r(x) ≤ C r^{-3-α}` and `∑_x D_r(x) = d_r ≤ C r^{-α}` for `r ≥ 1` (lines 3783, 3788). -/
theorem exists_cutKernel_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ r : ℝ, 1 ≤ r →
    (∀ x, 0 ≤ cutKernel ε r x) ∧ (∀ x, cutKernel ε r x ≤ C * r ^ (-3 - alphaExp ε)) ∧ HasSum (cutKernel ε r) (cutMass ε r) ∧ cutMass ε r ≤ C * r ^ (-alphaExp ε) := by
  obtain ⟨C₁, H₁⟩ := heatKernelBounds.1 0 1 one_pos
  obtain ⟨c, hc, C₂, H₂⟩ := InsertionMass.exists_cutMass_bounds (le_refl (1 : ℝ))
  have hC₂ : 0 ≤ C₂ := by
    obtain ⟨h1, h2⟩ := H₂ 0 ⟨le_rfl, by norm_num⟩
    linarith
  have hp (t : ℝ) (ht : 1 ≤ t) (x : Site) : heatKernel t x ≤ |C₁| * t ^ (-(3 / 2) : ℝ) := by
    have h1 := H₁ t ht x [] rfl
    have ht0 : 0 < t := one_pos.trans_le ht
    have hn : 0 ≤ siteNorm x := norm_nonneg _
    have h2 : Real.exp (-(1 * siteNorm x / √t)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    simp only [iteratedLatticeDiff, List.foldr_nil, Nat.cast_zero, add_zero] at h1
    refine (le_abs_self _).trans (h1.trans ?_)
    calc C₁ * t ^ (-(3 / 2) : ℝ) * Real.exp (-(1 * siteNorm x / √t)) ≤ |C₁| * t ^ (-(3 / 2) : ℝ) * 1 := by
          gcongr
          exact le_abs_self _
      _ = _ := mul_one _
  refine ⟨C₂ * |C₁| + C₂, by positivity, fun ε hε r hr => ?_⟩
  have hα := alphaExp_mem hε
  have hr0 : 0 < r := one_pos.trans_le hr
  obtain ⟨h0, hsum⟩ := (kernelRowSums ε hε).2.2.1 r hr0
  have hΓ : 0 < Real.Gamma (1 - alphaExp ε / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hm : (Real.Gamma (1 - alphaExp ε / 2))⁻¹ ≤ C₂ := by simpa [cutMass] using (H₂ ε hε).2
  have hm0 : 0 ≤ (Real.Gamma (1 - alphaExp ε / 2))⁻¹ := (inv_pos.2 hΓ).le
  refine ⟨h0, fun x => ?_, hsum, ?_⟩
  · set a : ℝ := -(5 / 2) - alphaExp ε / 2 with ha
    have ha1 : a < -1 := by linarith
    have hr2 : 0 < r ^ 2 := by positivity
    have hr21 : 1 ≤ r ^ 2 := one_le_pow₀ hr
    have hI : ∫ t in Set.Ioi (r ^ 2), heatKernel t x * t ^ (-1 - alphaExp ε / 2) ≤ |C₁| * r ^ (-3 - alphaExp ε) := by
      calc ∫ t in Set.Ioi (r ^ 2), heatKernel t x * t ^ (-1 - alphaExp ε / 2) ≤ ∫ t in Set.Ioi (r ^ 2), |C₁| * t ^ a := by
            refine integral_mono_of_nonneg ?_ ((integrableOn_Ioi_rpow_of_lt ha1 hr2).const_mul _) ?_
            · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              have ht0 : 0 < t := hr2.trans ht
              exact mul_nonneg (Kernels.heatKernel_nonneg ht0.le x) (by positivity)
            · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              have ht0 : 0 < t := hr2.trans ht
              calc heatKernel t x * t ^ (-1 - alphaExp ε / 2) ≤ |C₁| * t ^ (-(3 / 2) : ℝ) * t ^ (-1 - alphaExp ε / 2) :=
                    mul_le_mul_of_nonneg_right (hp t (hr21.trans (le_of_lt ht)) x) (by positivity)
                _ = |C₁| * t ^ a := by
                    rw [mul_assoc, ← Real.rpow_add ht0]
                    congr 2
                    rw [ha]
                    ring
        _ = |C₁| * (-(r ^ 2) ^ (a + 1) / (a + 1)) := by rw [integral_const_mul, integral_Ioi_rpow_of_lt ha1 hr2]
        _ ≤ |C₁| * r ^ (-3 - alphaExp ε) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have e : (r ^ 2) ^ (a + 1) = r ^ (-3 - alphaExp ε) := by
              rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]
              congr 1
              rw [ha]
              push_cast
              ring
            rw [e, neg_div, ← div_neg]
            exact div_le_self (by positivity) (by linarith)
    have hs : subordConst ε ≤ C₂ := by
      rw [subordConst, div_eq_mul_inv]
      nlinarith
    have hs0 : 0 ≤ subordConst ε := by
      rw [subordConst]
      exact div_nonneg (by linarith) hΓ.le
    have hP : 0 ≤ r ^ (-3 - alphaExp ε) := by positivity
    calc cutKernel ε r x ≤ subordConst ε * (|C₁| * r ^ (-3 - alphaExp ε)) := mul_le_mul_of_nonneg_left hI hs0
      _ ≤ C₂ * (|C₁| * r ^ (-3 - alphaExp ε)) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hC₂ hP]
  · have hP : 0 ≤ r ^ (-alphaExp ε) := by positivity
    rw [cutMass, div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right (hm.trans ?_) hP
    nlinarith [mul_nonneg hC₂ (abs_nonneg C₁)]

/-- `⟨D_r(x,·), A⁻¹ D_r(x,·)⟩ ≤ C r^{-3-α}` for `r ≥ 1` (line 3785), for every finite part of the sum. -/
theorem exists_cut_green_cut_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ r : ℝ, 1 ≤ r → ∀ (x : Site) (S : Finset Site),
    ∑ y ∈ S, ∑ z ∈ S, cutKernel ε r (x - y) * greenKernel ε (y - z) * cutKernel ε r (x - z) ≤ C * r ^ (-3 - alphaExp ε) := by
  obtain ⟨C₁, hC₁, H₁⟩ := exists_green_form_le
  obtain ⟨C₂, hC₂, H₂⟩ := exists_cutKernel_le
  refine ⟨C₁ * (2 * C₂ ^ 2), by positivity, fun ε hε r hr x S => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  obtain ⟨h0, h1, h2, h3⟩ := H₂ ε hε r hr
  have hs : ∑ y ∈ S, cutKernel ε r (x - y) ≤ C₂ * r ^ (-alphaExp ε) := by
    have h4 : HasSum (fun y => cutKernel ε r (x - y)) (cutMass ε r) := (Equiv.subLeft x).hasSum_iff.2 h2
    exact (sum_le_hasSum S (fun y _ => h0 _) h4).trans h3
  refine (H₁ ε hε S (fun y => cutKernel ε r (x - y)) _ _ r (fun y => h0 _) (fun y => h1 _) hs hr).trans (le_of_eq ?_)
  have e1 : r ^ (-3 - alphaExp ε) * r ^ alphaExp ε = r ^ (-3 : ℝ) := by rw [← Real.rpow_add hr0]; congr 1; ring
  have e2 : r ^ (-alphaExp ε) * r ^ (alphaExp ε - 3) = r ^ (-3 : ℝ) := by rw [← Real.rpow_add hr0]; congr 1; ring
  have e3 : r ^ (-alphaExp ε) * r ^ (-3 : ℝ) = r ^ (-3 - alphaExp ε) := by rw [← Real.rpow_add hr0]; congr 1; ring
  calc _ = C₁ * C₂ ^ 2 * (r ^ (-alphaExp ε) * (r ^ (-3 - alphaExp ε) * r ^ alphaExp ε + r ^ (-alphaExp ε) * r ^ (alphaExp ε - 3))) := by ring
    _ = _ := by
      rw [e1, e2, ← e3]
      ring

end Phi44Eps.Proofs.ScalingMoments
