module

public import Phi44Eps.Statements.S9.SourceStatements
public import Phi44Eps.Proofs.S9.Derivatives.Sites
import Phi44Eps.Proofs.S5.GrowingSource.Main
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.KernelMoments
import Phi44Eps.Proofs.S5.Sources.Test

/-!
# Unit probes and the decay of the pair function

Paper `paper/phi44eps.tex`, lines 2785–2795 and 2815–2820, (e.src.pair). `Decaying c C ε g lam R` is the first bound of Proposition 9.1 at one law, with the conditions on its parameters. From it:

* `Decaying.pair_le`: `∑_{x,y} |q_i(x)| G_R(x,y) |q_j(y)| ≤ C e^{-c|x_i-x_j|/R}` for unit probes;
* `Decaying.mean_le`: `∑_{x,z} |q(x)| G_R(x,z) |h(z)| ≤ C |h|_{R,x₀}` for a unit probe at `x₀`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Derivatives

/-- The first bound of Proposition 9.1 for the law `E_R`, and the conditions on the parameters. -/
structure Decaying (c C ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : Prop where
  eps : ε ∈ Set.Icc (0 : ℝ) (1 / 10)
  param : IsFerroParam g (-lam)
  one_le : 1 ≤ R
  chi : cutSusceptibility ε g lam R < ⊤
  summable : Summable fun x : Site => Real.exp (c * siteNorm x / R) * twoPoint (cutLaw ε g lam R 0) x
  tsum_le : ∑' x : Site, Real.exp (c * siteNorm x / R) * twoPoint (cutLaw ε g lam R 0) x ≤ C * R ^ alphaExp ε

/-- The size `R^{-(3+α)/2}` of a unit probe. -/
@[expose] noncomputable def probeSize (ε R : ℝ) : ℝ := R ^ (-((3 + alphaExp ε) / 2))

variable {c C ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

theorem probeSize_pos (hR : 0 < R) : 0 < probeSize ε R := Real.rpow_pos_of_pos hR _

/-- `R^{-(3+α)} R³ R^α = 1`. -/
theorem probeSize_sq (hR : 0 < R) : probeSize ε R ^ 2 * (R ^ 3 * R ^ alphaExp ε) = 1 := by
  rw [probeSize, ← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_natCast, ← Real.rpow_add hR, ← Real.rpow_add hR]
  convert Real.rpow_zero R using 2
  push_cast
  ring

theorem probe_finite {x : Space} {q : Field} (hq : IsUnitProbe ε R x q) : q.support.Finite := by
  have h : ∀ F : Finset Site, (F : Set Site) ⊆ q.support → #F ≤ ⌈27 * (max 1 R) ^ 3⌉₊ := fun F hF => by
    have h1 := card_le_of_ball (le_max_left 1 R) x F fun z hz => by
      by_contra h2
      exact hF hz (hq.2 z ((le_max_right 1 R).trans_lt (not_le.1 h2)))
    exact_mod_cast h1.trans (Nat.le_ceil _)
  by_contra hs
  obtain ⟨F, hF, hF2⟩ := Set.Infinite.exists_subset_card_eq hs (⌈27 * (max 1 R) ^ 3⌉₊ + 1)
  have := h F hF
  omega

/-- The sum of a unit probe. -/
theorem probe_sum_le (hR : 1 ≤ R) {x : Space} {q : Field} (hq : IsUnitProbe ε R x q) (F : Finset Site) : ∑ z ∈ F, |q z| ≤ 27 * R ^ 3 * probeSize ε R := by
  classical
  have h1 : ∑ z ∈ F, |q z| = ∑ z ∈ F with ‖siteToSpace z - x‖ ≤ R, |q z| := by
    rw [sum_filter]
    refine sum_congr rfl fun z _ => ?_
    split_ifs with h
    · rfl
    · rw [hq.2 z (not_le.1 h), abs_zero]
  rw [h1]
  calc _ ≤ ∑ z ∈ F with ‖siteToSpace z - x‖ ≤ R, probeSize ε R := sum_le_sum fun z _ => hq.1 z
    _ = #({z ∈ F | ‖siteToSpace z - x‖ ≤ R}) * probeSize ε R := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_of_ball hR x _ fun z hz => (mem_filter.1 hz).2) (probeSize_pos (one_pos.trans_le hR)).le

namespace Decaying

theorem pos (H : Decaying c C ε g lam R) : 0 < R := one_pos.trans_le H.one_le

theorem eps5 (H : Decaying c C ε g lam R) : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨H.eps.1, H.eps.2.trans (by norm_num)⟩

theorem kernel_cut (H : Decaying c C ε g lam R) : IsInteractionKernel (interactionKernel ε lam (cutKernel ε R)) := by
  have h := Sources.isInteractionKernel_cut H.eps5 lam (ENNReal.ofReal_pos.2 H.pos)
  rwa [show cutKernelTop ε (ENNReal.ofReal R) = cutKernel ε R by simp [cutKernelTop, ENNReal.toReal_ofReal H.pos.le]] at h

theorem pairMoment_eq (H : Decaying c C ε g lam R) (x y : Site) : pairMoment (cutLaw ε g lam R 0) x y = twoPoint (cutLaw ε g lam R 0) (y - x) :=
  Sources.pairMoment_freeState_eq H.param H.kernel_cut x y

theorem pairMoment_nonneg (H : Decaying c C ε g lam R) (x y : Site) : 0 ≤ pairMoment (cutLaw ε g lam R 0) x y :=
  Sources.pairMoment_freeState_nonneg H.param H.kernel_cut x y

private theorem term_nonneg (H : Decaying c C ε g lam R) (x : Site) : 0 ≤ Real.exp (c * siteNorm x / R) * twoPoint (cutLaw ε g lam R 0) x := by
  have h := H.pairMoment_nonneg 0 x
  rw [H.pairMoment_eq, sub_zero] at h
  exact mul_nonneg (Real.exp_pos _).le h

theorem const_nonneg (H : Decaying c C ε g lam R) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left ((tsum_nonneg H.term_nonneg).trans H.tsum_le) (Real.rpow_pos_of_pos H.pos _)

theorem summable_shift (H : Decaying c C ε g lam R) (x : Site) : Summable fun y => Real.exp (c * siteNorm (y - x) / R) * pairMoment (cutLaw ε g lam R 0) x y := by
  simp only [H.pairMoment_eq]
  exact (Equiv.subRight x).summable_iff.2 H.summable

/-- The sum over one row, with the exponential weight. -/
theorem tsum_shift_le (H : Decaying c C ε g lam R) (x : Site) :
    ∑' y, Real.exp (c * siteNorm (y - x) / R) * pairMoment (cutLaw ε g lam R 0) x y ≤ C * R ^ alphaExp ε := by
  simp only [H.pairMoment_eq]
  exact ((Equiv.subRight x).tsum_eq fun y => Real.exp (c * siteNorm y / R) * twoPoint (cutLaw ε g lam R 0) y).trans_le H.tsum_le

theorem sum_shift_le (H : Decaying c C ε g lam R) (x : Site) (F : Finset Site) :
    ∑ y ∈ F, Real.exp (c * siteNorm (y - x) / R) * pairMoment (cutLaw ε g lam R 0) x y ≤ C * R ^ alphaExp ε :=
  ((H.summable_shift x).sum_le_tsum F fun y _ => mul_nonneg (Real.exp_pos _).le (H.pairMoment_nonneg x y)).trans (H.tsum_shift_le x)

/-- **(e.src.pair), first bound**, for unit probes. -/
theorem pair_le (H : Decaying c C ε g lam R) (hc : 0 ≤ c) {x₁ x₂ : Space} {q₁ q₂ : Field} (h₁ : IsUnitProbe ε R x₁ q₁) (h₂ : IsUnitProbe ε R x₂ q₂) (F F' : Finset Site) :
    ∑ x ∈ F, ∑ y ∈ F', |q₁ x| * pairMoment (cutLaw ε g lam R 0) x y * |q₂ y| ≤ 27 * C * Real.exp (2 * c) * Real.exp (-(c * ‖x₁ - x₂‖ / R)) := by
  have hR := H.pos
  have hν := probeSize_pos (ε := ε) hR
  set E := Real.exp (2 * c) * Real.exp (-(c * ‖x₁ - x₂‖ / R)) with hE
  have hE0 : 0 < E := by positivity
  have key (x y : Site) : |q₁ x| * pairMoment (cutLaw ε g lam R 0) x y * |q₂ y| ≤
      |q₁ x| * (probeSize ε R * E) * (Real.exp (c * siteNorm (y - x) / R) * pairMoment (cutLaw ε g lam R 0) x y) := by
    have hG := H.pairMoment_nonneg x y
    by_cases hx : R < ‖siteToSpace x - x₁‖
    · simp [h₁.2 x hx]
    by_cases hy : R < ‖siteToSpace y - x₂‖
    · simp only [h₂.2 y hy, abs_zero, mul_zero]
      positivity
    have h3 : 1 ≤ E * Real.exp (c * siteNorm (y - x) / R) := by
      rw [hE, ← Real.exp_add, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have h4 : ‖x₁ - x₂‖ ≤ siteNorm (y - x) + 2 * R := by
        rw [siteNorm_sub]
        have h5 : x₁ - x₂ = (siteToSpace y - x₂) - (siteToSpace x - x₁) - (siteToSpace y - siteToSpace x) := by abel
        rw [h5]
        have := norm_sub_le ((siteToSpace y - x₂) - (siteToSpace x - x₁)) (siteToSpace y - siteToSpace x)
        have := norm_sub_le (siteToSpace y - x₂) (siteToSpace x - x₁)
        linarith
      have h6 : 2 * c + -(c * ‖x₁ - x₂‖ / R) + c * siteNorm (y - x) / R = c * (siteNorm (y - x) + 2 * R - ‖x₁ - x₂‖) / R := by
        field_simp
        ring
      rw [h6]
      exact div_nonneg (mul_nonneg hc (by linarith)) hR.le
    calc _ ≤ |q₁ x| * pairMoment (cutLaw ε g lam R 0) x y * (probeSize ε R * (E * Real.exp (c * siteNorm (y - x) / R))) :=
          mul_le_mul_of_nonneg_left ((h₂.1 y).trans (le_mul_of_one_le_right hν.le h3)) (mul_nonneg (abs_nonneg _) hG)
      _ = _ := by ring
  have hC := H.const_nonneg
  calc _ ≤ ∑ x ∈ F, ∑ y ∈ F', |q₁ x| * (probeSize ε R * E) * (Real.exp (c * siteNorm (y - x) / R) * pairMoment (cutLaw ε g lam R 0) x y) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => key x y
    _ ≤ ∑ x ∈ F, |q₁ x| * (probeSize ε R * E) * (C * R ^ alphaExp ε) := sum_le_sum fun x _ => by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (H.sum_shift_le x F') (by positivity)
    _ = (∑ x ∈ F, |q₁ x|) * (probeSize ε R * E * (C * R ^ alphaExp ε)) := by rw [sum_mul]; exact sum_congr rfl fun x _ => by ring
    _ ≤ 27 * R ^ 3 * probeSize ε R * (probeSize ε R * E * (C * R ^ alphaExp ε)) :=
        mul_le_mul_of_nonneg_right (probe_sum_le H.one_le h₁ F) (by positivity)
    _ = 27 * C * E * (probeSize ε R ^ 2 * (R ^ 3 * R ^ alphaExp ε)) := by ring
    _ = _ := by rw [probeSize_sq hR, hE]; ring

/-- **(e.src.pair), second bound**, summed against a unit probe. -/
theorem mean_le (H : Decaying c C ε g lam R) (hc : 0 < c) {x₀ : Space} {q : Field} (hq : IsUnitProbe ε R x₀ q) {h : Field} (hh : IsSource h) (F : Finset Site) :
    ∑ x ∈ F, ∑' z : Site, ENNReal.ofReal |q x| * ENNReal.ofReal (pairMoment (cutLaw ε g lam R 0) x z) * ENNReal.ofReal |h z| ≤
      ENNReal.ofReal (27 * C * (2 + c⁻¹) * sourceAmplitude ε R x₀ h) := by
  have hR := H.pos
  have hν := probeSize_pos (ε := ε) hR
  have hC := H.const_nonneg
  set a := sourceAmplitude ε R x₀ h with ha
  have ha0 : 0 ≤ a := amplitudeFrom_nonneg hR fun _ => norm_nonneg _
  have hz (z : Site) : |h z| ≤ a * probeSize ε R * (1 + ‖siteToSpace z - x₀‖ / R) := abs_le_amplitudeFrom hR (fun _ => norm_nonneg _) (hh.bddAbove ε hR x₀) z
  have key (x z : Site) : |q x| * pairMoment (cutLaw ε g lam R 0) x z * |h z| ≤
      |q x| * (a * probeSize ε R * (2 + c⁻¹)) * (Real.exp (c * siteNorm (z - x) / R) * pairMoment (cutLaw ε g lam R 0) x z) := by
    have hG := H.pairMoment_nonneg x z
    by_cases hx : R < ‖siteToSpace x - x₀‖
    · simp [hq.2 x hx]
    have hn : 0 ≤ siteNorm (z - x) := norm_nonneg _
    have h1 : ‖siteToSpace z - x₀‖ ≤ siteNorm (z - x) + R := by
      rw [siteNorm_sub]
      linarith [norm_sub_le_norm_sub_add_norm_sub (siteToSpace z) (siteToSpace x) x₀]
    have h2 : ‖siteToSpace z - x₀‖ / R ≤ siteNorm (z - x) / R + 1 := by
      rw [div_add_one hR.ne']
      exact div_le_div_of_nonneg_right h1 hR.le
    have h3 := Real.add_one_le_exp (c * siteNorm (z - x) / R)
    have h4 : siteNorm (z - x) / R = c⁻¹ * (c * siteNorm (z - x) / R) := by field_simp
    have h5 : 0 ≤ c * siteNorm (z - x) / R := by positivity
    have h6 : 1 + ‖siteToSpace z - x₀‖ / R ≤ (2 + c⁻¹) * Real.exp (c * siteNorm (z - x) / R) := by
      have h7 : c⁻¹ * (c * siteNorm (z - x) / R) ≤ c⁻¹ * Real.exp (c * siteNorm (z - x) / R) := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hc.le)
      rw [add_mul]
      linarith
    calc _ ≤ |q x| * pairMoment (cutLaw ε g lam R 0) x z * (a * probeSize ε R * ((2 + c⁻¹) * Real.exp (c * siteNorm (z - x) / R))) :=
          mul_le_mul_of_nonneg_left ((hz z).trans (mul_le_mul_of_nonneg_left h6 (by positivity))) (mul_nonneg (abs_nonneg _) hG)
      _ = _ := by ring
  have hrow (x : Site) : ∑' z : Site, ENNReal.ofReal |q x| * ENNReal.ofReal (pairMoment (cutLaw ε g lam R 0) x z) * ENNReal.ofReal |h z| ≤
      ENNReal.ofReal (|q x| * (a * probeSize ε R * (2 + c⁻¹)) * (C * R ^ alphaExp ε)) := by
    have hk : 0 ≤ |q x| * (a * probeSize ε R * (2 + c⁻¹)) := by positivity
    calc _ ≤ ∑' z : Site, ENNReal.ofReal (|q x| * (a * probeSize ε R * (2 + c⁻¹)) * (Real.exp (c * siteNorm (z - x) / R) * pairMoment (cutLaw ε g lam R 0) x z)) :=
          ENNReal.tsum_le_tsum fun z => by
            rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (H.pairMoment_nonneg x z))]
            exact ENNReal.ofReal_le_ofReal (key x z)
      _ = ENNReal.ofReal (∑' z : Site, |q x| * (a * probeSize ε R * (2 + c⁻¹)) * (Real.exp (c * siteNorm (z - x) / R) * pairMoment (cutLaw ε g lam R 0) x z)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg hk (mul_nonneg (Real.exp_pos _).le (H.pairMoment_nonneg x z))) ((H.summable_shift x).mul_left _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (H.tsum_shift_le x) hk)
  refine (sum_le_sum fun x _ => hrow x).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ = (∑ x ∈ F, |q x|) * (a * probeSize ε R * (2 + c⁻¹) * (C * R ^ alphaExp ε)) := by rw [sum_mul]; exact sum_congr rfl fun x _ => by ring
    _ ≤ 27 * R ^ 3 * probeSize ε R * (a * probeSize ε R * (2 + c⁻¹) * (C * R ^ alphaExp ε)) :=
        mul_le_mul_of_nonneg_right (probe_sum_le H.one_le hq F) (by positivity)
    _ = 27 * C * (2 + c⁻¹) * a * (probeSize ε R ^ 2 * (R ^ 3 * R ^ alphaExp ε)) := by ring
    _ = _ := by rw [probeSize_sq hR, mul_one]

end Decaying

end Phi44Eps.Proofs.Derivatives
