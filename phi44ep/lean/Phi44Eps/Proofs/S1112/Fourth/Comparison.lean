module

public import Phi44Eps.Proofs.S1112.Fourth.Averages
public import Phi44Eps.Proofs.S1112.Fourth.Potential
import Phi44Eps.Proofs.S1112.Covariance.Correlation
import Phi44Eps.Proofs.S1112.Fourth.Vertex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The averages against `𝒫_ℓ` and the potentials

Paper `paper/phi44eps.tex`, lines 4239–4250. The paper compares `𝒫_ℓ` with the free field with a cutoff (Proposition 8.4) and lets `ε ↓ 0` for a fixed `ℓ`. Here `𝒫_ℓ` is compared with `𝒜(ε) 𝒢`: the difference
`𝒜 𝒢 * q - 𝒫_ℓ * q` is a positive functional of `q` (`defect_nonneg`), and its integral against a function in `C_c` is small for large `ℓ`, uniformly in `ε`, by the removal of the cutoff in the second moments. So the integrals of the products of four
averages and of four potentials are close, uniformly in `ε` (`abs_prod_average_sub_le`).
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ScalingFour

variable {ε ℓ A K δ η : ℝ} {q p w : Space → ℝ} {Q : Fin 4 → Space → ℝ}

private theorem integrable_mul_continuous (hw : IsCc w) {F : Space → ℝ} (hF : Continuous F) : Integrable fun x => w x * F x :=
  (hw.1.mul hF).integrable_of_hasCompactSupport hw.2.mul_right

/-- A continuous function is nonnegative if its integrals against nonnegative functions in `C_c` are. -/
private theorem nonneg_of_integral {F : Space → ℝ} (hF : Continuous F) (h : ∀ w : Space → ℝ, IsCc w → (∀ x, 0 ≤ w x) → 0 ≤ ∫ x, w x * F x) (x₀ : Space) : 0 ≤ F x₀ := by
  by_contra h0
  rw [not_le] at h0
  set b : Space → ℝ := fun x => max 0 (1 - ‖x - x₀‖) with hb
  have hbc : Continuous b := by fun_prop
  have hb0 (x : Space) : 0 ≤ b x := le_max_left _ _
  have hbs (x : Space) (hx : ‖x₀‖ + 1 < ‖x‖) : b x = 0 := by
    have h1 : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (x - x₀) x₀
    exact max_eq_left (by linarith)
  set w : Space → ℝ := fun x => max 0 (-F x) * b x with hw
  have hwc : IsCc w := LimitCov.isCc_of_radius ((continuous_const.max hF.neg).mul hbc) fun x hx => by rw [hw]; dsimp only; rw [hbs x hx, mul_zero]
  have hw0 (x : Space) : 0 ≤ w x := mul_nonneg (le_max_left _ _) (hb0 x)
  have h1 := h w hwc hw0
  have h2 : 0 < ∫ x, -(w x * F x) := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x₀) (hwc.1.mul hF).neg hwc.2.mul_right.neg (fun x => ?_) ?_
    · change 0 ≤ -(max 0 (-F x) * b x * F x)
      rcases le_total 0 (F x) with h3 | h3
      · rw [max_eq_left (by linarith)]
        simp
      · rw [max_eq_right (by linarith)]
        have := mul_nonneg (mul_self_nonneg (F x)) (hb0 x)
        linarith
    · have h4 : b x₀ = 1 := by simp [hb]
      change -(max 0 (-F x₀) * b x₀ * F x₀) ≠ 0
      rw [max_eq_right (by linarith), h4, mul_one, neg_mul, neg_neg]
      exact mul_self_ne_zero.2 h0.ne
  rw [integral_neg] at h2
  linarith

/-- The difference `𝒜 𝒢 * q - 𝒫_ℓ * q`. -/
private noncomputable def defect (ε ℓ A : ℝ) (q : Space → ℝ) (x : Space) : ℝ := A * potential ε q x - average ε ℓ q x

private theorem continuous_defect [IsProbabilityMeasure (fixedProfile ε)] (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hq : IsCc q) : Continuous (defect ε ℓ A q) :=
  (continuous_const.mul (continuous_potential hε hq)).sub (continuous_average hq ℓ)

private theorem integral_defect [IsProbabilityMeasure (fixedProfile ε)] (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hw : IsCc w) (hq : IsCc q) :
    ∫ x, w x * defect ε ℓ A q x = A * (∫ x, w x * potential ε q x) - ∫ x, w x * average ε ℓ q x := by
  rw [← integral_const_mul, ← integral_sub ((integrable_mul_continuous hw (continuous_potential hε hq)).const_mul A) (integrable_mul_continuous hw (continuous_average hq ℓ))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [defect]
  ring

/-- `𝒜 𝒢 * q - 𝒫_ℓ * q ≥ 0` for `q ≥ 0`. -/
private theorem defect_nonneg [IsProbabilityMeasure (fixedProfile ε)] (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5))
    (H : ∀ w q : Space → ℝ, IsCc w → IsCc q → (∀ x, 0 ≤ w x) → (∀ x, 0 ≤ q x) → ∫ x, w x * average ε ℓ q x ≤ A * ∫ x, w x * potential ε q x)
    (hq : IsCc q) (hq0 : ∀ x, 0 ≤ q x) (x : Space) : 0 ≤ defect ε ℓ A q x := by
  refine nonneg_of_integral (continuous_defect hε hq) (fun w hw hw0 => ?_) x
  rw [integral_defect hε hw hq]
  exact sub_nonneg.2 (H w q hw hq hw0 hq0)

private theorem isCc_add (hp : IsCc p) (hq : IsCc q) : IsCc fun x => p x + q x := ⟨hp.1.add hq.1, hp.2.add hq.2⟩

private theorem isCc_sub (hp : IsCc p) (hq : IsCc q) : IsCc fun x => p x - q x := ⟨hp.1.sub hq.1, hp.2.sub hq.2⟩

/-- The integrals of four averages and of four potentials are close. The numbers `δ` and `η` bound the part near the origin and the part far away. -/
theorem abs_prod_average_sub_le (hP : IsProbabilityMeasure (fixedProfile ε)) (hχ : 0 < fixedScaledChi ε) (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hℓ : 0 < ℓ) (hA0 : 0 ≤ A) (hA1 : A ≤ 1)
    (H : ∀ w q : Space → ℝ, IsCc w → IsCc q → (∀ x, 0 ≤ w x) → (∀ x, 0 ≤ q x) → ∫ x, w x * average ε ℓ q x ≤ A * ∫ x, w x * potential ε q x)
    (hpi : ∀ q : Space → ℝ, IsCc q → ∀ x, Integrable fun y => rieszKernel ε (x - y) * q y)
    (hQ : ∀ i, IsCc (Q i)) (hp : IsCc p) (hQp : ∀ i x, |Q i x| ≤ p x) (hK : 0 ≤ K) (hpK : ∀ x, |potential ε p x| ≤ K * (1 + ‖x‖) ^ (-(7 / 5) : ℝ))
    (hw : IsCc w) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) (hδ : A * (∫ x, w x * potential ε p x) - ∫ x, w x * average ε ℓ p x ≤ δ)
    (hη : ∫ x, (K * (1 + ‖x‖) ^ (-(7 / 5) : ℝ)) ^ 4 * (1 - w x) ≤ η) :
    |(∫ x, ∏ i, average ε ℓ (Q i) x) - A ^ 4 * ∫ x, ∏ i, potential ε (Q i) x| ≤ 4 * K ^ 3 * δ + 4 * η := by
  set B : Space → ℝ := fun x => K * (1 + ‖x‖) ^ (-(7 / 5) : ℝ) with hB
  have hB0 (x : Space) : 0 ≤ B x := by positivity
  have hBK (x : Space) : B x ≤ K := mul_le_of_le_one_right hK (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num))
  have hp0 (x : Space) : 0 ≤ p x := (abs_nonneg _).trans (hQp 0 x)
  have hdadd {f g : Space → ℝ} (hf : IsCc f) (hg : IsCc g) (x : Space) : defect ε ℓ A (fun y => f y + g y) x = defect ε ℓ A f x + defect ε ℓ A g x := by
    have h1 : potential ε (fun y => f y + g y) x = potential ε f x + potential ε g x := by
      rw [potential, potential, potential, ← integral_add (hpi f hf x) (hpi g hg x)]
      simp only [mul_add]
    rw [defect, h1, average_add hf hg, defect, defect]
    ring
  have hdsub {f g : Space → ℝ} (hf : IsCc f) (hg : IsCc g) (x : Space) : defect ε ℓ A (fun y => f y - g y) x = defect ε ℓ A f x - defect ε ℓ A g x := by
    have h1 : potential ε (fun y => f y - g y) x = potential ε f x - potential ε g x := by
      rw [potential, potential, potential, ← integral_sub (hpi f hf x) (hpi g hg x)]
      simp only [mul_sub]
    rw [defect, h1, average_sub hf hg, defect, defect]
    ring
  -- the functional of `p` dominates those of the `Qᵢ`
  have h1 (i : Fin 4) (x : Space) : |defect ε ℓ A (Q i) x| ≤ defect ε ℓ A p x := by
    have a1 := defect_nonneg hε H (isCc_add hp (hQ i)) (fun y => by linarith [neg_abs_le (Q i y), hQp i y]) x
    have a2 := defect_nonneg hε H (isCc_sub hp (hQ i)) (fun y => by linarith [le_abs_self (Q i y), hQp i y]) x
    rw [hdadd hp (hQ i)] at a1
    rw [hdsub hp (hQ i)] at a2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hap (x : Space) : 0 ≤ average ε ℓ p x := average_nonneg hχ hℓ hp0 x
  have hD0 (x : Space) : 0 ≤ defect ε ℓ A p x := (abs_nonneg _).trans (h1 0 x)
  have hU (x : Space) : A * potential ε p x ≤ B x := by
    have h2 : A * potential ε p x ≤ A * |potential ε p x| := mul_le_mul_of_nonneg_left (le_abs_self _) hA0
    exact (h2.trans (mul_le_of_le_one_left (abs_nonneg _) hA1)).trans (hpK x)
  have hap' (x : Space) : average ε ℓ p x + defect ε ℓ A p x ≤ B x := by
    have h2 := hU x
    rw [defect]
    linarith
  have h2 (i : Fin 4) (x : Space) : |average ε ℓ (Q i) x| ≤ average ε ℓ p x := by
    have a1 := average_nonneg (q := fun y => p y + Q i y) hχ hℓ (fun y => by linarith [neg_abs_le (Q i y), hQp i y]) x
    have a2 := average_nonneg (q := fun y => p y - Q i y) hχ hℓ (fun y => by linarith [le_abs_self (Q i y), hQp i y]) x
    rw [average_add hp (hQ i)] at a1
    rw [average_sub hp (hQ i)] at a2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h3 (i : Fin 4) (x : Space) : |average ε ℓ (Q i) x| ≤ B x := by linarith [h2 i x, hap' x, hD0 x]
  have h4 (i : Fin 4) (x : Space) : |A * potential ε (Q i) x| ≤ B x := by
    have e : A * potential ε (Q i) x = average ε ℓ (Q i) x + defect ε ℓ A (Q i) x := by rw [defect]; ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith [h2 i x, h1 i x, hap' x])
  -- the pointwise bound
  have h5 (x : Space) : |∏ i, average ε ℓ (Q i) x - ∏ i, (A * potential ε (Q i) x)| ≤ 4 * K ^ 3 * (w x * defect ε ℓ A p x) + 4 * (B x ^ 4 * (1 - w x)) := by
    refine (abs_prod_sub_prod_le (fun i => h3 i x) fun i => h4 i x).trans ?_
    have a1 : ∑ i, |average ε ℓ (Q i) x - A * potential ε (Q i) x| ≤ 4 * defect ε ℓ A p x := by
      refine (sum_le_sum fun i _ => ?_).trans (le_of_eq (by simp : ∑ _i : Fin 4, defect ε ℓ A p x = 4 * defect ε ℓ A p x))
      rw [abs_sub_comm]
      exact h1 i x
    have a2 : B x ^ 3 ≤ K ^ 3 := pow_le_pow_left₀ (hB0 x) (hBK x) 3
    have a3 : defect ε ℓ A p x ≤ B x := by linarith [hap x, hap' x]
    have a4 : B x ^ 3 * (w x * defect ε ℓ A p x) ≤ K ^ 3 * (w x * defect ε ℓ A p x) := mul_le_mul_of_nonneg_right a2 (mul_nonneg (hw0 x) (hD0 x))
    have a5 : B x ^ 3 * ((1 - w x) * defect ε ℓ A p x) ≤ B x ^ 3 * ((1 - w x) * B x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a3 (by linarith [hw1 x])) (pow_nonneg (hB0 x) 3)
    calc _ ≤ B x ^ 3 * (4 * defect ε ℓ A p x) := mul_le_mul_of_nonneg_left a1 (pow_nonneg (hB0 x) 3)
      _ = 4 * (B x ^ 3 * (w x * defect ε ℓ A p x)) + 4 * (B x ^ 3 * ((1 - w x) * defect ε ℓ A p x)) := by ring
      _ ≤ 4 * (K ^ 3 * (w x * defect ε ℓ A p x)) + 4 * (B x ^ 3 * ((1 - w x) * B x)) := by linarith
      _ = _ := by ring
  -- integration
  have hBi : Integrable fun x => B x ^ 4 := integrable_weight K
  have hprod {F : Fin 4 → Space → ℝ} (hF : ∀ i, Continuous (F i)) (hFB : ∀ i x, |F i x| ≤ B x) : Integrable fun x => ∏ i, F i x := by
    refine hBi.mono' (continuous_finsetProd _ fun i _ => hF i).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_prod]
    refine (prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => hFB i x).trans (le_of_eq ?_)
    rw [prod_const, card_univ, Fintype.card_fin]
  have hi1 := hprod (fun i => continuous_average (hQ i) ℓ) h3
  have hi2 := hprod (F := fun i x => A * potential ε (Q i) x) (fun i => continuous_const.mul (continuous_potential hε (hQ i))) h4
  have hi3 : Integrable fun x => w x * defect ε ℓ A p x := integrable_mul_continuous hw (continuous_defect hε hp)
  have hi4 : Integrable fun x => B x ^ 4 * (1 - w x) := by
    refine hBi.mono' (hBi.1.mul (continuous_const.sub hw.1).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hB0 x) 4) (by linarith [hw1 x]))]
    exact mul_le_of_le_one_right (pow_nonneg (hB0 x) 4) (by linarith [hw0 x])
  have e1 : A ^ 4 * ∫ x, ∏ i, potential ε (Q i) x = ∫ x, ∏ i, (A * potential ε (Q i) x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [e1, ← integral_sub hi1 hi2]
  refine (norm_integral_le_of_norm_le ((hi3.const_mul (4 * K ^ 3)).add (hi4.const_mul 4)) (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (h5 x))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hi3.const_mul _) (hi4.const_mul _), integral_const_mul, integral_const_mul, integral_defect hε hw hp]
  have hK3 : 0 ≤ 4 * K ^ 3 := by positivity
  have := mul_le_mul_of_nonneg_left hδ hK3
  linarith

/-- Functions in `C_c` with values in `[0,1]` that leave a small part of the integral of `(1+|x|)^{-28/5}`. -/
theorem exists_cutoff (K : ℝ) (hη : 0 < η) : ∃ w : Space → ℝ, IsCc w ∧ (∀ x, 0 ≤ w x) ∧ (∀ x, w x ≤ 1) ∧ ∫ x, (K * (1 + ‖x‖) ^ (-(7 / 5) : ℝ)) ^ 4 * (1 - w x) ≤ η := by
  set w : ℕ → Space → ℝ := fun n x => max 0 (min 1 (n - ‖x‖)) with hw
  have hc (n : ℕ) : Continuous (w n) := by fun_prop
  have h0 (n : ℕ) (x : Space) : 0 ≤ w n x := le_max_left _ _
  have h1 (n : ℕ) (x : Space) : w n x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hi := integrable_weight K
  have ht : Tendsto (fun n => ∫ x, (K * (1 + ‖x‖) ^ (-(7 / 5) : ℝ)) ^ 4 * (1 - w n x)) atTop (𝓝 (∫ _x : Space, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => hi.1.mul (continuous_const.sub (hc n)).aestronglyMeasurable) hi (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · have h2 : 0 ≤ (K * (1 + ‖x‖) ^ (-(7 / 5) : ℝ)) ^ 4 := by positivity
      rw [Real.norm_of_nonneg (mul_nonneg h2 (by linarith [h1 n x]))]
      exact mul_le_of_le_one_right h2 (by linarith [h0 n x])
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 + ‖x‖)] with n hn
      have h3 : w n x = 1 := by
        change max 0 (min 1 ((n : ℝ) - ‖x‖)) = 1
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      rw [h3, sub_self, mul_zero]
  rw [integral_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (eventually_le_nhds hη)).exists
  refine ⟨w n, LimitCov.isCc_of_radius (A := n) (hc n) fun x hx => max_eq_left ((min_le_right _ _).trans (by linarith)), h0 n, h1 n, hn⟩

end Phi44Eps.Proofs.ScalingFour
