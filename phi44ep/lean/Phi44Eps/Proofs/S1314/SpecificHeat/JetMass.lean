module

public import Phi44Eps.Proofs.S9.LinearLoss.Represent
public import Phi44Eps.Proofs.S9.LinearLoss.Contract
public import Phi44Eps.Proofs.S9.LinearLoss.Amplitude
import Phi44Eps.Proofs.S9.Amplitude.Forms
import Phi44Eps.Proofs.S9.LinearLoss.Tail
import Phi44Eps.Proofs.S9.Transfer.LogZControl
import Phi44Eps.Proofs.S10.Calculus.Tests
import Phi44Eps.Proofs.S9.BackwardPath.Extension

/-!
# Values of a jet with one direction that decays

Paper `paper/phi44eps.tex`, Proposition 14.5, Step 4 (lines 5388–5398). A functional with the bound `[T]_{ℓ,R}` is evaluated at directions of which the first is a sum of unit tests with the coefficients `B e^{-|b|}`, and the others have
coefficients of linear growth `D(1+|b|)`. The value at a source with the amplitude `W-1` at the origin is at most `C B D^{ℓ-1} W^{40ℓ} [T]_{ℓ,R}` (`exists_value_le`).

`measurable_jetSup` repeats private lemmas of `S9/LinearEquation/Forms.lean`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SpecificHeat

open LinearLoss KernelNorm

variable {l : ℕ} {ε : ℝ}

private theorem continuous_translate {T : SourceJet} {h : Field} (hT : Transfer.IsLinearAt T l h) {M : ℝ} (hM : 0 < M) {q : Fin l → Space → ℝ} (hq : ∀ i, ContDiff ℝ 2 (q i) ∧ HasCompactSupport (q i)) :
    Continuous fun v : Fin l → Space => T l h fun i => unitSource ε M (fun z => q i (z - v i)) := by
  rw [continuous_iff_continuousAt]
  intro v₀
  have hb (i : Fin l) : ∃ B, ∀ z ∈ tsupport (q i), ‖z‖ ≤ B := (hq i).2.isCompact.isBounded.exists_norm_le
  choose B hB using hb
  have hfin := Transfer.finite_sites (M * ((∑ i, |B i|) + (‖v₀‖ + 1)))
  let S : Finset Site := hfin.toFinset
  have hS (v : Fin l → Space) (hv : ‖v‖ ≤ ‖v₀‖ + 1) (i : Fin l) (x : Site) (hx : x ∉ S) : unitSource ε M (fun z => q i (z - v i)) x = 0 := by
    by_contra h
    refine hx (hfin.mem_toFinset.2 ?_)
    have h1 := hB i _ (subset_tsupport _ (right_ne_zero_of_mul h))
    have h2 : B i ≤ ∑ i, |B i| := (le_abs_self _).trans (single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (mem_univ i))
    have h3 := (norm_le_pi_norm v i).trans hv
    have h4 : ‖scaledSite M x‖ ≤ ‖scaledSite M x - v i‖ + ‖v i‖ := by simpa using norm_add_le (scaledSite M x - v i) (v i)
    have h5 : ‖scaledSite M x‖ ≤ (∑ i, |B i|) + (‖v₀‖ + 1) := h4.trans (add_le_add (h1.trans h2) h3)
    rw [scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg hM.le, inv_mul_le_iff₀ hM] at h5
    exact h5
  let F : (Fin l → Space) → ℝ := fun v => ∑ x ∈ Fintype.piFinset fun _ => S, (∏ i, unitSource ε M (fun z => q i (z - v i)) (x i)) * T l h fun i => Pi.single (x i) 1
  have hF : Continuous F := by
    refine continuous_finsetSum _ fun x _ => (continuous_finsetProd _ fun i _ => ?_).mul continuous_const
    exact continuous_const.mul ((hq i).1.continuous.comp (continuous_const.sub (continuous_apply i)))
  refine hF.continuousAt.congr ?_
  filter_upwards [Metric.ball_mem_nhds v₀ one_pos] with v hv
  have h1 : ‖v - v₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hv
  have h2 : ‖v‖ ≤ ‖v - v₀‖ + ‖v₀‖ := by simpa using norm_add_le (v - v₀) v₀
  have h3 : ‖v‖ ≤ ‖v₀‖ + 1 := by linarith
  have hs (i : Fin l) : (unitSource ε M (fun z => q i (z - v i))).support.Finite := S.finite_toSet.subset fun x hx => by
    by_contra h
    exact hx (hS v h3 i x h)
  rw [← (Transfer.jetSeries_eq_of_linear hT hs).2, jetSeries, tsum_eq_sum (s := Fintype.piFinset fun _ => S)]
  · rfl
  · intro x hx
    simp only [Fintype.mem_piFinset, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    rw [jetTerm, prod_eq_zero (mem_univ i) (hS v h3 i _ hi), zero_mul]

/-- The integrand of the norm of a jet is measurable. -/
theorem measurable_jetSup {R : ℝ} (hR : 1 ≤ R) {T : SourceJet} (hT : ∀ h, IsSource h → Transfer.IsLinearAt T l h) : Measurable (formSup (jetForm ε R T l)) :=
  LowerSemicontinuous.measurable (formSupMeasurable l _ fun _ hh _ hq => continuous_translate (hT _ (Transfer.isSource_unitSource hR hh)) (one_pos.trans_le hR) hq)

/-- `∫ e^{-|b_0|} ((1+|b_0|)(1+diam b))^m G(b) db ≤ C ∫ (1+diam)^{400} G`. -/
theorem exists_weighted_le (n m : ℕ) (hm : m ≤ 400) : ∃ K : ℝ, 0 ≤ K ∧ ∀ G : (Fin (n + 1) → Space) → ℝ≥0∞, Measurable G → Invariant G →
    ∫⁻ b : Fin (n + 1) → Space, ENNReal.ofReal (Real.exp (-‖b 0‖) * ((1 + ‖b 0‖) * (1 + configDiam b)) ^ m) * G b ≤ ENNReal.ofReal K * mass G := by
  set P : ℝ := m.factorial * ((1 / 2 : ℝ)⁻¹) ^ m * Real.exp (1 / 2) with hP
  have hP0 : 0 ≤ P := by positivity
  have hpoly (t : ℝ) (ht : 0 ≤ t) : Real.exp (-t) * (1 + t) ^ m ≤ P * Real.exp (-(1 / 2 * t)) := by
    have h1 := Transfer.exp_le_pow (c := 1 / 2) (by norm_num) ht m
    have h2 : 0 < (1 + t) ^ m := by positivity
    have h3 : Real.exp (-t) = Real.exp (-(1 / 2 * t)) * Real.exp (-(1 / 2 * t)) := by rw [← Real.exp_add]; ring_nf
    calc _ = Real.exp (-(1 / 2 * t)) * (Real.exp (-(1 / 2 * t)) * (1 + t) ^ m) := by rw [h3]; ring
      _ ≤ Real.exp (-(1 / 2 * t)) * P := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          calc _ ≤ P * ((1 + t) ^ m)⁻¹ * (1 + t) ^ m := mul_le_mul_of_nonneg_right h1 h2.le
            _ = P := by rw [mul_assoc, inv_mul_cancel₀ h2.ne', mul_one]
      _ = _ := mul_comm _ _
  refine ⟨P * (((1 / 2 : ℝ) ^ 3)⁻¹ * tailInt), by have := tailInt_pos; positivity, fun G hG hi => ?_⟩
  have hd : Measurable fun b : Fin (n + 1) → Space => weight b := measurable_weight
  have hi' : Invariant fun b : Fin (n + 1) → Space => weight b * G b := fun b x => by simp only [weight_invariant b x, hi b x]
  have h1 := lintegral_pin (0 : Fin (n + 1)) ((measurable_tail (1 / 2)).const_mul (ENNReal.ofReal P)) (hd.mul hG) hi'
  rw [lintegral_const_mul _ (measurable_tail _), lintegral_tail (by norm_num), ← ENNReal.ofReal_mul hP0] at h1
  rw [mass]
  refine le_trans (lintegral_mono fun b => ?_) h1.le
  change _ ≤ ENNReal.ofReal P * tail (1 / 2) (b 0) * (weight b * G b)
  rw [← mul_assoc]
  refine mul_le_mul_left ?_ _
  rw [weight_eq, tail, ← ENNReal.ofReal_mul hP0, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hD : 0 ≤ configDiam b := Metric.diam_nonneg
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul (hpoly _ (norm_nonneg _)) (pow_le_pow_right₀ (by linarith) hm) (by positivity) (by positivity)

/-- The pointwise bound of the integrand. -/
private theorem integrand_le (n p : ℕ) {f : Space → ℝ} (hf : IsC2Source f) {a : Fin (n + 1) → Space → ℝ} {B D W : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (h0 : ∀ b, |a 0 b| ≤ B * Real.exp (-‖b‖))
    (h1 : ∀ i : Fin n, ∀ b, |a i.succ b| ≤ D * (1 + ‖b‖)) (hW : 1 + c2Amplitude f 0 ≤ W) (b : Fin (n + 1) → Space) :
    (∏ i, |a i (b i)|) * (1 + maxAmp f b) ^ p ≤ B * D ^ n * W ^ p * (Real.exp (-‖b 0‖) * ((1 + ‖b 0‖) * (1 + configDiam b)) ^ (n + p)) := by
  have hf0 := BackPath.c2Amplitude_nonneg f 0
  have hW0 : 0 ≤ W := by linarith
  have hd : 0 ≤ configDiam b := Metric.diam_nonneg
  set X := (1 + ‖b 0‖) * (1 + configDiam b) with hX
  have hX0 : 0 ≤ X := by positivity
  have hbi (i : Fin (n + 1)) : 1 + ‖b i‖ ≤ X := by
    have h2 := KernelNorm.dist_le_configDiam b i 0
    have h3 : ‖b i‖ ≤ ‖b i - b 0‖ + ‖b 0‖ := by simpa using norm_add_le (b i - b 0) (b 0)
    rw [hX]
    nlinarith only [mul_nonneg (norm_nonneg (b 0)) hd, h2, h3]
  have hX1 : 1 ≤ X := le_trans (by linarith only [norm_nonneg (b 0)]) (hbi 0)
  have hamp : 1 + maxAmp f b ≤ W * X := by
    have h2 : maxAmp f b ≤ W * X - 1 := maxAmp_le (by nlinarith only [hW, hf0, hX1]) fun i => by
      have h3 := one_add_amplitude_shift hf (b i) 0
      rw [sub_zero] at h3
      have h4 : (1 + ‖b i‖) * (1 + c2Amplitude f 0) ≤ X * W := mul_le_mul (hbi i) hW (by linarith only [hf0]) hX0
      linarith only [h3, h4]
    linarith only [h2]
  have hprod : ∏ i, |a i (b i)| ≤ B * Real.exp (-‖b 0‖) * (D * X) ^ n := by
    rw [Fin.prod_univ_succ]
    refine mul_le_mul (h0 _) ?_ (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
    calc _ ≤ ∏ _i : Fin n, D * X := prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => (h1 i _).trans (mul_le_mul_of_nonneg_left (hbi _) hD)
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]
  have hm := maxAmp_nonneg f b
  calc _ ≤ B * Real.exp (-‖b 0‖) * (D * X) ^ n * (W * X) ^ p := mul_le_mul hprod (pow_le_pow_left₀ (by linarith only [hm]) hamp p) (pow_nonneg (by linarith only [hm]) p) (by positivity)
    _ = _ := by rw [mul_pow D X n, mul_pow W X p, pow_add X n p]; ring

/-- **The value at directions of which the first decays.** -/
theorem exists_value_le (n p : ℕ) (hp : p = 40 * (n + 1)) (hn : n + p ≤ 400) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε R : ℝ} {Φ : (Space → ℝ) → (Fin (n + 1) → Space → ℝ) → ℝ} {G : (Fin (n + 1) → Space) → ℝ≥0∞},
    IsBoundedBy ε R Φ G → Measurable G → Invariant G → ∀ {f : Space → ℝ}, IsC2Source f → ∀ {a : Fin (n + 1) → Space → ℝ} {q : Fin (n + 1) → Space → Space → ℝ}, IsFamily a q →
    ∀ {B D W : ℝ}, 0 ≤ B → 0 ≤ D → (∀ b, |a 0 b| ≤ B * Real.exp (-‖b‖)) → (∀ i : Fin n, ∀ b, |a i.succ b| ≤ D * (1 + ‖b‖)) → 1 + c2Amplitude f 0 ≤ W →
      ENNReal.ofReal |Φ (scaled ε R f) (direction ε R a q)| ≤ ENNReal.ofReal (K * (B * D ^ n * W ^ p)) * mass G := by
  obtain ⟨K, hK, H⟩ := exists_weighted_le n (n + p) hn
  refine ⟨K, hK, ?_⟩
  intro ε R Φ G hΦ hG hi f hf a q haq B D W hB hD h0 h1 hW
  have hW0 : 0 ≤ W := by linarith only [hW, BackPath.c2Amplitude_nonneg f 0]
  have hC : 0 ≤ B * D ^ n * W ^ p := by positivity
  refine (hΦ f hf a q haq).trans ?_
  have key (b : Fin (n + 1) → Space) : (∏ i, ENNReal.ofReal |a i (b i)|) * (G b * amp f b) ≤
      ENNReal.ofReal (B * D ^ n * W ^ p) * (ENNReal.ofReal (Real.exp (-‖b 0‖) * ((1 + ‖b 0‖) * (1 + configDiam b)) ^ (n + p)) * G b) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => abs_nonneg _, amp, ← hp, mul_comm (G b), ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (prod_nonneg fun _ _ => abs_nonneg _), ← ENNReal.ofReal_mul hC]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (integrand_le n p hf hB hD h0 h1 hW b)) _
  refine (lintegral_mono key).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (H G hG hi) _).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hC, mul_comm K]

end Phi44Eps.Proofs.SpecificHeat
