module

public import SigmaModel.Proofs.Bg.Lp.Moments.DividedDifference
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith

/-! Pointwise time-cube interpolation for `LocDerivativeNear` (L3002–L3006). -/

public section

open Filter MeasureTheory
open scoped Topology

namespace SigmaModel.LocNear

private theorem smoothExtension (r : ℕ) {t : ℝ} (ht : 0 < t) (f : (Fin r → ℝ) → ℝ)
    (hf : ∀ a, ‖a‖ < 2 * t → ContDiffAt ℝ (r + 1 : ℕ) f a) :
    ∃ g : (Fin r → ℝ) → ℝ, ContDiff ℝ (r + 1 : ℕ) g ∧
      ∀ a, ‖a‖ ≤ t → g =ᶠ[𝓝 a] f := by
  let χ : ContDiffBump (0 : Fin r → ℝ) := ⟨3 * t / 2, 2 * t, by linarith, by linarith⟩
  let h : (Fin r → ℝ) → (Fin r → ℝ) := fun a => χ a • a
  have hdiff : ContDiff ℝ (r + 1 : ℕ) h := χ.contDiff.smul contDiff_id
  refine ⟨f ∘ h, contDiff_iff_contDiffAt.mpr fun a => ?_, ?_⟩
  · apply ContDiffAt.comp a (hf _ ?_) hdiff.contDiffAt
    by_cases ha : ‖a‖ < 2 * t
    · exact ((norm_smul_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (by
          rw [Real.norm_of_nonneg χ.nonneg]
          exact χ.le_one))).trans_lt ha
    · have hχ : χ a = 0 := by
        apply Function.notMem_support.mp
        rw [χ.support_eq, Metric.mem_ball, dist_zero_right]
        exact ha
      simp [h, hχ, ht]
  · intro a ha
    have hm : a ∈ Metric.ball (0 : Fin r → ℝ) χ.rIn := by
      rw [Metric.mem_ball, dist_zero_right]
      change ‖a‖ < 3 * t / 2
      linarith
    filter_upwards [Metric.isOpen_ball.mem_nhds hm] with z hz
    change f (χ z • z) = f z
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), one_smul]

theorem mixed_time_bound (r : ℕ) (t B ε : ℝ) (ht : 0 < t) (hB : 0 ≤ B)
    (f : (Fin r → ℝ) → ℝ)
    (hs : ∀ a, ‖a‖ < 2 * t → ContDiffAt ℝ (r + 1 : ℕ) f a)
    (hd : ∀ a, a ∈ Set.Icc (0 : Fin r → ℝ) (fun _ => t) → ∀ j,
      ‖iteratedFDeriv ℝ (r + 1) f a (Fin.cons (Pi.single j 1) (fun i => Pi.single i 1))‖ ≤ B)
    (hv : ∀ τ : Fin r → Bool, ‖f (fun i => if τ i then t else 0)‖ ≤ ε) :
    ‖iteratedFDeriv ℝ r f 0 (fun i => Pi.single i 1)‖ ≤
      r * B * t + 2 ^ r * ε / t ^ r := by
  let V := Fin r → ℝ
  let e : Fin r → V := fun i => Pi.single i 1
  let v : (Fin r → Bool) → V := fun τ i => if τ i then t else 0
  have hc (a : V) (ha : a ∈ Set.Icc (0 : V) (fun _ => t)) : ‖a‖ ≤ t :=
    (pi_norm_le_iff_of_nonneg ht.le).mpr fun j => by
      rw [Real.norm_of_nonneg (ha.1 j)]
      exact ha.2 j
  have hmem (τ : Fin r → Bool) : v τ ∈ Set.Icc (0 : V) (fun _ => t) := by
    refine ⟨fun j => ?_, fun j => ?_⟩
    · change 0 ≤ v τ j
      cases h : τ j <;> simp [v, h, ht.le]
    · change v τ j ≤ t
      cases h : τ j <;> simp [v, h, ht.le]
  obtain ⟨g, hg, heq⟩ := smoothExtension r ht f hs
  let eval := ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => V) ℝ e
  have hder (a : V) (ha : a ∈ Set.Icc (0 : V) (fun _ => t)) (j : Fin r) :
      ‖fderiv ℝ (fun y => iteratedFDeriv ℝ r g y e) a (e j)‖ ≤ B := by
    have hdg := (hg.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self r)) a
    have h := (eval.hasFDerivAt.comp a hdg.hasFDerivAt).fderiv
    change ‖fderiv ℝ (eval ∘ iteratedFDeriv ℝ r g) a (e j)‖ ≤ B
    rw [h, ContinuousLinearMap.comp_apply]
    change ‖(fderiv ℝ (iteratedFDeriv ℝ r g) a (e j)) e‖ ≤ B
    rw [← show iteratedFDeriv ℝ (r + 1) g a (Fin.cons (e j) e) =
      (fderiv ℝ (iteratedFDeriv ℝ r g) a (e j)) e by
        rw [iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]]
    rw [((heq a (hc a ha)).iteratedFDeriv ℝ (r + 1)).eq_of_nhds]
    exact hd a ha j
  let W := ∑ τ : Fin r → Bool, (∏ j, if τ j then (1 : ℝ) else -1) • g (v τ)
  have hW : ‖W‖ ≤ 2 ^ r * ε := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _τ : Fin r → Bool, ε := Finset.sum_le_sum fun τ _ => by
        simp only [norm_smul, norm_prod]
        have hsign (j : Fin r) : ‖if τ j then (1 : ℝ) else -1‖ = 1 := by
          cases τ j <;> simp
        simp only [hsign, Finset.prod_const_one, one_mul]
        rw [(heq (v τ) (hc _ (hmem τ))).eq_of_nhds]
        exact hv τ
      _ = _ := by simp
  have h0 := ((heq 0 (by simpa using ht.le)).iteratedFDeriv ℝ r).eq_of_nhds
  have hmain := Bg.DividedDifference.proof ℝ r t B g ht hB hg hder
  change ‖W - t ^ r • iteratedFDeriv ℝ r g 0 e‖ ≤ r * B * t * t ^ r at hmain
  rw [h0] at hmain
  have h := norm_sub_le W (W - t ^ r • iteratedFDeriv ℝ r f 0 e)
  rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg (by positivity)] at h
  have h' : ‖iteratedFDeriv ℝ r f 0 e‖ * t ^ r ≤ 2 ^ r * ε + r * B * t * t ^ r :=
    (by rwa [mul_comm] : ‖iteratedFDeriv ℝ r f 0 e‖ * t ^ r ≤ _).trans (add_le_add hW hmain)
  have he := (le_div_iff₀ (pow_pos ht r)).mpr h'
  rwa [add_div, mul_div_cancel_right₀ _ (pow_ne_zero _ ht.ne'), add_comm] at he

end SigmaModel.LocNear
