module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Functions of finitely many variables with partial derivatives

A function on `X → ℝ`, `X` finite, with partial derivatives at every point is locally Lipschitz where they are bounded, and it has a derivative where they are continuous.
-/

public section

open Filter
open scoped Topology

namespace Phi44Eps.Proofs.Transfer

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `g_p` are the partial derivatives of `f`. -/
@[expose] def HasPartials (f : (X → ℝ) → ℝ) (g : X → (X → ℝ) → ℝ) : Prop := ∀ z p, HasDerivAt (fun s : ℝ => f (z + s • Pi.single p 1)) (g p z) 0

variable {f : (X → ℝ) → ℝ} {g : X → (X → ℝ) → ℝ} {z : X → ℝ}

omit [Fintype X] in
private theorem HasPartials.along (h : HasPartials f g) (y : X → ℝ) (p : X) (τ : ℝ) : HasDerivAt (fun s : ℝ => f (y + s • Pi.single p 1)) (g p (y + τ • Pi.single p 1)) τ := by
  have h1 := h (y + τ • Pi.single p 1) p
  have h2 : HasDerivAt (fun s : ℝ => f (y + τ • Pi.single p 1 + (s - τ) • Pi.single p 1)) (g p (y + τ • Pi.single p 1)) τ := HasDerivAt.comp_sub_const τ τ (by rwa [sub_self])
  refine h2.congr_of_eventuallyEq (.of_forall fun s => ?_)
  change f _ = f _
  rw [add_assoc, ← add_smul, add_sub_cancel]

/-- The increment, one coordinate after the other. -/
theorem HasPartials.increment (h : HasPartials f g) {ρ ε : ℝ} {c : X → ℝ} (hb : ∀ y, ‖y - z‖ ≤ ρ → ∀ p, |g p y - c p| ≤ ε) {u : X → ℝ} (hu : ‖u‖ ≤ ρ) :
    |f (z + u) - f z - ∑ p, c p * u p| ≤ ε * ∑ p, |u p| := by
  let cut : Finset X → X → ℝ := fun s p => if p ∈ s then u p else 0
  have key (s : Finset X) : |f (z + cut s) - f z - ∑ p ∈ s, c p * u p| ≤ ε * ∑ p ∈ s, |u p| := by
    induction s using Finset.induction_on with
    | empty =>
      have : cut ∅ = 0 := by funext p; simp [cut]
      simp [this]
    | insert p s hp ih =>
      have e : cut (insert p s) = cut s + u p • Pi.single p 1 := by
        funext y
        by_cases hy : y = p
        · subst hy; simp [cut, hp]
        · simp [cut, hy]
      have hball (τ : ℝ) (hτ : τ ∈ Metric.closedBall (0 : ℝ) |u p|) : ‖z + cut s + τ • Pi.single p 1 - z‖ ≤ ρ := by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hτ
        refine ((pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun y => ?_).trans hu
        by_cases hy : y = p
        · subst hy; simpa [cut, hp] using hτ.trans (norm_le_pi_norm u y)
        · by_cases hys : y ∈ s
          · simpa [cut, hy, hys] using norm_le_pi_norm u y
          · simp [cut, hy, hys]
      have h1 := (convex_closedBall (0 : ℝ) |u p|).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun τ : ℝ => f (z + cut s + τ • Pi.single p 1) - c p * τ) (C := ε)
        (fun τ _ => ((h.along (z + cut s) p τ).sub ((hasDerivAt_id τ).const_mul (c p))).hasDerivWithinAt) (fun τ hτ => by simpa using hb _ (hball τ hτ) p)
        (Metric.mem_closedBall_self (abs_nonneg _)) (by rw [mem_closedBall_zero_iff, Real.norm_eq_abs] : u p ∈ Metric.closedBall (0 : ℝ) |u p|)
      simp only [zero_smul, add_zero, mul_zero, sub_zero, Real.norm_eq_abs] at h1
      rw [Finset.sum_insert hp, Finset.sum_insert hp, e, ← add_assoc, mul_add]
      refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add h1 ih))
      congr 1
      ring
  have e : cut Finset.univ = u := by funext p; simp [cut]
  simpa [e] using key Finset.univ

omit [DecidableEq X] in
private theorem sum_abs_le (u : X → ℝ) : ∑ p, |u p| ≤ Fintype.card X * ‖u‖ := by
  refine (Finset.sum_le_sum fun p _ => norm_le_pi_norm u p).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem HasPartials.lipschitz (h : HasPartials f g) {ρ K : ℝ} (hb : ∀ y, ‖y - z‖ ≤ ρ → ∀ p, |g p y| ≤ K) (hK : 0 ≤ K) {y : X → ℝ} (hy : ‖y - z‖ ≤ ρ) : |f y - f z| ≤ K * Fintype.card X * ‖y - z‖ := by
  have h1 := h.increment (z := z) (c := 0) (ε := K) (fun y hy p => by simpa using hb y hy p) hy
  simp only [add_sub_cancel, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero] at h1
  rw [mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left (sum_abs_le _) hK)

/-- The derivative with the partial derivatives `c`. -/
@[expose] noncomputable def ofPartials {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : X → F) : (X → ℝ) →L[ℝ] F := ∑ p, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) p).smulRight (c p)

omit [DecidableEq X] in
theorem ofPartials_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : X → F) (u : X → ℝ) : ofPartials c u = ∑ p, u p • c p := by
  simp [ofPartials]

omit [DecidableEq X] in
theorem norm_ofPartials_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : X → F} {K : ℝ} (hK : 0 ≤ K) (h : ∀ p, ‖c p‖ ≤ K) : ‖ofPartials c‖ ≤ Fintype.card X * K := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [ofPartials_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ => ?_).trans_eq (b := ∑ _ : X, ‖u‖ * K) ?_)
  · rw [norm_smul]
    exact mul_le_mul (norm_le_pi_norm u p) (h p) (norm_nonneg _) (norm_nonneg _)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

omit [DecidableEq X] in
theorem continuous_ofPartials {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] : Continuous (ofPartials : (X → F) → (X → ℝ) →L[ℝ] F) := by
  unfold ofPartials
  refine continuous_finsetSum _ fun p _ => ?_
  exact ((ContinuousLinearMap.smulRightL ℝ (X → ℝ) F) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) p)).continuous.comp (continuous_apply p)

theorem HasPartials.hasFDerivAt (h : HasPartials f g) (hc : ∀ p, ContinuousAt (g p) z) : HasFDerivAt f (ofPartials fun p => g p z) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hε' : 0 < ε / (Fintype.card X + 1) := by positivity
  have h1 : ∀ᶠ y in 𝓝 z, ∀ p, |g p y - g p z| ≤ ε / (Fintype.card X + 1) := by
    refine eventually_all.2 fun p => ?_
    filter_upwards [Metric.tendsto_nhds.1 (hc p) _ hε'] with y hy using hy.le
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [Metric.closedBall_mem_nhds (0 : X → ℝ) (half_pos hρ)] with u hu
  rw [mem_closedBall_zero_iff] at hu
  have h2 := h.increment (z := z) (c := fun p => g p z) (fun y hy p => hball y (by rw [Metric.mem_ball, dist_eq_norm]; linarith) p) hu
  rw [ofPartials_apply, Real.norm_eq_abs]
  simp only [smul_eq_mul, mul_comm (u _)]
  refine h2.trans ((mul_le_mul_of_nonneg_left (sum_abs_le u) hε'.le).trans ?_)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- The derivative of a family `ofPartials (F · z)`. -/
theorem hasFDerivAt_ofPartials {F : X → (X → ℝ) → ℝ} {F' : X → (X → ℝ) → (X → ℝ) →L[ℝ] ℝ} (h : ∀ p, HasFDerivAt (F p) (F' p z) z) :
    ∃ D : (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] ℝ, D = ofPartials (fun q => ofPartials fun p => F' p z (Pi.single q 1)) ∧ HasFDerivAt (fun y => ofPartials fun p => F p y) D z := by
  let A : (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] ℝ := ∑ p, ((ContinuousLinearMap.smulRightL ℝ (X → ℝ) ℝ) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) p)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) p)
  have hA (c : X → ℝ) : A c = ofPartials c := by
    ext u
    simp [A, ofPartials_apply]
  have h1 : HasFDerivAt (fun y p => F p y) (ContinuousLinearMap.pi fun p => F' p z) z := hasFDerivAt_pi.2 h
  have h2 := A.hasFDerivAt.comp z h1
  refine ⟨_, ?_, h2.congr_of_eventuallyEq (.of_forall fun y => (hA _).symm)⟩
  ext u v
  rw [ofPartials_apply, ContinuousLinearMap.comp_apply, hA, ofPartials_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, ofPartials_apply, ContinuousLinearMap.pi_apply, smul_eq_mul]
  have e (p : X) : F' p z u = ∑ q, u q * F' p z (Pi.single q 1) := by
    conv_lhs => rw [show u = ∑ q, u q • (Pi.single q 1 : X → ℝ) by funext y; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  simp only [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring

end Phi44Eps.Proofs.Transfer
