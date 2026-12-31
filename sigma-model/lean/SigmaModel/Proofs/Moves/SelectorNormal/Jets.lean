module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Jet bounds on an open set for CompactSelectorNormalization (P2:L1760)

General facts, used for the quotient by the smooth majorant: the Leibniz bound, the bound for
a composition with a smooth scalar function, the jets of `c - f`, and the continuity of the
jets of a product in a parameter which enters one factor only.
-/

public section

open Set Filter
open scoped Topology

namespace SigmaModel.CompactSelectorNormalization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Leibniz bound at a point of an open set. -/
theorem jet_mul_le_sum {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) {f g : E → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y => f y * g y) x‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (k - i) g x‖ := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg hU.uniqueDiffOn hx (n := k)
    (by exact_mod_cast le_top)
  simpa only [iteratedFDerivWithin_of_isOpen _ hU hx] using h

/-- Uniform bounds of the factors up to order `m` give the bound `2 ^ m * A * B`. -/
theorem jet_mul_le {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) {f g : E → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) {m : ℕ} {A B : ℝ}
    (hA : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ A)
    (hB : ∀ i ≤ m, ‖iteratedFDeriv ℝ i g x‖ ≤ B) :
    ∀ k ≤ m, ‖iteratedFDeriv ℝ k (fun y => f y * g y) x‖ ≤ 2 ^ m * A * B := by
  intro k hk
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le m))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le m))
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (k - i) g x‖ := jet_mul_le_sum hU hx hf hg k
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (A * B) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hA i (hik.trans hk))
        (hB (k - i) ((Nat.sub_le _ _).trans hk)) (norm_nonneg _) hA0) (Nat.cast_nonneg _)
    _ = 2 ^ k * (A * B) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      norm_num
    _ ≤ 2 ^ m * (A * B) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk) (mul_nonneg hA0 hB0)
    _ = _ := by ring

/-- A smooth scalar function after a function with jets bounded by `A ≥ 1`. -/
theorem jet_comp_le {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) {f : E → ℝ} {R : ℝ → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hR : ContDiff ℝ (⊤ : ℕ∞) R) {m : ℕ} {A K : ℝ}
    (hA1 : 1 ≤ A) (hA : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ A)
    (hK : ∀ i ≤ m, ‖iteratedFDeriv ℝ i R (f x)‖ ≤ K) :
    ∀ k ≤ m, ‖iteratedFDeriv ℝ k (fun y => R (f y)) x‖ ≤ m.factorial * K * A ^ m := by
  intro k hk
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (Nat.zero_le m))
  have h := norm_iteratedFDerivWithin_comp_le (g := R) (f := f) (n := k) (s := U) (t := univ)
    (N := ((⊤ : ℕ∞) : WithTop ℕ∞)) hR.contDiffOn hf (by exact_mod_cast le_top) uniqueDiffOn_univ
    hU.uniqueDiffOn (mapsTo_univ _ _) hx (C := K) (D := A)
    (fun i hi => by simpa only [iteratedFDerivWithin_univ] using hK i (hi.trans hk))
    (fun i hi1 hi => by
      rw [iteratedFDerivWithin_of_isOpen _ hU hx]
      exact (hA i (hi.trans hk)).trans (le_self_pow₀ hA1 (by omega)))
  rw [iteratedFDerivWithin_of_isOpen _ hU hx] at h
  refine h.trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.factorial_le hk) hK0) (pow_le_pow_right₀ hA1 hk)
    (pow_nonneg (zero_le_one.trans hA1) _) (mul_nonneg (Nat.cast_nonneg _) hK0)

/-- The jets of `c - f`. Only the value feels the constant. -/
theorem jet_const_sub_le {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) {f : E → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {c A : ℝ} {m : ℕ} (h0 : ‖c - f x‖ ≤ A)
    (h : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f x‖ ≤ A) :
    ∀ k ≤ m, ‖iteratedFDeriv ℝ k (fun y => c - f y) x‖ ≤ A := by
  intro k hk
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa only [norm_iteratedFDeriv_zero] using h0
  have hfa : ContDiffAt ℝ k f x :=
    (hf.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have he : iteratedFDeriv ℝ k (fun y => c - f y) x = -iteratedFDeriv ℝ k f x := by
    change iteratedFDeriv ℝ k ((fun _ : E => c) - f) x = _
    rw [iteratedFDeriv_sub_apply contDiffAt_const hfa, iteratedFDeriv_const_of_ne hk0,
      Pi.zero_apply, zero_sub]
  rw [he, norm_neg]
  exact h k hk

/-- Continuity of the jets of `p θ * g` in `θ`, from that of the jets of `p θ`. -/
theorem continuousOn_jet_mul {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    {p : ℝ → E → ℝ} {g : E → ℝ} {s : Set ℝ}
    (hp : ∀ θ ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (p θ) U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (hc : ∀ i : ℕ, ContinuousOn (fun θ => iteratedFDeriv ℝ i (p θ) x) s) (k : ℕ) :
    ContinuousOn (fun θ => iteratedFDeriv ℝ k (fun y => p θ y * g y) x) s := by
  intro θ₀ h₀
  have hat : ∀ θ ∈ s, ∀ i : ℕ, ContDiffAt ℝ i (p θ) x := fun θ hθ i =>
    ((hp θ hθ).contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have hmul : ∀ θ ∈ s, ContDiffAt ℝ k (fun y => p θ y * g y) x := fun θ hθ =>
    (((hp θ hθ).mul hg).contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hbound : Tendsto (fun θ => ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i (p θ) x - iteratedFDeriv ℝ i (p θ₀) x‖ *
        ‖iteratedFDeriv ℝ (k - i) g x‖) (𝓝[s] θ₀) (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * 0 *
      ‖iteratedFDeriv ℝ (k - i) g x‖ by simp]
    refine tendsto_finsetSum _ fun i _ => (Tendsto.const_mul _ ?_).mul_const _
    exact tendsto_iff_norm_sub_tendsto_zero.mp (hc i θ₀ h₀)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have he : iteratedFDeriv ℝ k (fun y => p θ y * g y) x -
      iteratedFDeriv ℝ k (fun y => p θ₀ y * g y) x =
      iteratedFDeriv ℝ k (fun y => (p θ - p θ₀) y * g y) x := by
    rw [← iteratedFDeriv_sub_apply (hmul θ hθ) (hmul θ₀ h₀)]
    congr 2
    funext y
    simp only [Pi.sub_apply, sub_mul]
  rw [he]
  refine (jet_mul_le_sum hU hx ((hp θ hθ).sub (hp θ₀ h₀)) hg k).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← iteratedFDeriv_sub_apply (hat θ hθ i) (hat θ₀ h₀ i)]
  rfl

end SigmaModel.CompactSelectorNormalization
