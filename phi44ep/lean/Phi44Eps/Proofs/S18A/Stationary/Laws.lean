module

public import Phi44Eps.Proofs.S18A.Stationary.Abstract
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The size of the recursion in `L²`

Paper `paper/phi44eps.tex`, lines 7795–7812. The field after `i` steps has at every site an `L²` norm at most `β (3+a)^i`, and its increments along the pairs in a relation `R` (the pairs of neighbours of a torus) have norms at most
`β κ (3+a)^i`, if this holds for the initial law and for the noise and if the drift is bounded by kernels with the row sums `a` and `κ`. This replaces the bound `𝔼[‖k_j‖⁸] ≤ C_{K,j}` of the paper.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.FrozenLimit

variable {X : Type} [Fintype X] [DecidableEq X] {M : (X → ℝ) → X → ℝ} {S : Matrix X X ℝ} {σ : ℝ} {ν : Measure (X → ℝ)}

theorem isProbabilityMeasure_iterate (hM : Continuous M) [hν : IsProbabilityMeasure ν] (i : ℕ) : IsProbabilityMeasure ((nextLaw M S σ)^[i] ν) := by
  induction i with
  | zero => exact hν
  | succ i ih => rw [Function.iterate_succ_apply']; exact isProbabilityMeasure_nextLaw hM

/-- A linear function of the field after one step. -/
theorem eLpNorm_next_le (hM : Continuous M) (hσ : 0 ≤ σ) [IsProbabilityMeasure ν] (L : (X → ℝ) →L[ℝ] ℝ) {f : (X → ℝ) → ℝ} (hf : ∀ h, f h = L h) {Γ : X → ℝ} (hΓ : ∀ y, 0 ≤ Γ y) (hL : ∀ h, |f (M h)| ≤ ∑ y, Γ y * |h y|) {κ b c β : ℝ}
    (hκ : ∑ y, Γ y ≤ κ) (hb0 : 0 ≤ b) (hκ0 : 0 ≤ κ) (hc0 : 0 ≤ c) (hβ0 : 0 ≤ β) (hb : ∀ y, eLpNorm (fun h : X → ℝ => h y) 2 ν ≤ .ofReal b) (hc : eLpNorm f 2 ν ≤ .ofReal c)
    (hβ : eLpNorm f 2 (centredGaussian S) ≤ .ofReal β) : eLpNorm f 2 (nextLaw M S σ ν) ≤ .ofReal (c + κ * b + β) := by
  obtain rfl : f = L := funext hf
  have hγ := (ObsEnergy.isGaussian_centredGaussian S).toIsProbabilityMeasure
  have hm := measurable_move (σ := σ) hM
  have hq0 : 0 ≤ Real.exp (-σ) := (Real.exp_pos _).le
  have hq1 : Real.exp (-σ) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hσ)
  have hs : √(1 - Real.exp (-2 * σ)) ≤ 1 := Real.sqrt_le_one.2 (sub_le_self _ (Real.exp_pos _).le)
  have hmem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ) : eLpNorm (fun p => t * f p) 2 P ≤ eLpNorm f 2 P := by
    have h2 := eLpNorm_const_smul t f 2 P
    rw [Real.enorm_eq_ofReal h0] at h2
    exact h2.trans_le (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 h1))
  have e : (L : (X → ℝ) → ℝ) ∘ (fun p : (X → ℝ) × (X → ℝ) => move M σ p.1 p.2) =
      ((fun p => Real.exp (-σ) * L p.1) + fun p => (1 - Real.exp (-σ)) * L (M p.1)) + fun p => √(1 - Real.exp (-2 * σ)) * L p.2 := by
    funext p
    simp only [Function.comp, move, map_add, map_smul, smul_eq_mul, Pi.add_apply]
  have hfst (f : (X → ℝ) → ℝ) (hf : Measurable f) : eLpNorm (fun p : (X → ℝ) × (X → ℝ) => f p.1) 2 (ν.prod (centredGaussian S)) = eLpNorm f 2 ν :=
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable measurePreserving_fst
  have hsnd : eLpNorm (fun p : (X → ℝ) × (X → ℝ) => L p.2) 2 (ν.prod (centredGaussian S)) = eLpNorm L 2 (centredGaussian S) :=
    eLpNorm_comp_measurePreserving L.continuous.aestronglyMeasurable measurePreserving_snd
  have hdrift : eLpNorm (fun h => L (M h)) 2 ν ≤ .ofReal (κ * b) := by
    have h0 : eLpNorm (fun h => L (M h)) 2 ν ≤ eLpNorm (∑ y, fun h : X → ℝ => Γ y * |h y|) 2 ν := by
      refine eLpNorm_mono_real (L.continuous.comp hM).aestronglyMeasurable fun h => ?_
      rw [Finset.sum_apply]
      exact hL h
    refine h0.trans ((eLpNorm_sum_le one_le_two).trans ?_)
    calc ∑ y, eLpNorm (fun h : X → ℝ => Γ y * |h y|) 2 ν ≤ ∑ y, .ofReal (Γ y * b) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have h2 := eLpNorm_const_smul (Γ y) (fun h : X → ℝ => |h y|) 2 ν
          have h3 : eLpNorm (fun h : X → ℝ => |h y|) 2 ν = eLpNorm (fun h : X → ℝ => h y) 2 ν := eLpNorm_norm _ (measurable_pi_apply y).aestronglyMeasurable
          rw [h3, Real.enorm_eq_ofReal (hΓ y)] at h2
          rw [ENNReal.ofReal_mul (hΓ y)]
          exact h2.trans_le (mul_le_mul_right (hb y) _)
      _ = .ofReal ((∑ y, Γ y) * b) := by rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (hΓ y) hb0, Finset.sum_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hκ hb0)
  rw [nextLaw, eLpNorm_map_measure L.continuous.aestronglyMeasurable hm.aemeasurable, e]
  refine (eLpNorm_add_le one_le_two).trans ?_
  rw [ENNReal.ofReal_add (by positivity) hβ0, ENNReal.ofReal_add hc0 (by positivity)]
  refine add_le_add ((eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)) ?_
  · exact (hmem hq0 hq1 _ _).trans ((hfst L L.continuous.measurable).trans_le hc)
  · exact (hmem (sub_nonneg.2 hq1) (sub_le_self _ hq0) _ _).trans ((hfst _ (L.continuous.comp hM).measurable).trans_le hdrift)
  · exact (hmem (Real.sqrt_nonneg _) hs _ _).trans (hsnd.trans_le hβ)

/-- **The size of the field after `i` steps.** -/
theorem sizes (hM : Continuous M) (hσ : 0 ≤ σ) [IsProbabilityMeasure ν] {R : X → X → Prop} {a κ β : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hβ : 0 ≤ β)
    (h1 : ∀ x, ∃ Γ : X → ℝ, (∀ y, 0 ≤ Γ y) ∧ (∀ h, |M h x| ≤ ∑ y, Γ y * |h y|) ∧ ∑ y, Γ y ≤ a)
    (h2 : ∀ x x', R x x' → ∃ Γ : X → ℝ, (∀ y, 0 ≤ Γ y) ∧ (∀ h, |M h x - M h x'| ≤ ∑ y, Γ y * |h y|) ∧ ∑ y, Γ y ≤ κ)
    (hν : ∀ x, eLpNorm (fun h : X → ℝ => h x) 2 ν ≤ .ofReal β) (hν' : ∀ x x', R x x' → eLpNorm (fun h : X → ℝ => h x - h x') 2 ν ≤ .ofReal (β * κ))
    (hS : ∀ x, eLpNorm (fun h : X → ℝ => h x) 2 (centredGaussian S) ≤ .ofReal β) (hS' : ∀ x x', R x x' → eLpNorm (fun h : X → ℝ => h x - h x') 2 (centredGaussian S) ≤ .ofReal (β * κ)) (i : ℕ) :
    (∀ x, eLpNorm (fun h : X → ℝ => h x) 2 ((nextLaw M S σ)^[i] ν) ≤ .ofReal (β * (3 + a) ^ i)) ∧
      ∀ x x', R x x' → eLpNorm (fun h : X → ℝ => h x - h x') 2 ((nextLaw M S σ)^[i] ν) ≤ .ofReal (β * κ * (3 + a) ^ i) := by
  induction i with
  | zero => simpa using ⟨hν, hν'⟩
  | succ i ih =>
    have hP := isProbabilityMeasure_iterate (S := S) (σ := σ) (ν := ν) hM i
    have hq : 1 ≤ (3 + a) ^ i := one_le_pow₀ (by linarith only [ha])
    have hq0 : 0 ≤ (3 + a) ^ i := by linarith only [hq]
    rw [Function.iterate_succ_apply']
    refine ⟨fun x => ?_, fun x x' hx => ?_⟩
    · obtain ⟨Γ, g1, g2, g3⟩ := h1 x
      refine (eLpNorm_next_le hM hσ (ContinuousLinearMap.proj x) (f := fun h => h x) (fun _ => rfl) g1 g2 g3 (mul_nonneg hβ hq0) ha (mul_nonneg hβ hq0) hβ ih.1 (ih.1 x) (hS x)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left hq hβ, mul_nonneg hβ hq0]
    · obtain ⟨Γ, g1, g2, g3⟩ := h2 x x' hx
      obtain ⟨L, hL⟩ : ∃ L : (X → ℝ) →L[ℝ] ℝ, ∀ h, h x - h x' = L h :=
        ⟨(ContinuousLinearMap.proj x : (X → ℝ) →L[ℝ] ℝ) - (ContinuousLinearMap.proj x' : (X → ℝ) →L[ℝ] ℝ), fun h => by simp⟩
      refine (eLpNorm_next_le hM hσ L (f := fun h => h x - h x') hL g1 g2 g3 (mul_nonneg hβ hq0) hκ (mul_nonneg (mul_nonneg hβ hκ) hq0) (mul_nonneg hβ hκ) ih.1
        (ih.2 x x' hx) (hS' x x' hx)).trans (ENNReal.ofReal_le_ofReal ?_)
      have h3 : 0 ≤ β * κ := mul_nonneg hβ hκ
      have h4 := mul_nonneg (mul_nonneg h3 hq0) ha
      rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left hq h3, h4]

end Phi44Eps.Proofs.FrozenLimit
