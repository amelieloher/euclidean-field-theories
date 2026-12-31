module

public import Phi44.Defs.P1.GaussianCoupling
public import Phi44.Defs.S9.FiniteVolume
import Mathlib.MeasureTheory.Group.Measure

/-! Centering and covariance convergence for the periodic spin fields,
as used in paper lines 3281–3283 and 3354. -/

namespace Phi44.Proofs

open Filter MeasureTheory
open scoped Topology

private theorem gibbsEnergy_neg {N : ℕ} [NeZero N] (mass g : ℝ) (φ : TorusField N) :
    gibbsEnergy N mass g (-φ) = gibbsEnergy N mass g φ := by
  unfold gibbsEnergy
  refine Finset.sum_congr rfl fun x _ => ?_
  have hgrad (k : Fin 4) : torusGrad N (-φ) x k = -torusGrad N φ x k := by
    simp only [torusGrad, Pi.neg_apply]
    ring
  simp only [hgrad, Pi.neg_apply, neg_sq, Even.neg_pow (by decide : Even (4 : ℕ))]

/-- Every spin of the zero-field torus has zero first moment. -/
public theorem coupling_torus_spin_mean_zero {N : ℕ} [NeZero N]
    (mass g : ℝ) (x : TorusSite N) :
    (∫ φ, φ x ∂torusGibbs N mass g) = 0 := by
  let w : TorusField N → ℝ := fun φ =>
    Real.exp (-gibbsEnergy N mass g φ) / ∫ ψ, Real.exp (-gibbsEnergy N mass g ψ)
  have he := (Measure.measurePreserving_neg (volume : Measure (TorusField N))).integral_comp'
    (f := MeasurableEquiv.neg (TorusField N)) (fun φ => w φ • φ x)
  have hw (φ : TorusField N) : w (-φ) = w φ := by dsimp only [w]; rw [gibbsEnergy_neg]
  simp only [MeasurableEquiv.neg_apply, hw, Pi.neg_apply, smul_neg,
    integral_neg] at he
  rw [torusGibbs, integral_tilted]
  change (∫ φ, w φ • φ x) = 0
  linarith only [he]

private theorem coordinate_tendsto {μ : ℕ → Measure Field} {ν : Measure Field}
    (h : ConvergesLocallyWithMoments μ ν) (x : Site) :
    Tendsto (fun n => ∫ φ, φ x ∂μ n) atTop (𝓝 (∫ φ, φ x ∂ν)) := by
  let s : Finset Site := {x}
  let i : s := ⟨x, Finset.mem_singleton_self _⟩
  let F (φ : s → ℝ) := φ i
  have hp : PolyBounded F := by
    refine ⟨1, 1, fun φ => ?_⟩
    simp only [F, one_mul, pow_one]
    exact (Finset.single_le_sum (f := fun j => |φ j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  exact (h s F (continuous_apply i) hp).2.2

private theorem products_local {μ : ℕ → Measure Field} {ν : Measure Field}
    (h : ConvergesLocallyWithMoments μ ν) (x y : Site) :
    Integrable (fun φ => φ x * φ y) ν ∧
      Tendsto (fun n => ∫ φ, φ x * φ y ∂μ n) atTop (𝓝 (∫ φ, φ x * φ y ∂ν)) := by
  classical
  let s : Finset Site := {x, y}
  let i : s := ⟨x, by simp only [s, Finset.mem_insert, true_or]⟩
  let j : s := ⟨y, by simp only [s, Finset.mem_insert, Finset.mem_singleton, or_true]⟩
  let F (φ : s → ℝ) := φ i * φ j
  have hp : PolyBounded F := by
    refine ⟨1, 2, fun φ => ?_⟩
    change |φ i * φ j| ≤ _
    rw [abs_mul, one_mul, sq]
    have hl (a : s) : |φ a| ≤ 1 + ∑ k, |φ k| :=
      (Finset.single_le_sum (f := fun k => |φ k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans
        (le_add_of_nonneg_left zero_le_one)
    exact mul_le_mul (hl i) (hl j) (abs_nonneg _) ((abs_nonneg _).trans (hl i))
  have hh := h s F ((continuous_apply i).mul (continuous_apply j)) hp
  exact ⟨hh.1, hh.2.2⟩

/-- Under the tuned-torus convergence, the spin covariance matrices pulled
back to lattice sites converge to the critical two-point kernel. -/
public theorem coupling_tuned_covariance_limit {N : ℕ → ℕ} [∀ M, NeZero (N M)]
    {mass : ℕ → ℝ} {g : ℝ}
    (h : ConvergesLocallyWithMoments (fun M => torusLaw (N M) (torusGibbs (N M) (mass M) g))
      (criticalLaw g)) (hshift : IsTranslationInvariant (criticalLaw g)) :
    (∀ x y, criticalCovariance g x y = twoPoint g (x - y)) ∧
      ∀ x y, Tendsto (fun M => ∫ φ, periodize (N M) φ x * periodize (N M) φ y
        ∂torusGibbs (N M) (mass M) g) atTop (𝓝 (criticalCovariance g x y)) := by
  have hper (M : ℕ) : Measurable (periodize (N M)) :=
    Measurable.of_eval fun x => measurable_pi_apply (fun i => (x i : ZMod (N M)))
  have hz (x : Site) : (∫ φ, φ x ∂criticalLaw g) = 0 := by
    have hh := coordinate_tendsto h x
    have he (M : ℕ) : (∫ φ, φ x ∂torusLaw (N M) (torusGibbs (N M) (mass M) g)) = 0 := by
      rw [torusLaw, integral_map (hper M).aemeasurable (measurable_pi_apply x).aestronglyMeasurable]
      exact coupling_torus_spin_mean_zero (mass M) g (fun i => (x i : ZMod (N M)))
    simp only [he] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  have hcov (x y : Site) : criticalCovariance g x y = ∫ φ, φ x * φ y ∂criticalLaw g := by
    rw [criticalCovariance, hz, zero_mul, sub_zero]
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · rw [hcov, twoPoint]
    have hF : Measurable (fun φ : Field => φ 0 * φ (x - y)) :=
      (measurable_pi_apply _).mul (measurable_pi_apply _)
    have hshift' : Measurable (shiftField y) :=
      Measurable.of_eval fun z => measurable_pi_apply (z + y)
    conv_rhs => rw [← hshift y, integral_map hshift'.aemeasurable hF.aestronglyMeasurable]
    simp only [shiftField, zero_add, sub_add_cancel, mul_comm]
  · rw [hcov]
    have hp := (products_local h x y).2
    refine hp.congr fun M => ?_
    have hF : Measurable (fun φ : Field => φ x * φ y) := (measurable_pi_apply _).mul (measurable_pi_apply _)
    rw [torusLaw, integral_map (hper M).aemeasurable hF.aestronglyMeasurable]

end Phi44.Proofs
