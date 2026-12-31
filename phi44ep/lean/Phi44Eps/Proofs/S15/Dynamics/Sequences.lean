module

public import Phi44Eps.Defs.Core.FreeState
import Phi44Eps.Defs.S5.Moments
import Phi44Eps.Proofs.Foundations.Convergence.Targets
import Phi44Eps.Proofs.S5.Sources.Local

/-!
# Local convergence along a filter that is not countably generated

The critical limit is an iterated limit, and its filter on the pairs `(λ, n)` has no countable basis. The paper passes to sequences: "If a convergence in the critical limit fails, then it
fails along a sequence … along which the moments of finitely many spins converge" (`paper/phi44eps.tex`, lines 5696–5697). Here this is `exists_countable_filter`: local convergence to a
law is implied by countably many conditions, the bounds of the exponential moments with integer exponents and the convergence of the moments. They define a filter with a countable basis which
is coarser than the given one, and local convergence holds along every sequence that tends to this filter.
-/

public section

open Finset MeasureTheory Filter
open scoped Topology

namespace Phi44Eps.Proofs.CriticalDynamics

/-- Exponential moments with integer exponents bound those with real exponents. -/
private theorem exp_moment_le {μ : Measure Field} [IsProbabilityMeasure μ] {s : Finset Site} {C K : ℝ} {k : ℕ} (hk : C ≤ k)
    (h : Integrable (fun φ : Field => Real.exp (k * ∑ x ∈ s, |φ x|)) μ ∧ ∫ φ, Real.exp (k * ∑ x ∈ s, |φ x|) ∂μ ≤ K) :
    Integrable (fun φ : Field => Real.exp (C * ∑ x ∈ s, |φ x|)) μ ∧ ∫ φ, Real.exp (C * ∑ x ∈ s, |φ x|) ∂μ ≤ K := by
  have hle : ∀ φ : Field, Real.exp (C * ∑ x ∈ s, |φ x|) ≤ Real.exp (k * ∑ x ∈ s, |φ x|) := fun φ =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hk (sum_nonneg fun _ _ => abs_nonneg _))
  have hm : Measurable fun φ : Field => Real.exp (C * ∑ x ∈ s, |φ x|) := by fun_prop
  have hi : Integrable (fun φ : Field => Real.exp (C * ∑ x ∈ s, |φ x|)) μ :=
    h.1.mono' hm.aestronglyMeasurable (ae_of_all _ fun φ => by rw [Real.norm_eq_abs, Real.abs_exp]; exact hle φ)
  exact ⟨hi, (integral_mono hi h.1 hle).trans h.2⟩

/-- Local convergence of probability measures along `l` holds along a coarser filter `l'` with a countable basis, in the sense that it holds along every sequence that tends to `l'`. -/
theorem exists_countable_filter {α : Type*} {l : Filter α} {μ : α → Measure Field} {ν : Measure Field} (hν : IsProbabilityMeasure ν) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (h : ConvergesLocally μ l ν) :
    ∃ l' : Filter α, l'.IsCountablyGenerated ∧ l ≤ l' ∧ ∀ q : ℕ → α, Tendsto q atTop l' → ConvergesLocally (fun j => μ (q j)) atTop ν := by
  classical
  have hE := Sources.hasExpMoments_of_convergesLocally hν h
  -- the two families of conditions
  let S : Finset Site × ℕ → Set α := fun p => {i | Integrable (fun φ : Field => Real.exp (p.2 * ∑ x ∈ p.1, |φ x|)) (μ i) ∧
    ∫ φ, Real.exp (p.2 * ∑ x ∈ p.1, |φ x|) ∂μ i ≤ ∫ φ, Real.exp (p.2 * ∑ x ∈ p.1, |φ x|) ∂ν + 1}
  let N : (Σ m : ℕ, Fin m → Site) → Filter α := fun p => comap (fun i => spinMoment (μ i) univ p.2) (𝓝 (spinMoment ν univ p.2))
  have hS : ∀ p, ∀ᶠ i in l, i ∈ S p := fun p => by
    obtain ⟨-, h2, h3⟩ := h p.1 _ (by fun_prop) (Sources.expBounded_exp_abs (p.2 : ℝ))
    have he : ∀ φ : Field, Real.exp (p.2 * ∑ i, |restrictTo p.1 φ i|) = Real.exp (p.2 * ∑ x ∈ p.1, |φ x|) := fun φ => by
      rw [← sum_coe_sort p.1 fun x => |φ x|]
      rfl
    simp only [he] at h2 h3
    filter_upwards [h2, h3.eventually_le_const (lt_add_one _)] with i h4 h5 using ⟨h4, h5⟩
  have hN : ∀ p, l ≤ N p := fun p => by
    have hx (i : Fin p.1) : p.2 i ∈ univ.image p.2 := mem_image_of_mem p.2 (mem_univ i)
    have hc : Continuous fun z : {y // y ∈ univ.image p.2} → ℝ => ∏ i, z ⟨p.2 i, hx i⟩ := by fun_prop
    exact tendsto_iff_comap.1 (h (univ.image p.2) _ hc (Sources.expBounded_monomial _)).2.2
  refine ⟨(⨅ p, 𝓟 (S p)) ⊓ ⨅ p, N p, inferInstance, le_inf (le_iInf fun p => le_principal_iff.2 (hS p)) (le_iInf hN), fun q hq => ?_⟩
  obtain ⟨h1, h2⟩ := tendsto_inf.1 hq
  have h1 := fun p => tendsto_principal.1 (tendsto_iInf.1 h1 p)
  have h2 : ∀ p : Σ m : ℕ, Fin m → Site, Tendsto (fun j => spinMoment (μ (q j)) univ p.2) atTop (𝓝 (spinMoment ν univ p.2)) := fun p =>
    tendsto_comap_iff.1 (tendsto_iInf.1 h2 p)
  have hu : HasUniformExpMoments (fun j => μ (q j)) atTop := by
    refine ⟨Eventually.of_forall fun j => hμ _, fun s C => ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_ge C
    exact ⟨_, (h1 (s, k)).mono fun j hj => have := hμ (q j); exp_moment_le hk hj⟩
  obtain ⟨ν', hν', hloc, -⟩ := localLimitExists ℕ atTop _ hu fun m x => ⟨_, h2 ⟨m, x⟩⟩
  have he : ν' = ν := by
    refine lawDeterminedByMoments Site ν' ν hν' hE fun m x => ?_
    have hx (i : Fin m) : x i ∈ univ.image x := mem_image_of_mem x (mem_univ i)
    have hc : Continuous fun z : {y // y ∈ univ.image x} → ℝ => ∏ i, z ⟨x i, hx i⟩ := by fun_prop
    exact tendsto_nhds_unique (hloc _ _ hc (Sources.expBounded_monomial _)).2.2 (h2 ⟨m, x⟩)
  exact he ▸ hloc

end Phi44Eps.Proofs.CriticalDynamics
