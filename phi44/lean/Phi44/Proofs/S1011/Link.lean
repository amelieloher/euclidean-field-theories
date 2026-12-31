module

public import Phi44.Statements.S1011.OneLink
import Phi44.Proofs.S1011.Link.Kernel
import Phi44.Proofs.S1011.Link.Coupling
import Phi44.Proofs.S1011.Link.Stationary
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# One link (Lemma 10.3, paper lines 3253–3276)

The positive-time construction uses preconditioned Hamiltonian dynamics with
initial velocity of covariance `S`. At a quarter period the initial position
drops out of the oscillator identity. The remaining force bound has coefficient
`Smax` and is independent of the requested time. At time zero the independent
initial law suffices directly.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44.Proofs.Link

private theorem independent_pair_sq_le {X : Type*} [Fintype X] (v a : X → ℝ)
    (μ ν : Measure (X → ℝ)) [SFinite ν] :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((v ⬝ᵥ (x - (a + y))) ^ 2) ∂ν ∂μ) ≤
      ENNReal.ofReal (∑ z, v z ^ 2) *
        (∫⁻ x, ∫⁻ y, ENNReal.ofReal (∑ z, (x z - (a z + y z)) ^ 2) ∂ν ∂μ) := by
  let c : ℝ := ∑ z, v z ^ 2
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpoint (a x y : X → ℝ) :
      ENNReal.ofReal ((v ⬝ᵥ (x - (a + y))) ^ 2) ≤
        ENNReal.ofReal c * ENNReal.ofReal (∑ z, (x z - (a z + y z)) ^ 2) := by
    rw [← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (x - (a + y)))
  let b : (X → ℝ) × (X → ℝ) → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (∑ z, (p.1 z - (a z + p.2 z)) ^ 2)
  have hb : Measurable b := by
    unfold b
    fun_prop
  change _ ≤ ENNReal.ofReal c * (∫⁻ x, ∫⁻ y, b (x, y) ∂ν ∂μ)
  refine LE.le.trans_eq ?_ (lintegral_const_mul (ENNReal.ofReal c) hb.lintegral_prod_right')
  refine lintegral_mono fun x => ?_
  have hy : Measurable (fun y => b (x, y)) := hb.comp measurable_prodMk_left
  exact (lintegral_mono (hpoint a x)).trans_eq (lintegral_const_mul (ENNReal.ofReal c) hy)

/-- At time zero the independent coupling has the prescribed two marginals and its
directional error is at most the initial Euclidean error times the test norm. -/
theorem oneLinkAtZero {X : Type*} [Fintype X] [DecidableEq X] (S : Matrix X X ℝ)
    {V : (X → ℝ) → ℝ} (hV : Measurable V) (ρ : Measure (X → ℝ))
    (hGibbs : ∀ᵐ a ∂ρ, HasGibbsDensity fun φ =>
      (1 / 2) * ((φ - a) ⬝ᵥ (S⁻¹ *ᵥ (φ - a))) + V φ) :
    ∃ κ : Kernel (X → ℝ) ((X → ℝ) × (X → ℝ)), IsMarkovKernel κ ∧
      (∀ᵐ a ∂ρ, (κ a).map Prod.fst = linkLaw S V a) ∧
      (∀ a, (κ a).map (fun p => p.2 - a) = centredGaussian S) ∧
      ∀ v : X → ℝ,
        let D := (∫⁻ a, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (∑ z, (x z - (a z + y z)) ^ 2)
          ∂centredGaussian S ∂linkLaw S V a ∂ρ) ^ (1 / 2 : ℝ)
        (∫⁻ a, ∫⁻ p, ENNReal.ofReal ((v ⬝ᵥ (p.1 - p.2)) ^ 2) ∂κ a ∂ρ) ^ (1 / 2 : ℝ) ≤
          D * ENNReal.ofReal (Real.sqrt (∑ z, v z ^ 2)) := by
  let κ := restoreMean (initialKernel S V hV)
  refine ⟨κ, inferInstance, hGibbs.mono (initial_fst S V hV), initial_snd_sub S V hV, ?_⟩
  intro v
  let c : ℝ := ∑ z, v z ^ 2
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsqrt : (ENNReal.ofReal c) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt c) := by
    rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hc (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hmeas : Measurable (fun (p : (X → ℝ) × (X → ℝ)) =>
      ENNReal.ofReal ((v ⬝ᵥ (p.1 - p.2)) ^ 2)) := by
    unfold dotProduct
    fun_prop
  have hb' : Measurable (fun a =>
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (∑ z, (x z - (a z + y z)) ^ 2)
        ∂centredGaussian S ∂positionKernel S V hV a) := by
    have hg : Measurable (fun (p : ((X → ℝ) × (X → ℝ)) × (X → ℝ)) =>
        ENNReal.ofReal (∑ z, (p.1.2 z - (p.1.1 z + p.2 z)) ^ 2)) := by fun_prop
    exact (hg.lintegral_prod_right' (ν := centredGaussian S)).lintegral_kernel_prod_right'
  have hbnd :
      (∫⁻ a, ∫⁻ p, ENNReal.ofReal ((v ⬝ᵥ (p.1 - p.2)) ^ 2) ∂κ a ∂ρ) ≤
        ENNReal.ofReal c * (∫⁻ a, ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal (∑ z, (x z - (a z + y z)) ^ 2) ∂centredGaussian S ∂linkLaw S V a ∂ρ) := by
    calc
      _ = ∫⁻ a, ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((v ⬝ᵥ (x - (a + y))) ^ 2)
          ∂centredGaussian S ∂linkLaw S V a ∂ρ := by
        apply lintegral_congr_ae
        exact hGibbs.mono fun a ha => lintegral_initial S V hV a ha hmeas
      _ ≤ ∫⁻ a, ENNReal.ofReal c * (∫⁻ x, ∫⁻ y, ENNReal.ofReal (∑ z, (x z - (a z + y z)) ^ 2)
          ∂centredGaussian S ∂positionKernel S V hV a) ∂ρ := by
        apply lintegral_mono_ae
        filter_upwards [hGibbs] with a ha
        rw [positionKernel_apply S V hV a ha]
        exact independent_pair_sq_le v a (linkLaw S V a) (centredGaussian S)
      _ = ENNReal.ofReal c * (∫⁻ a, ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal (∑ z, (x z - (a z + y z)) ^ 2) ∂centredGaussian S ∂linkLaw S V a ∂ρ) := by
        rw [lintegral_const_mul _ hb']
        congr 1
        exact lintegral_congr_ae (hGibbs.mono fun a ha => by
          dsimp only
          rw [positionKernel_apply S V hV a ha])
  dsimp only
  refine (ENNReal.rpow_le_rpow hbnd (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hsqrt, mul_comm]

end Phi44.Proofs.Link

namespace Phi44.Proofs

/-- Lemma 10.3, the one-link coupling and the bound in (e.link). -/
theorem oneLink : Phi44.OneLink.Stmt := by
  intro X _ _ S V k hS hV hfloor ρ _ hGibbs _hPosition _hForce τ _hτ
  by_cases ht : τ = 0
  · obtain ⟨κ, hκ, hfst, hsnd, hbound⟩ :=
      Link.oneLinkAtZero S hV.continuous.measurable ρ hGibbs
    refine ⟨κ, hκ, hfst, hsnd, fun c _ _ v => ?_⟩
    refine (hbound v).trans ?_
    rw [ht, neg_zero, zero_div, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    exact mul_le_mul_left (le_add_of_nonneg_right bot_le) _
  · have hGibbs' : ∀ᵐ a ∂ρ, HasGibbsDensity (Link.linkEnergy S V a) := hGibbs
    obtain ⟨κ, hκ, hfst, hsnd, hbound⟩ :=
      Link.exists_quarter_coupling S hS hV hfloor ρ hGibbs'
    refine ⟨κ, hκ, hfst, hsnd, fun c hc hform v => ?_⟩
    refine (hbound c hc.le hform v).trans ?_
    exact mul_le_mul_left (le_add_of_nonneg_left bot_le) _

end Phi44.Proofs
