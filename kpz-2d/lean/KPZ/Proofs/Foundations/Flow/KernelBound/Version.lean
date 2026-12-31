module

public import KPZ.Statements.Foundations.NoiseCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Patching the finite-order smooth versions

Versions from different derivative orders and moment exponents agree
on one full sample event by continuity and a countable dense set.
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Interval

namespace KPZ.Foundations.KernelProof

variable {X Y Ω : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
variable [SeparableSpace X] [Nonempty X] [MeasurableSpace Ω] {P : Measure Ω}

/-- Continuous modifications that agree almost surely pointwise agree almost surely as functions. -/
theorem ae_continuous_eq {F G : Ω → X → Y}
    (hF : ∀ᵐ ω ∂P, Continuous (F ω)) (hG : ∀ᵐ ω ∂P, Continuous (G ω))
    (h : ∀ x, ∀ᵐ ω ∂P, F ω x = G ω x) : F =ᵐ[P] G := by
  filter_upwards [hF, hG, ae_all_iff.2 fun n : ℕ => h (denseSeq X n)] with ω hf hg he
  exact Continuous.ext_on (denseRange_denseSeq X) hf hg (fun _ ⟨n, hn⟩ => hn ▸ he n)

/-- Supremum of the first prescribed derivatives on the coordinate box. -/
@[expose] def boxDerivSup {N : ℕ} (j : ℕ) (L : ℝ) (f : (Fin N → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ z ∈ Icc (0 : Fin N → ℝ) (fun _ => L), ⨆ i ∈ Finset.range (j + 1),
    ‖iteratedFDeriv ℝ i f z‖ₑ

/-- SmoothVersion gives a single smooth modification with all the prescribed
integer moments on the box. -/
theorem exists_smoothVersion_moments (h2 : SmoothVersion.Stmt) (N j : ℕ)
    {L : ℝ} (hL : 0 < L) (C : ℕ → ℕ → ℝ) :
    ∃ D : ℕ → ℝ, (∀ p, 0 ≤ D p) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (J : List (Fin N) → (Fin N → ℝ) → Ω → ℝ),
      (∀ α, Measurable (Function.uncurry (J α))) →
      (∀ m (α : List (Fin N)), α.length ≤ m + N → ∀ z (p : ℕ), 1 ≤ p →
        ∫⁻ ω, ENNReal.ofReal (|J α z ω|) ^ p ∂P ≤ ENNReal.ofReal (C m p)) →
      (∀ (α : List (Fin N)) i z r, ∀ᵐ ω ∂P,
        J α (z + r • Pi.single i 1) ω - J α z ω =
          ∫ θ in 0..r, J (i :: α) (z + θ • Pi.single i 1) ω) →
      ∃ K : Ω → (Fin N → ℝ) → ℝ, Measurable (Function.uncurry K) ∧
        (∀ z, ∀ᵐ ω ∂P, K ω z = J [] z ω) ∧ (∀ᵐ ω ∂P, ContDiff ℝ (⊤ : ℕ∞) (K ω)) ∧
        ∀ p : ℕ, 1 ≤ p → ∫⁻ ω, boxDerivSup j L (K ω) ^ p ∂P ≤ ENNReal.ofReal (D p) := by
  classical
  let p' (p : ℕ) := max 1 p
  let A (m p : ℕ) := max 1 (C m (p' p))
  have hp' (p : ℕ) : 1 ≤ p' p := le_max_left _ _
  choose B hB using fun m p => h2 N m (p' p) L (by exact_mod_cast hp' p) hL
  let D (p : ℕ) := |B j p * A j p| ^ p
  refine ⟨D, fun _ => by dsimp only [D]; positivity, ?_⟩
  intro Ω _ P _ J hJ hM hi
  have hversions (m p : ℕ) := hB m p Ω P J (A m p)
    (zero_le_one.trans (le_max_left _ _)) hJ (fun α hα z => by
      simp_rw [Real.rpow_natCast, ENNReal.ofReal_pow (abs_nonneg _)]
      refine (hM m α hα z (p' p) (hp' p)).trans ?_
      apply ENNReal.ofReal_le_ofReal
      exact (le_max_right _ _).trans (by
        simpa only [pow_one] using pow_le_pow_right₀ (le_max_left _ _) (hp' p)))
    (fun α _ => hi α)
  obtain ⟨K, hK, heq, hc, _⟩ := hversions 0 1
  have hcont : ∀ᵐ ω ∂P, Continuous (K ω) := hc.mono fun _ h => h.continuous
  have hs (m : ℕ) : ∀ᵐ ω ∂P, ContDiff ℝ m (K ω) := by
    obtain ⟨F, _, hf, hfs, _⟩ := hversions m 1
    have he : K =ᵐ[P] F := ae_continuous_eq hcont (hfs.mono fun _ h => h.continuous)
      fun z => by
        filter_upwards [heq z, hf z] with ω hk hF
        exact hk.trans hF.symm
    filter_upwards [he, hfs] with ω hω h
    simpa only [hω] using h
  refine ⟨K, hK, heq, (ae_all_iff.2 hs).mono fun _ h => contDiff_infty.2 h, ?_⟩
  intro p hp
  obtain ⟨F, _, hf, hfs, hm⟩ := hversions j p
  have he : K =ᵐ[P] F := ae_continuous_eq hcont (hfs.mono fun _ h => h.continuous)
    fun z => by
        filter_upwards [heq z, hf z] with ω hk hF
        exact hk.trans hF.symm
  have hm' : (∫⁻ ω, boxDerivSup j L (F ω) ^ p ∂P) ≤
      ENNReal.ofReal ((B j p * A j p) ^ p) := by
    simpa only [boxDerivSup, p', max_eq_right hp, ENNReal.rpow_natCast, Real.rpow_natCast] using hm
  rw [lintegral_congr_ae (he.mono fun _ h => by rw [h])]
  apply hm'.trans
  apply ENNReal.ofReal_le_ofReal
  dsimp only [D]
  rw [← abs_pow]
  exact le_abs_self _

end KPZ.Foundations.KernelProof
