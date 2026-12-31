module

public import Phi44.Proofs.P1.OU.TorusHeatRemainder
public import Phi44.Proofs.P1.OU.TorusJoinedIto
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Joined Itô estimate for the backward heat observable

Apply the joined estimate to the smooth pieces. The remainders
telescope to the actual observations after the initial value and
the accumulated generator terms are subtracted.
-/

open Filter MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal ContDiff

namespace Phi44.Proofs

open TorusRev

variable {L : ℕ} [NeZero L]

/-- With the smooth heat observables, the Itô remainders on the
pieces join to the observation sum minus its two finite-variation
terms. -/
public theorem ou_torus_heat_ito_sum {Ω : Type*}
    (m g : ℝ) (z : ℝ → Ω → TorusField L) (w : Ω)
    (J : Finset (TorusSite L)) (K : ℕ) (t : ℕ → ℝ) (ht : Monotone t)
    (hz : ContinuousOn (fun u => z u w) (Icc (t 0) (t K)))
    (d : TorusSite L → ℝ) (c : ℕ → TorusSite L → ℂ) (F : TorusSite L → TorusField L → ℂ)
    (hF : ∀ j ∈ J, ContDiff ℝ ∞ (F j)) :
    let f := ouTorusHeatObservable J K t d c F
    let X := fun u w => (u, WithLp.toLp 2 (z u w))
    let b := fun u w => ouTorusItoDrift m g (X u w).2
    let drift := fun k u => (deriv (fun s => f k (s, z u w)) u +
      generator (gibbsEnergy L m g) (fun y => f k (u, y)) (z u w)).re
    (∑ k ∈ range K, ouItoRemainder ouTorusItoNoise X b (ouRealTorusObservable (f k)) (t k) (t (k + 1)) w) =
      (∑ k ∈ range K, ∑ j ∈ J, c k j * F j (z (t (k + 1)) w)).re -
        (f 0 (t 0, z (t 0) w)).re -
        ∑ k ∈ range K, ∫ u in t k..t (k + 1), drift k u := by
  intro f X b drift
  have hp (k : ℕ) (hk : k ∈ range K) :
      ouItoRemainder ouTorusItoNoise X b (ouRealTorusObservable (f k)) (t k) (t (k + 1)) w =
        (f k (t (k + 1), z (t (k + 1)) w)).re - (f k (t k, z (t k) w)).re -
        ∫ u in t k..t (k + 1), drift k u := by
    have hle := ht (Nat.le_succ k)
    have hC : ContinuousOn (fun u => z u w) (uIcc (t k) (t (k + 1))) := by
      rw [uIcc_of_le hle]
      exact hz.mono (Icc_subset_Icc (ht (Nat.zero_le k)) (ht (mem_range.mp hk)))
    exact ou_torus_ito_remainder_generator m g z w hC (f k)
      ((ou_torus_heat_observable_smooth J K t d c F hF k).of_le (by decide))
  rw [Finset.sum_congr rfl hp, Finset.sum_sub_distrib]
  congr 1
  have he := ou_heat_piece_endpoint_sum J K t d c (fun u => z u w) F
  have h := congrArg Complex.re he
  simpa only [Complex.re_sum, Complex.sub_re, ouTorusHeatObservable, f] using h

/-- The joined characteristic estimate applies directly to the
backward heat observation sum with the initial and drift terms removed. -/
public theorem ou_torus_heat_ito_characteristic
    (hRev : TorusLangevinStationaryReversible.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} (hg : 0 < g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    {φ : ℝ → Ω → TorusField L}
    (hφ : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    (J : Finset (TorusSite L)) (K : ℕ) (t : ℕ → ℝ≥0) (ht : Monotone t)
    (d : TorusSite L → ℝ) (c : ℕ → TorusSite L → ℂ) (F : TorusSite L → TorusField L → ℂ)
    (hF : ∀ j ∈ J, ContDiff ℝ ∞ (F j)) :
    let f := ouTorusHeatObservable J K (fun k => (t k : ℝ)) d c F
    let z := fun u : ℝ => φ u.toNNReal
    let ν := (torusGibbs L m g).map (WithLp.toLp 2)
    (∀ k ∈ range K, ∃ E : TorusE L → ℝ, Integrable E ν ∧
        ∀ u ∈ Icc (t k : ℝ) (t (k + 1)), ∀ᵐ x ∂ν,
          ‖ouItoNoiseVector ouTorusItoNoise (ouRealTorusObservable (f k)) (u, x)‖ ^ 2 ≤ E x) →
    ∀ v : ℝ, 0 ≤ v →
    let Obs := fun w => (∑ k ∈ range K, ∑ j ∈ J, c k j * F j (z (t (k + 1)) w)).re
    let Ini := fun w => (f 0 (t 0, z (t 0) w)).re
    let D := fun w => ∑ k ∈ range K, ∫ u in (t k : ℝ)..(t (k + 1)),
      (deriv (fun s => f k (s, z u w)) u +
        generator (gibbsEnergy L m g) (fun y => f k (u, y)) (z u w)).re
    let B := fun w => 2 * ∑ k ∈ range K, ∫ u in (t k : ℝ)..(t (k + 1)),
      ∑ i, (partialAt (fun y => f k (u, y)) i (z u w)).re ^ 2
    ‖(∫ w, Complex.exp (((Obs w - Ini w - D w : ℝ) : ℂ) * Complex.I) ∂P) -
      (Real.exp (-v / 2) : ℂ)‖ ≤
      (2 + Real.exp ((v + 1) / 2) / 2 * (2 * v + 1)) * ∫ w, |B w - v| ∂P := by
  intro f z ν hEnv v hv Obs Ini D B
  have hF' (k : ℕ) : ContDiff ℝ 2 (f k) :=
    (ou_torus_heat_observable_smooth J K _ d c F hF k).of_le (by decide)
  have hc : ∀ᵐ w ∂P, ContinuousOn (fun u => z u w) (Icc (t 0 : ℝ) (t K)) := by
    filter_upwards [hφ.continuous] with w hw
    have hπ : ContinuousOn (fun u : ℝ => φ u w) (Ici 0) := continuousOn_pi.mpr hw
    have hu : ContinuousOn (fun u : ℝ => φ u.toNNReal w) (Ici 0) :=
      hπ.comp (continuous_subtype_val.comp continuous_real_toNNReal).continuousOn (fun _ _ => NNReal.coe_nonneg _)
    exact hu.mono fun _ h => (t 0).coe_nonneg.trans h.1
  let X := fun u w => (u, WithLp.toLp 2 (z u w))
  let b := fun u w => ouTorusItoDrift m g (X u w).2
  have hM : (fun w => ∑ k ∈ range K,
      ouItoRemainder ouTorusItoNoise X b (ouRealTorusObservable (f k)) (t k) (t (k + 1)) w) =ᵐ[P]
      fun w => Obs w - Ini w - D w := by
    filter_upwards [hc] with w hw
    exact ou_torus_heat_ito_sum m g z w J K _ (fun _ _ h => NNReal.coe_le_coe.mpr (ht h)) hw d c F hF
  have hB (w : Ω) : (∑ k ∈ range K, ∫ u in (t k : ℝ)..(t (k + 1)),
      ‖ouItoNoiseVector ouTorusItoNoise (ouRealTorusObservable (f k)) (X u w)‖ ^ 2) = B w := by
    dsimp only [B]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    exact ou_torus_noise_vector_sq ((hF' k).differentiable (by decide)) u (WithLp.toLp 2 (z u w))
  have h := ou_torus_joined_ito_characteristic hRev hg hφ t ht K (fun k => ouRealTorusObservable (f k))
    (fun k => ou_real_torus_observable_contDiff (hF' k)) hEnv hv
  change ‖(∫ w, Complex.exp (((∑ k ∈ range K,
      ouItoRemainder ouTorusItoNoise X b (ouRealTorusObservable (f k)) (t k) (t (k + 1)) w : ℝ) : ℂ) *
      Complex.I) ∂P) - (Real.exp (-v / 2) : ℂ)‖ ≤
    _ * ∫ w, |(∑ k ∈ range K, ∫ u in (t k : ℝ)..(t (k + 1)),
      ‖ouItoNoiseVector ouTorusItoNoise (ouRealTorusObservable (f k)) (X u w)‖ ^ 2) - v| ∂P at h
  simp_rw [hB] at h
  rw [integral_congr_ae (hM.mono fun w hw => congrArg (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I)) hw)] at h
  exact h

end Phi44.Proofs
