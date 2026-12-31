module

public import Phi44.Proofs.S1314.Cubic.PeriodicWindowTail
public import Phi44.Proofs.S1314.Cubic.PeriodicQuadrature

/-!
# Approximation by regular periodic integrals

The exact sampled symbol and the small-leg bound allow the total
lattice sum to be approximated uniformly by a regular massless
angular integral.
-/

open Filter MeasureTheory Finset
open scoped Matrix Topology

namespace Phi44.Proofs

/-- A sufficiently small fixed cutoff approximates the full
lattice sum as soon as the mass and mesh size are small. -/
public theorem cubic_periodic_approximation (hG : GaussianReference.Stmt) (ha : GaussianReference.alias.Stmt)
    {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ)
    {umin ε : ℝ} (hmin : 0 < umin) (hε : 0 < ε) :
    ∃ e₀ > (0 : ℝ), ∀ e ∈ Set.Ioc 0 e₀, ∃ N₀ : ℕ, ∃ t₀ > (0 : ℝ),
      ∀ N ≥ N₀, ∀ [NeZero N], Even N →
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) 1, t ≤ t₀ → 1 ≤ t * (N : ℝ) ^ 2 →
      ∀ u ∈ Set.Icc umin 1,
      |(∑ p, ∑ q, cubicReferenceIntegrand b m N ν t u p q) / (N : ℝ) ^ 8 -
        cubicRegularIntegral (b ^ m) (tau b m) umin e u ν| ≤ ε := by
  obtain ⟨e₀, he₀, ND, hD⟩ := cubic_periodic_window_error hG ha hmin (show 0 < ε / 2 by positivity)
  have : NeZero (b ^ m) := ⟨pow_ne_zero _ (NeZero.ne b)⟩
  let s := b ^ m
  let τ := tau b m
  refine ⟨e₀, he₀, ?_⟩
  intro e he
  obtain ⟨NQ, t₀, ht₀, hQ⟩ := cubic_periodic_regular_quadrature (s := b ^ m) ho.pow (tau_mem_Icc hb m) hmin he.1
    (show 0 < ε / 2 by positivity)
  refine ⟨max ND NQ, t₀, ht₀, ?_⟩
  intro N hN _ hEven ν hν t ht ht₁ hm u hu
  let D := cubicReferenceIntegrand b m N ν t u
  let χ (p q : TorusSite N) := cubicAngularWindow s τ ν t e (cubicCenteredMomentum p, cubicCenteredMomentum q)
  let V (H : TorusSite N → TorusSite N → ℝ) := (∑ p, ∑ q, H p q) / (N : ℝ) ^ 8
  let I := cubicRegularIntegral s τ umin e u ν
  obtain ⟨_, _, _, _, hRef⟩ := hG
  have hrow := ((hRef b hb ho).1 N hEven m ν hν t ht).2.2.2.2.2.2.2.2.1
  have hE (p q : TorusSite N) :
      cubicPeriodicRegular s τ umin e u ν t (cubicCenteredMomentum p, cubicCenteredMomentum q) =
      χ p q * D p q := by
    rw [cubic_periodic_regular_eq he.1 hu.1 hν ⟨ht.1.le, ht.2⟩,
      (cubic_angular_samples hb ho hEven m hν ht ha hrow u p q).2.2.2]
  have hgrid := hQ N ((le_max_right ..).trans hN) hEven ν hν t ⟨ht.1.le, ht.2⟩ ht₁ u hu
  change |V (fun p q => cubicPeriodicRegular s τ umin e u ν t
    (cubicCenteredMomentum p, cubicCenteredMomentum q)) - I| ≤ ε / 2 at hgrid
  have hgrid' : |V (fun p q => χ p q * D p q) - I| ≤ ε / 2 := by
    exact (show (fun p q => cubicPeriodicRegular s τ umin e u ν t
      (cubicCenteredMomentum p, cubicCenteredMomentum q)) = (fun p q => χ p q * D p q) from
      funext fun p => funext (hE p)) ▸ hgrid
  have hΔ : V D - V (fun p q => χ p q * D p q) = V (fun p q => (1 - χ p q) * D p q) := by
    unfold V
    rw [← sub_div, ← Finset.sum_sub_distrib]
    refine congrArg (fun z : ℝ => z / (N : ℝ) ^ 8) (sum_congr rfl fun p _ => ?_)
    rw [← Finset.sum_sub_distrib]
    exact sum_congr rfl fun q _ => by ring
  have hΔ₀ : 0 ≤ V (fun p q => (1 - χ p q) * D p q) := by
    have hD₀ (p q : TorusSite N) : 0 ≤ D p q := by
      change 0 ≤ cubicReferenceIntegrand b m N ν t u p q
      rw [← (cubic_angular_samples hb ho hEven m hν ht ha hrow u p q).2.2.2]
      exact cubic_angular_weight_nonneg ho.pow (tau_mem_Icc hb m) hν ⟨ht.1.le, ht.2⟩ _
    exact div_nonneg (sum_nonneg fun p _ => sum_nonneg fun q _ => mul_nonneg
      (sub_nonneg.mpr (cubic_angular_window_range ..).2) (hD₀ p q)) (by positivity)
  have htail : |V D - V (fun p q => χ p q * D p q)| ≤ ε / 2 := by
    rw [hΔ, abs_of_nonneg hΔ₀]
    exact hD e he b hb ho N ((le_max_left ..).trans hN) hEven m ν hν t ht hm u hu.1
  exact ((abs_sub_le (V D) (V (fun p q => χ p q * D p q)) I).trans
    (add_le_add htail hgrid')).trans_eq (add_halves ε)

end Phi44.Proofs
