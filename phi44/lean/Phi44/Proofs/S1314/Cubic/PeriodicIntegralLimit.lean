module

public import Phi44.Proofs.S1314.Cubic.PeriodicApproximation
public import Phi44.Proofs.S1314.Cubic.PeriodicMonotone
public import Phi44.Proofs.S1314.Cubic.GridWithMass
import Phi44.Proofs.S1314.Cubic.MonotoneIntegral

/-!
# Integrability of the massless angular expression

The lattice bounds control the regular angular integrals uniformly.
Monotone convergence then removes the cutoff at zero mass.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44.Proofs

@[expose] public noncomputable def cubicMasslessAngularIntegral (s : ℕ) [NeZero s]
    (τ u ν : ℝ) : ℝ :=
  ∫ x in cubicUnitCube, cubicAngularWeight s τ ν 0 u (cubicAngularChart x)

/-- At fixed parameters, the bounded regularized integrals converge
to the integrable full angular expression. -/
public theorem cubic_regular_integral_tendsto {s : ℕ} [NeZero s] (hs : Odd s) {τ umin u ν B : ℝ}
    (hτ : τ ∈ Icc 0 2) (hmin : 0 < umin) (hu : umin ≤ u) (hν : ν ∈ Icc (1 / 2) 2)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (hAnti : Antitone e) (hLim : Tendsto e atTop (𝓝 0))
    (hBnd : ∀ n, cubicRegularIntegral s τ umin (e n) u ν ≤ B) :
    IntegrableOn (fun x => cubicAngularWeight s τ ν 0 u (cubicAngularChart x)) cubicUnitCube volume ∧
    Tendsto (fun n => cubicRegularIntegral s τ umin (e n) u ν) atTop (𝓝 (cubicMasslessAngularIntegral s τ u ν)) := by
  let G (n : ℕ) := cubicPeriodicRegular s τ umin (e n) u ν 0 ∘ cubicAngularChart
  let W (x : Fin 8 → ℝ) := cubicAngularWeight s τ ν 0 u (cubicAngularChart x)
  let μ := volume.restrict cubicUnitCube
  have hzero : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  let A (z : CubicAngularPair) : (ℝ × ℝ × ℝ) × CubicAngularPair := ((u, ν, 0), z)
  have hA : Continuous A := continuous_const.prodMk continuous_id
  have hGcont (n : ℕ) : Continuous (cubicPeriodicRegular s τ umin (e n) u ν 0) := by
    let H (z : (ℝ × ℝ × ℝ) × CubicAngularPair) :=
      cubicPeriodicRegular s τ umin (e n) z.1.1 z.1.2.1 z.1.2.2 z.2
    have hc : Continuous H := cubic_periodic_regular_continuous hs hτ hmin (he n)
    change Continuous (H ∘ A)
    exact hc.comp hA
  have hGc (n : ℕ) : Continuous (G n) := by
    have hchart : Continuous cubicAngularChart := by unfold cubicAngularChart cubicMomentumPair; fun_prop
    change Continuous (cubicPeriodicRegular s τ umin (e n) u ν 0 ∘ cubicAngularChart)
    exact (hGcont n).comp hchart
  have hGint (n : ℕ) : Integrable (G n) μ := cubic_unitCube_integrable (hGcont n)
  have hG_eq (n : ℕ) (x : Fin 8 → ℝ) : G n x =
      cubicAngularWindow s τ ν 0 (e n) (cubicAngularChart x) * W x :=
    cubic_periodic_regular_eq (he n) hu hν hzero _
  have hW (x : Fin 8 → ℝ) : 0 ≤ W x := cubic_angular_weight_nonneg hs hτ hν hzero _
  have hG₀ (n : ℕ) (x : Fin 8 → ℝ) : 0 ≤ G n x := by
    rw [hG_eq]
    exact mul_nonneg (cubic_angular_window_range ..).1 (hW x)
  have hMono : Monotone G := by
    intro n k hnk x
    rw [hG_eq, hG_eq]
    exact mul_le_mul_of_nonneg_right
      (cubic_angular_window_antitone hs hτ hν hzero (he k) (hAnti hnk) _) (hW x)
  have hEq (x : Fin 8 → ℝ) : ∀ᶠ n in atTop, G n x = W x :=
    cubic_periodic_regular_eventually_eq hs hτ hu hν hzero e he hLim _
  exact cubic_integrable_of_monotone_regularization G W (fun n => (hGc n).measurable)
    hGint hMono hG₀ hEq hBnd

/-- The uniform lattice estimate bounds the regular angular
integrals for every sufficiently small cutoff. -/
public theorem cubic_periodic_integral_bounded (hG : GaussianReference.Stmt) (ha : GaussianReference.alias.Stmt)
    {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ) {umin : ℝ} (hmin : 0 < umin) :
    ∃ B > (0 : ℝ), ∃ e₀ > (0 : ℝ), ∀ e ∈ Ioc 0 e₀,
        ∀ ν ∈ Icc (1 / 2 : ℝ) 2, ∀ u ∈ Icc umin 1, cubicRegularIntegral (b ^ m) (tau b m) umin e u ν ≤ B := by
  obtain ⟨B, hB, hTail⟩ := cubic_reference_tail_bounds hG
  obtain ⟨e₀, he₀, hBase⟩ := cubic_periodic_approximation hG ha hb ho m hmin zero_lt_one
  refine ⟨B / umin + 1, by positivity, e₀, he₀, ?_⟩
  intro e he ν hν u hu
  obtain ⟨N₀, t₀, ht₀, hh⟩ := hBase e he
  obtain ⟨N, hN, _, hEven, t, ht, ht₁, hm⟩ := cubic_grid_with_small_mass N₀ ht₀
  have h := hh N hN hEven ν hν t ht ht₁ hm u hu
  have hu₀ := hmin.trans_le hu.1
  let V := (∑ p, ∑ q, cubicReferenceIntegrand b m N ν t u p q) / (N : ℝ) ^ 8
  have hTail' : u * V ≤ B := (hTail b hb ho N hEven m ν hν t ht hm u hu₀).2.1
  have hbnd := ((le_div_iff₀ hu₀).mpr (show V * u ≤ B by simpa only [mul_comm] using hTail')).trans
    (div_le_div_of_nonneg_left hB.le hmin hu.1)
  change |V - cubicRegularIntegral (b ^ m) (tau b m) umin e u ν| ≤ 1 at h
  linarith only [(abs_le.mp h).1, hbnd]

end Phi44.Proofs
