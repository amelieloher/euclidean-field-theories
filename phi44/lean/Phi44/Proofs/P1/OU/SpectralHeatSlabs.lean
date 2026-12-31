module

public import Phi44.Proofs.P1.OU.SpectralHeatMildEnergy
public import Phi44.Proofs.P1.OU.BackwardHeatTestFamily
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# From finitely many heat pieces to the full backward heat integral

On each open observation slab the Fourier sum equals the active
terms of the whole-axis profile. Letting the left endpoint recede
recovers its full time integral.
-/

open Filter MeasureTheory Set Topology

namespace Phi44.Proofs

/-- On an open observation slab, the closed-slab heat formula and
the moving active-observation formula give the same Fourier sum. -/
public theorem ou_heat_test_spectral_on_slab
    (K : ℕ) (t : ℕ → ℝ) (ht : Monotone t) (κ : ℝ)
    (f : ℕ → SchwartzTestFn) (v : ℕ → ℝ → SchwartzTestFn)
    (hv : ∀ k s q, ouAngularFourier (v k s) q =
      ouHeatPiece t K (κ * euclidNorm q ^ 2) (fun j => ouAngularFourier (f j) q) k s)
    (k : ℕ) {s : ℝ} (hs : s ∈ Ioo (t k) (t (k + 1))) (p : Space) :
    ouRealSchwartzFourier (v k s) p =
      ouSpectralHeat (Finset.range K) κ (fun j => t (j + 1)) (fun j => ouRealSchwartzFourier (f j)) s p := by
  let q : Fin 4 → ℝ := (2 * Real.pi) • WithLp.ofLp p
  have he (h : SchwartzTestFn) : ouRealSchwartzFourier h p = ouAngularFourier h q :=
    (ou_real_fourier_frequency h p).1
  have hq : euclidNorm q ^ 2 = ouHeatSymbol4 p := (ou_real_fourier_frequency (v k s) p).2
  rw [he, hv, hq]
  simp only [ouHeatPiece, ouSpectralHeat, Finset.sum_filter, he, ouBackwardHeatCoeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : k ≤ j
  · have hsa := hs.2.trans_le (ht (Nat.succ_le_succ hj))
    rw [ite_eq_left hj, ite_eq_left hsa, Complex.real_smul]
  · have hsa : ¬s < t (j + 1) := not_lt_of_ge ((ht (by omega : j + 1 ≤ k)).trans hs.1.le)
    rw [ite_eq_right hj, ite_eq_right hsa, Complex.ofReal_zero, zero_mul]

/-- Summing the spatial heat energies over the slabs gives the
spectral time integral over their union. -/
public theorem ou_heat_slabs_energy
    (K : ℕ) (t : ℕ → ℝ) (ht : Monotone t) (κ : ℝ)
    (f : ℕ → SchwartzTestFn) (v : ℕ → ℝ → SchwartzTestFn)
    (hv : ∀ k s q, ouAngularFourier (v k s) q =
      ouHeatPiece t K (κ * euclidNorm q ^ 2) (fun j => ouAngularFourier (f j) q) k s)
    (hI : Integrable (fun s => ∫ p,
      ‖ouSpectralHeat (Finset.range K) κ (fun j => t (j + 1)) (fun j => ouRealSchwartzFourier (f j)) s p‖ ^ 2)) :
    (∑ k ∈ Finset.range K, ∫ s in t k..t (k + 1), ∫ z, v k s z ^ 2) =
      ∫ s in t 0..t K, ∫ p,
        ‖ouSpectralHeat (Finset.range K) κ (fun j => t (j + 1)) (fun j => ouRealSchwartzFourier (f j)) s p‖ ^ 2 := by
  let W := fun s => ∫ p,
    ‖ouSpectralHeat (Finset.range K) κ (fun j => t (j + 1)) (fun j => ouRealSchwartzFourier (f j)) s p‖ ^ 2
  change _ = ∫ s in t 0..t K, W s
  rw [← intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hI.intervalIntegrable)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_of_le (ht (Nat.le_succ k)), intervalIntegral.integral_of_le (ht (Nat.le_succ k))]
  rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  change (∫ z, v k s z ^ 2) = W s
  rw [ou_real_schwartz_plancherel]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => congrArg (fun z : ℂ => ‖z‖ ^ 2)
    (ou_heat_test_spectral_on_slab K t ht κ f v hv k hs p)

/-- The time integral ending at the last observation converges to
the whole-axis energy as its lower endpoint tends to minus infinity. -/
public theorem ou_spectral_heat_past_limit {ι : Type*} (J : Finset ι) (κ : ℝ)
    (t : ι → ℝ) (C : ι → SchwartzMap Space ℂ) (b : ℝ) (ht : ∀ j ∈ J, t j ≤ b)
    (hI : Integrable (fun s => ∫ p, ‖ouSpectralHeat J κ t C s p‖ ^ 2)) :
    Tendsto (fun n : ℕ => ∫ s in -(n : ℝ)..b, ∫ p, ‖ouSpectralHeat J κ t C s p‖ ^ 2) atTop
      (𝓝 (∫ s, ∫ p, ‖ouSpectralHeat J κ t C s p‖ ^ 2)) := by
  let W := fun s => ∫ p, ‖ouSpectralHeat J κ t C s p‖ ^ 2
  have hz (s : ℝ) (hs : b < s) : W s = 0 := by
    have he (p : Space) : ouSpectralHeat J κ t C s p = 0 := Finset.sum_eq_zero fun j hj => by
      rw [ouBackwardHeatCoeff, ite_eq_right (not_lt_of_ge ((ht j hj).trans hs.le)), Complex.ofReal_zero, zero_mul]
    simp only [W, he, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), integral_zero]
  let S := fun n : ℕ => Ioc (-(n : ℝ)) b
  have hS : Monotone S := fun n l h => Ioc_subset_Ioc_left (neg_le_neg (by exact_mod_cast h))
  have hUnion : (⋃ n, S n) = Iic b := by
    ext s
    simp only [mem_iUnion, S, mem_Ioc, mem_Iic]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => by
      obtain ⟨n, hn⟩ := exists_nat_gt (-s)
      exact ⟨n, neg_lt.mp hn, h⟩⟩
  have hL := tendsto_setIntegral_of_monotone (μ := volume) (f := W) (fun n => measurableSet_Ioc)
    hS hI.integrableOn
  rw [hUnion] at hL
  have hWhole : (∫ s in Iic b, W s) = ∫ s, W s := by
    rw [← integral_indicator measurableSet_Iic]
    apply integral_congr_ae
    refine Eventually.of_forall fun s => ?_
    by_cases h : s ∈ Iic b
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h, hz s (lt_of_not_ge h)]
  rw [hWhole] at hL
  refine hL.congr' ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (-b)
  filter_upwards [eventually_ge_atTop n] with l hl
  have h : -(l : ℝ) ≤ b := by
    have h' : (n : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  exact (intervalIntegral.integral_of_le h).symm

end Phi44.Proofs
