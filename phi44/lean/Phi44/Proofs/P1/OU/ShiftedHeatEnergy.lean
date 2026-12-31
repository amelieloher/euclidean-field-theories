module

public import Phi44.Proofs.P1.OU.SpectralHeatSlabs
public import Phi44.Proofs.P1.OU.LinearSpectralLaw

/-!
# Shifted positive-time schedule for a backward heat integral

Starting the torus at time zero and delaying every observation by a
common amount represents a heat profile whose initial endpoint lies
that amount before time zero in observation time.
-/

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Phi44.Proofs

/-- Delay every observation, while keeping the initial endpoint at zero. -/
@[expose] public def ouDelayedSchedule (t : ℕ → ℝ≥0) (n : ℝ≥0) : ℕ → ℝ≥0
  | 0 => 0
  | k + 1 => t (k + 1) + n

/-- The delayed observation schedule is monotone. -/
public theorem ou_delayed_schedule_mono (t : ℕ → ℝ≥0) (ht : Monotone t) (n : ℝ≥0) :
    Monotone (ouDelayedSchedule t n) := by
  intro i j hij
  cases i with
  | zero => exact zero_le
  | succ i =>
    cases j with
    | zero => omega
    | succ j => exact add_le_add_left (ht hij) _

/-- The variance of the delayed finite heat pieces is the whole-axis
spectral variance truncated at the corresponding past endpoint. -/
public theorem ou_delayed_heat_slabs_energy
    {K : ℕ} (hK : 0 < K) (t : ℕ → ℝ≥0) (ht : Monotone t) (n : ℝ≥0)
    {η ν a B : ℝ} (hη : 0 < η) (hν : 0 < ν) (ha : 0 < a)
    (f : ℕ → SchwartzTestFn) (v : ℕ → ℝ → SchwartzTestFn)
    (hs : ∀ j ∈ Finset.range K, ∀ q, ouAngularFourier (f j) q ≠ 0 → euclidNorm q ∈ Icc a B)
    (hv : ∀ k s q, ouAngularFourier (v k s) q =
      ouHeatPiece (fun j => (ouDelayedSchedule t n j : ℝ)) K (η * ν * euclidNorm q ^ 2)
        (fun j => ouAngularFourier (f j) q) k s) :
    (2 * ∑ k ∈ Finset.range K, ∫ s in (ouDelayedSchedule t n k : ℝ)..(ouDelayedSchedule t n (k + 1) : ℝ),
      η * ∫ z, v k s z ^ 2) =
      2 * η * ∫ s in -(n : ℝ)..(t K : ℝ), ∫ p,
        ‖ouSpectralHeat (Finset.range K) (η * ν) (fun j => (t (j + 1) : ℝ))
          (fun j => ouRealSchwartzFourier (f j)) s p‖ ^ 2 := by
  let τ := fun j => (ouDelayedSchedule t n j : ℝ)
  let κ := η * ν
  let C := fun j => ouRealSchwartzFourier (f j)
  let U := ouSpectralHeat (Finset.range K) κ (fun j => (t (j + 1) : ℝ)) C
  let V := ouSpectralHeat (Finset.range K) κ (fun j => τ (j + 1)) C
  have ht' : Monotone τ := fun _ _ h => NNReal.coe_le_coe.mpr (ou_delayed_schedule_mono t ht n h)
  have hSup (j : ℕ) (hj : j ∈ Finset.range K) (p : Space) (hp : C j p ≠ 0) :
      a ^ 2 ≤ ouHeatSymbol4 p := ou_real_schwartz_symbol_lower (f j) ha (hs j hj) p hp
  have hVI : Integrable (fun r => ∫ p, ‖V r p‖ ^ 2) :=
    (ou_spectral_heat_energy_integrable (Finset.range K) (mul_pos hη hν) (sq_pos_of_pos ha)
      (fun j => τ (j + 1)) C hSup).integral_prod_left
  have hSlabs := ou_heat_slabs_energy K τ ht' κ f v hv hVI
  have hLast : τ K = (t K : ℝ) + n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
    rfl
  change (2 * ∑ k ∈ Finset.range K, ∫ s in τ k..τ (k + 1), η * ∫ z, v k s z ^ 2) =
    2 * η * ∫ s in -(n : ℝ)..(t K : ℝ), ∫ p, ‖U s p‖ ^ 2
  simp_rw [intervalIntegral.integral_const_mul]
  rw [← Finset.mul_sum, ← mul_assoc, hSlabs, hLast]
  change 2 * η * (∫ s in (0 : ℝ)..(t K : ℝ) + n, ∫ p, ‖V s p‖ ^ 2) = _
  congr 1
  have htranslate := intervalIntegral.integral_comp_add_right (fun s => ∫ p, ‖V s p‖ ^ 2)
    (a := -(n : ℝ)) (b := (t K : ℝ)) (n : ℝ)
  rw [neg_add_cancel] at htranslate
  rw [← htranslate]
  apply intervalIntegral.integral_congr
  intro s _
  apply integral_congr_ae
  exact Eventually.of_forall fun p => congrArg (fun z : ℂ => ‖z‖ ^ 2)
    (ou_spectral_heat_time_translate (Finset.range K) κ (fun j => (t (j + 1) : ℝ)) C s n p)

end Phi44.Proofs
