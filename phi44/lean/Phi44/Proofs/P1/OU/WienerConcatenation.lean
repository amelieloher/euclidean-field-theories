module

public import Phi44.Proofs.P1.OU.ItoWiener
import Phi44.Proofs.P1.OU.WienerPartition

/-!
# Joining the stochastic sums between observation times

Each interval can use its own smooth test. Joining their dyadic grids
puts the sum of the Itô remainders under one Gaussian compensation
estimate, as required for the sum in paper line 4995.
-/

open Filter MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Phi44.Proofs

open TorusRev.Wiener

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]

/-- Grid points on interval `b`, between the two successive times. -/
@[expose] public noncomputable def ouWienerPieceTime (t : ℕ → ℝ≥0) (q b j : ℕ) : ℝ≥0 :=
  (ouItoTime (t b : ℝ) (t (b + 1)) (ouItoDyadic q) j).toNNReal

private theorem ou_piece_index_div (b m j : ℕ) (hj : j < m) :
    (b * m + j) / m = b := by
  apply Nat.div_eq_of_lt_le (Nat.le_add_right _ _)
  rw [Nat.succ_mul, Nat.add_lt_add_iff_left]
  exact hj

private theorem ou_piece_time_block (t : ℕ → ℝ≥0) (q b j : ℕ)
    (hj : j < ouItoDyadic q + 1) :
    ouWienerPieceTime t q ((b * (ouItoDyadic q + 1) + j) / (ouItoDyadic q + 1))
      ((b * (ouItoDyadic q + 1) + j) % (ouItoDyadic q + 1)) = ouWienerPieceTime t q b j := by
  rw [ou_piece_index_div b _ j hj, Nat.mul_add_mod_of_lt hj]

private theorem ou_piece_time_next (t : ℕ → ℝ≥0) (q b j : ℕ)
    (hj : j < ouItoDyadic q + 1) :
    ouWienerPieceTime t q ((b * (ouItoDyadic q + 1) + j + 1) / (ouItoDyadic q + 1))
      ((b * (ouItoDyadic q + 1) + j + 1) % (ouItoDyadic q + 1)) = ouWienerPieceTime t q b (j + 1) := by
  by_cases hh : j + 1 < ouItoDyadic q + 1
  · rw [Nat.add_assoc]
    exact ou_piece_time_block t q b (j + 1) hh
  · have hJ : j + 1 = ouItoDyadic q + 1 := by omega
    rw [Nat.add_assoc, hJ, ← Nat.succ_mul, Nat.mul_div_cancel _ (by omega), Nat.mul_mod_left]
    simp only [ouWienerPieceTime, ou_itoTime_zero, ou_itoTime_last, Real.toNNReal_coe]

private theorem ou_piece_time_monotone (t : ℕ → ℝ≥0) (ht : Monotone t) (q : ℕ) :
    Monotone (fun k => ouWienerPieceTime t q (k / (ouItoDyadic q + 1)) (k % (ouItoDyadic q + 1))) := by
  apply monotone_nat_of_le_succ
  intro k
  let m := ouItoDyadic q + 1
  let b := k / m
  let j := k % m
  have he : b * m + j = k := Nat.div_add_mod' k m
  have hj : j < m := Nat.mod_lt _ (by dsimp [m]; omega)
  change ouWienerPieceTime t q (k / m) (k % m) ≤ ouWienerPieceTime t q ((k + 1) / m) ((k + 1) % m)
  rw [← he, ou_piece_time_block t q b j hj, ou_piece_time_next t q b j hj]
  unfold ouWienerPieceTime
  apply Real.toNNReal_le_toNNReal
  rw [ou_itoTime_succ]
  exact le_add_of_nonneg_right (ou_itoMesh_nonneg (NNReal.coe_le_coe.mpr (ht (Nat.le_succ b))) _)

private theorem ou_sum_flat_grid {V : Type*} [AddCommMonoid V] (f : ℕ → V) (m K : ℕ) :
    (∑ j ∈ range (K * m), f j) = ∑ b ∈ range K, ∑ j ∈ range m, f (b * m + j) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]

/-- The characteristic-function estimate for a finite sum of stochastic
remainders on successive intervals. The separate interval sums use
their own integrands, so the estimate allows a jump in the integrand at
each observation time. -/
public theorem ou_wiener_concatenated_characteristic
    (μ : Measure E) [IsProbabilityMeasure μ] (t : ℕ → ℝ≥0) (ht : Monotone t) (K : ℕ)
    (a : ℕ → ℝ≥0 → E × WienerPath ι → EuclideanSpace ℝ ι)
    (ha : ∀ b u, Measurable[ouWienerFiltration (E := E) (ι := ι) u] (a b u))
    (X B : E × WienerPath ι → ℝ) {v : ℝ} (hv : 0 ≤ v) :
    let U := ouWienerPieceTime t
    let Δ := fun q b j => (U q b (j + 1) : ℝ) - U q b j
    let S := fun q (ω : E × WienerPath ι) => ∑ b ∈ range K, ∑ j ∈ range (ouItoDyadic q + 1),
      ⟪a b (U q b j) ω, ω.2 (U q b (j + 1)) - ω.2 (U q b j)⟫_ℝ
    let V := fun q ω => ∑ b ∈ range K, ∑ j ∈ range (ouItoDyadic q + 1),
      Δ q b j * ‖a b (U q b j) ω‖ ^ 2
    (∀ᵐ ω ∂(μ.prod (wienerMeasure ι)), Tendsto (fun q => S q ω) atTop (𝓝 (X ω))) →
    (∀ q, Integrable (fun ω => |V q ω - B ω|) (μ.prod (wienerMeasure ι))) →
    Integrable (fun ω => |B ω - v|) (μ.prod (wienerMeasure ι)) →
    Tendsto (fun q => ∫ ω, |V q ω - B ω| ∂(μ.prod (wienerMeasure ι))) atTop (𝓝 0) →
    ‖(∫ ω, Complex.exp ((X ω : ℂ) * Complex.I) ∂(μ.prod (wienerMeasure ι))) -
        (Real.exp (-v / 2) : ℂ)‖ ≤ (2 + Real.exp ((v + 1) / 2) / 2 * (2 * v + 1)) *
        ∫ ω, |B ω - v| ∂(μ.prod (wienerMeasure ι)) := by
  intro U Δ S V hS hVi hBi hV
  let m := fun q => ouItoDyadic q + 1
  let τ := fun q j => U q (j / m q) (j % m q)
  let A := fun q j => a (j / m q) (τ q j)
  have he (q b j : ℕ) (hj : j < m q) : (b * m q + j) / m q = b :=
    ou_piece_index_div b (m q) j hj
  have hτ (q b j : ℕ) (hj : j < m q) : τ q (b * m q + j) = U q b j :=
    ou_piece_time_block t q b j hj
  have hτ' (q b j : ℕ) (hj : j < m q) : τ q (b * m q + j + 1) = U q b (j + 1) :=
    ou_piece_time_next t q b j hj
  have heS (q : ℕ) (ω : E × WienerPath ι) :
      (∑ j ∈ range (K * m q), ⟪A q j ω, ω.2 (τ q (j + 1)) - ω.2 (τ q j)⟫_ℝ) = S q ω := by
    rw [ou_sum_flat_grid]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    simp only [A, he q b j hj', hτ q b j hj', hτ' q b j hj']
  have heV (q : ℕ) (ω : E × WienerPath ι) :
      (∑ j ∈ range (K * m q), ((τ q (j + 1) : ℝ) - τ q j) * ‖A q j ω‖ ^ 2) = V q ω := by
    rw [ou_sum_flat_grid]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    simp only [A, he q b j hj', hτ q b j hj', hτ' q b j hj', Δ]
  have h := ou_wiener_partition_limit_characteristic μ τ (ou_piece_time_monotone t ht)
    (fun q => K * m q) A (fun q j => ha _ _) X B hv
  dsimp only at h
  simp only [heS, heV] at h
  exact h hS hVi hBi hV

end Phi44.Proofs
