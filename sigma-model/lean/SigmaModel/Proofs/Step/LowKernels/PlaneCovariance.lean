module

public import SigmaModel.Proofs.Step.LowKernels.WindowComparison
public import SigmaModel.Proofs.Step.LowKernels.KernelEstimates
public import SigmaModel.Proofs.Exp.IntegralBase.Wide
public import SigmaModel.Proofs.Obs.TorusStep.SiteDist

/-! Full-window covariance comparison on the plane for LowKernelRows (L2040–L2048). -/

public section

namespace SigmaModel.LowKernelEstimates

open Classical ObsWindow ObsEnergy FormalContraction

private theorem windowInv_error {A D C : Lattice → Lattice → ℝ}
    {cs Cs a r N B U t α : ℝ} (hr : 0 ≤ r) (hcs : 0 < cs) (hα : 0 < α)
    (hB : 0 ≤ B) (hU : 0 ≤ U) (ht : 0 ≤ t)
    (hD : IsWindowPrecision D Periods.plane.dist cs Cs a r)
    (hA : ∀ i, Summable (fun j => |A i j|) ∧ ∑' j, |A i j| ≤ B)
    (hC : ∀ j, Summable (fun i => |C i j|) ∧ ∑' i, |C i j| ≤ U)
    (hAC : kerMul A C = kerOne)
    (hAD : ∀ i j, |D i j - A i j| ≤ t)
    (hCe : ∀ i j, |C i j| ≤ U * Real.exp (-α * Periods.plane.dist i j))
    (hInv : ∀ (S : Finset Lattice) (y : S),
      ∑ j : S, |(precision D S 0)⁻¹ y j| ≤ N)
    (E : Finset Lattice) (x y : Lattice)
    (hE : ∀ z, Periods.plane.dist z x ≤ r → z ∈ E)
    (hy : Periods.plane.dist y x ≤ r) :
    |windowInv D Periods.plane.dist E r 0 y x - C y x| ≤
      N * (t * U + B * (U * Real.exp (-α * r))) := by
  let S := window Periods.plane.dist E r x
  have hx : Periods.plane.dist x x ≤ r := by
    rw [plane_dist_eq, sub_self]
    simpa [euclNorm] using hr
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hE x hx, hx⟩
  have hyS : y ∈ S := Finset.mem_filter.mpr ⟨hE y hy, hy⟩
  have htail (j : Lattice) (hj : j ∉ S) : |C j x| ≤ U * Real.exp (-α * r) := by
    apply (hCe j x).trans
    apply mul_le_mul_of_nonneg_left _ hU
    apply Real.exp_le_exp.mpr
    have hfar : r < Periods.plane.dist j x := lt_of_not_ge fun h =>
      hj (Finset.mem_filter.mpr ⟨hE j h, h⟩)
    nlinarith only [mul_le_mul_of_nonneg_left hfar.le hα.le]
  rw [windowInv_apply hyS hxS]
  exact principal_inverse_error hD hcs S ⟨x, hxS⟩ (by positivity) (hInv S)
    (fun z => restricted_residual ht (by positivity) hA hC hAC hAD S
      ⟨x, hxS⟩ z htail) ⟨y, hyS⟩

/-- The symmetrised covariance in a ball of radius (3r+3) is close to the global inverse.
The bound is uniform in the centre and gains exponential decay in the distance of the entries. -/
theorem plane_window_error {A D C : Lattice → Lattice → ℝ}
    {cs Cs a r N B U t α : ℝ} (hr : 0 ≤ r) (hcs : 0 < cs) (hα : 0 < α)
    (hB : 0 ≤ B) (hU : 0 ≤ U) (ht : 0 ≤ t)
    (hD : IsWindowPrecision D Periods.plane.dist cs Cs a r)
    (hA : ∀ i, Summable (fun j => |A i j|) ∧ ∑' j, |A i j| ≤ B)
    (hC : ∀ j, Summable (fun i => |C i j|) ∧ ∑' i, |C i j| ≤ U)
    (hAC : kerMul A C = kerOne) (hCs : ∀ i j, C i j = C j i)
    (hAD : ∀ i j, |D i j - A i j| ≤ t)
    (hCe : ∀ i j, |C i j| ≤ U * Real.exp (-α * Periods.plane.dist i j))
    (hInv : ∀ (S : Finset Lattice) (y : S),
      ∑ j : S, |(precision D S 0)⁻¹ y j| ≤ N)
    (x y : Lattice) :
    |windowCov D Periods.plane.dist (planeBall x (3 * r + 3)) r 0 x y - C x y| ≤
      if Periods.plane.dist x y ≤ r then N * (t * U + B * (U * Real.exp (-α * r)))
        else U * Real.exp (-α * Periods.plane.dist x y) := by
  let E := planeBall x (3 * r + 3)
  by_cases hxy : Periods.plane.dist x y ≤ r
  · rw [ite_eq_left hxy]
    have hyx : Periods.plane.dist y x ≤ r := by
      rwa [dist_symm Periods.plane y x]
    have hxE (z : Lattice) (hz : Periods.plane.dist z x ≤ r) : z ∈ E := by
      apply IntegralBase.planeBall_mem_iff.mpr
      rw [← plane_dist_eq]
      have := dist_symm Periods.plane x z
      linarith
    have hyE (z : Lattice) (hz : Periods.plane.dist z y ≤ r) : z ∈ E := by
      apply IntegralBase.planeBall_mem_iff.mpr
      rw [← plane_dist_eq]
      have h := dist_triangle Periods.plane x y z
      rw [dist_symm Periods.plane y z] at h
      linarith
    have h1 := windowInv_error hr hcs hα hB hU ht hD hA hC hAC hAD hCe hInv E y x hyE hxy
    have h2 := windowInv_error hr hcs hα hB hU ht hD hA hC hAC hAD hCe hInv E x y hxE hyx
    rw [hCs y x] at h2
    change |(windowInv D Periods.plane.dist E r 0 x y +
      windowInv D Periods.plane.dist E r 0 y x) / 2 - C x y| ≤ _
    rw [show ∀ a b c : ℝ, (a + b) / 2 - c = ((a - c) + (b - c)) / 2 by
      intro a b c; ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      ((abs_add_le _ _).trans (by linarith))
  · rw [ite_eq_right hxy]
    have hyx : ¬ Periods.plane.dist y x ≤ r := by rwa [dist_symm Periods.plane y x]
    have h1 : windowInv D Periods.plane.dist E r 0 x y = 0 :=
      windowInv_zero (fun h => hxy (Finset.mem_filter.mp h.1).2)
    have h2 : windowInv D Periods.plane.dist E r 0 y x = 0 :=
      windowInv_zero (fun h => hyx (Finset.mem_filter.mp h.1).2)
    change |windowCov D Periods.plane.dist E r 0 x y - C x y| ≤ _
    simpa only [windowCov, h1, h2, add_zero, zero_div, zero_sub, _root_.abs_neg] using hCe x y

/-- Uniform bound on the absolute rows of every principal inverse of a window precision. -/
theorem principal_rows (cs Cs a : ℝ) (hcs : 0 < cs) (hCs : 0 < Cs) (ha : 0 < a) :
    ∃ N : ℝ, 0 < N ∧ ∀ (D : Lattice → Lattice → ℝ) (r : ℝ),
      IsWindowPrecision D Periods.plane.dist cs Cs a r →
      ∀ (S : Finset Lattice) (y : S), ∑ j : S, |(precision D S 0)⁻¹ y j| ≤ N := by
  obtain ⟨b, M, hb, _, hM, hdec⟩ := principal_decay cs Cs a hcs hCs ha
  obtain ⟨K, hK, hd⟩ := TorusSiteDist.proof
  refine ⟨M * DriftHighPrediction.latticeExpSum b, mul_pos hM
    (DriftHighPrediction.latticeExpSum_pos hb), ?_⟩
  intro D r hD S y
  have h := hdec Lattice D Periods.plane.dist r K hD (hd Lattice Periods.plane) S 0 le_rfl
  have hsum := DriftHighPrediction.dist_exp_mass Periods.plane hb (y : Lattice)
  calc
    _ ≤ ∑ j : S, M * Real.exp (-b * Periods.plane.dist y j) := by
      apply Finset.sum_le_sum
      intro j _
      simpa using h y j
    _ = M * ∑ j ∈ S, Real.exp (-b * Periods.plane.dist y j) := by
      rw [← Finset.mul_sum, sum_sites S (fun j => Real.exp (-b * Periods.plane.dist y j))]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((hsum.1.sum_le_tsum S (fun _ _ => Real.exp_nonneg _)).trans hsum.2) hM.le

end SigmaModel.LowKernelEstimates
