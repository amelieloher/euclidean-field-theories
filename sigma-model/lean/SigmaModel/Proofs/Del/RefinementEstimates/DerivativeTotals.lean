module

public import SigmaModel.Proofs.Del.RefinementEstimates.PhysicalMesh
public import SigmaModel.Proofs.Del.RefinementEstimates.Telescope
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# DelRefinementEstimates: summing directional derivative bounds
Integrate the mesh estimates in P2:L4461–4466 and keep the bound on unit-scale energy
independent of the distance from the origin.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Del MeasureTheory

/-- A bound for each of the two coordinate directions bounds their total energy. -/
theorem integral_directions {B : Set E2} {e : Fin 2 → E2 → ℝ} {C : ℝ}
    (he : ∀ i, IntegrableOn (e i) B ∧ (∫ z in B, e i z) ≤ C) :
    (∫ z in B, ∑ i, e i z) ≤ 2*C := by
  rw [integral_finsetSum _ (fun i _ => (he i).1)]
  exact (Finset.sum_le_sum (fun i _ => (he i).2)).trans_eq (by simp [two_mul])

/-- Each directional derivative of the first affine sample is bounded using unit spins. -/
theorem base_directional_energy {R : ℕ} [NeZero R] {h : ℝ}
    (hh : 0 < h) (o : Site R R) (u : Config (Site R R) 3) (z : E2) (i : Fin 2) :
    let f := fun w => ‖fderiv ℝ (affineField h o u) w (EuclideanSpace.single i 1)‖^2
    IntegrableOn f (Metric.closedBall z 2) ∧
      (∫ w in Metric.closedBall z 2, f w) ≤ 16*Real.pi*(h⁻¹)^2 := by
  let f := fun w => ‖fderiv ℝ (affineField h o u) w (EuclideanSpace.single i 1)‖^2
  let v := fun p => (u (meshSite o p) : Amb 3)
  have hv (p : ℤ × ℤ) : ‖v p‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp (u (meshSite o p)).property
  have hn (p : ℤ × ℤ) : ‖h⁻¹ • meshDiff v i p‖ ≤ h⁻¹*2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), meshDiff]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (by rw [hv, hv]; norm_num)) (by positivity)
  let B := Metric.closedBall z 2
  have hB : volume B = ENNReal.ofReal (4*Real.pi) := by
    change volume (Metric.closedBall z 2) = _
    rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (by norm_num : 0 ≤ (2:ℝ)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^2)]
    norm_num
  have hf : ∀ᵐ w ∂volume.restrict B, f w ≤ (h⁻¹*2)^2 := by
    apply ae_restrict_of_ae
    filter_upwards [ae_mesh_derivative hh v] with w hw
    unfold f
    rw [← show meshField h v = affineField h o u from meshField_eq_affineField ..]
    exact (pow_le_pow_left₀ (norm_nonneg _) (by rcases hw i with H | H <;> rw [H] <;> exact hn _) 2)
  have hconst : IntegrableOn (fun _ : E2 => (h⁻¹*2)^2) B :=
    integrableOn_const (by rw [hB]; exact ENNReal.ofReal_ne_top)
  have hmeas : Measurable f :=
    (measurable_fderiv_apply_const ℝ (affineField h o u) _).norm.pow_const 2
  have hi : IntegrableOn f B := hconst.mono' hmeas.aestronglyMeasurable
    (hf.mono fun w hw => by rw [Real.norm_of_nonneg (show 0 ≤ f w from sq_nonneg _)]; exact hw)
  refine ⟨hi, (integral_mono_ae hi hconst hf).trans_eq ?_⟩
  rw [integral_const, Measure.real, Measure.restrict_apply_univ, hB,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  ring

/-- Integrate the telescoped gradient increments in both coordinate directions. -/
theorem gradient_total {r C d : ℝ} (hr : 0 < r) (hr₁ : r < 1) (hC : 0 ≤ C)
    (f : ℕ → JoinContField) {j k : ℕ} (hjk : j ≤ k)
    (h : ∀ l, j ≤ l → l < k → ∀ i : Fin 2,
      let e := fun z => ‖(fderiv ℝ (f (l+1)) z-fderiv ℝ (f l) z)
        (EuclideanSpace.single i 1)‖^2
      IntegrableOn e (joinContDisk d) ∧ (∫ z in joinContDisk d, e z) ≤ C*(r^2)^l) :
    gradDistanceSq d (f k) (f j) ≤ 2*(C/(1-r)^2*(r^2)^j) := by
  unfold gradDistanceSq
  apply integral_directions
  intro i
  simp only [sub_apply]
  exact telescope_integral (fun l z => fderiv ℝ (f l) z (EuclideanSpace.single i 1))
    _ hr hr₁ hC (fun l => measurable_fderiv_apply_const ℝ (f l) _) hjk
    (fun l hl₀ hl₁ => by simpa only [sub_apply] using h l hl₀ hl₁ i)

/-- A bounded starting energy and summable increments control the energy on every local disk. -/
theorem slope_total {r C E d : ℝ} (hr : 0 < r) (hr₁ : r < 1) (hC : 0 ≤ C)
    (f : ℕ → JoinContField) {k : ℕ} (hk : 1 ≤ k)
    (hbase : ∀ z ∈ joinContDisk d, ∀ i : Fin 2,
      let e := fun w => ‖fderiv ℝ (f 1) w (EuclideanSpace.single i 1)‖^2
      IntegrableOn e (Metric.closedBall z 2) ∧ (∫ w in Metric.closedBall z 2, e w) ≤ E)
    (h : ∀ l, 1 ≤ l → l < k → ∀ z ∈ joinContDisk d, ∀ i : Fin 2,
      let e := fun w => ‖(fderiv ℝ (f (l+1)) w-fderiv ℝ (f l) w)
        (EuclideanSpace.single i 1)‖^2
      IntegrableOn e (Metric.closedBall z 2) ∧ (∫ w in Metric.closedBall z 2, e w) ≤ C*(r^2)^l) :
    SlopeBound d (4*(E+C/(1-r)^2)) (f k) := by
  intro z hz
  refine (integral_directions (C := 2*(E+C/(1-r)^2)) ?_).trans_eq (by ring)
  intro i
  let v := fun l w => fderiv ℝ (f l) w (EuclideanSpace.single i 1)
  have hm l : Measurable (v l) := measurable_fderiv_apply_const ℝ (f l) _
  obtain ⟨hi, hI⟩ := telescope_integral v (Metric.closedBall z 2) hr hr₁ hC hm hk
    (fun l hl₀ hl₁ => by simpa only [sub_apply] using h l hl₀ hl₁ z hz i)
  have he : (∫ w in Metric.closedBall z 2, ‖v k w-v 1 w‖^2) ≤ C/(1-r)^2 :=
    hI.trans (mul_le_of_le_one_right (by positivity)
      (by simpa only [pow_one] using pow_le_one₀ hr.le hr₁.le (n := 2)))
  obtain ⟨hi₀, hI₀⟩ := hbase z hz i
  obtain ⟨hi', hI'⟩ := integrate_split (by norm_num : 0 < (1/2 : ℝ)) (by norm_num)
    (hm 1) ((hm k).sub (hm 1)) hi₀ hi hI₀ he
  have hsum (w : E2) : v 1 w+(v k w-v 1 w) = v k w := by abel
  change IntegrableOn (fun w => ‖v 1 w+(v k w-v 1 w)‖^2) (Metric.closedBall z 2) at hi'
  change (∫ w in Metric.closedBall z 2, ‖v 1 w+(v k w-v 1 w)‖^2) ≤ _ at hI'
  simp only [hsum] at hi' hI'
  exact ⟨hi', hI'.trans_eq (by ring)⟩

end SigmaModel.DelRefinementEstimates
