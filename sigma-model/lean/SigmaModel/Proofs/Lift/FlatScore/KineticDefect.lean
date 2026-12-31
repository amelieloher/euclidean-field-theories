module

public import SigmaModel.Proofs.Lift.FlatScore.ChartData
public import SigmaModel.Proofs.Lift.FlatScore.FoldedKinetic
public import SigmaModel.Proofs.Lift.FlatScore.KineticJets
import SigmaModel.Proofs.Lift.Chart.Fourier
import SigmaModel.Proofs.Lift.Chart.Kernel
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
import SigmaModel.Proofs.Spin.Smoothing.Kernel

/-!
# The kinetic part of the clipped perturbation

The diagonal compensation of L3870 removes the constant height term in the
difference between the kinetic action and its parent quadratic (L3890–L3898).
-/

@[expose] public section

open Filter
open scoped Matrix RealInnerProductSpace

namespace SigmaModel.LiftFlatScore

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

def frozenKinetic (V : Config (Coarse D) n) : ℝ :=
  (D.strength / 2) * ∑ i, ∑ j, D.chart.kinetic i j *
    inner ℝ (V (D.chart.parent i) : Amb n) (V (D.chart.parent j))

def kineticQuadratic (V : Config (Coarse D) n) (y : Fine D → Amb n) : ℝ :=
  (∑ i, ∑ j, D.chart.kinetic i j * inner ℝ (y i) (y j)) / 2 +
  (spinNoise D.strength)⁻¹ * ∑ i, ∑ j, D.chart.kinetic i j *
    inner ℝ (y i) (V (D.chart.parent j))

def clippedTangent (e : Sph n) (p : D.CommonCoords) (x : Fine D) : Amb n :=
  let V := (D.commonRead e p).2
  D.chart.clip V (D.chart.commonFrame e V *ᵥ p.2) x

theorem kinetic_residual_jets {F : FormClass} (hform : IsForm F D.form)
    {A : ℝ} (hA : 1 ≤ A)
    {p : D.CommonCoords} (e : Sph n) (hs : 1 ≤ Real.log D.strength) (hb : 1 ≤ D.strength)
    (ht : |scale D| * 2 ≤ 1) (hc : coherent D e p)
    (hfields : ∀ x, JetAt 5 (modelParent D e (D.chart.parent x)) p A ∧
        JetAt 5 (parentOffset D e (D.chart.parent x)) p A ∧
        JetAt 5 (modelTangent D e x) p A ∧ JetAt 5 (modelHeight D e x) p A) :
    let C := 3 * (2 ^ (5 : ℕ)) ^ 2 * (2 * A) ^ 3 + (2 ^ (5 : ℕ)) ^ 3 * (2 * A) ^ 4
    JetAt 5 (fun u =>
      let V := (D.commonRead e u).2
      LiftActionPart.value D .kinetic (D.commonRead e u).1 V -
        frozenKinetic D V - kineticQuadratic D V (clippedTangent D e u)) p
      (4 * (L : ℝ) ^ 2 * (max F.upper 0) * C * D.strength⁻¹ * Real.log D.strength ^ 320) := by
  classical
  intro C
  let K := D.chart.kinetic
  let v := fun (i : Fine D) q => modelParent D e (D.chart.parent i) q
  let y := modelTangent D e
  let d := modelHeight D e
  let u := fun (i j : Fine D) q =>
    parentOffset D e (D.chart.parent i) q - parentOffset D e (D.chart.parent j) q
  let T := (liftAux L D.strength).per 0
  let σ := 1 + Real.log D.strength
  let b := D.strength
  let g := spinNoise b
  let t := scale D
  let R := radius D
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hs₀ : 0 < Real.log D.strength := zero_lt_one.trans_le hs
  have hσ : 1 ≤ σ := by dsimp [σ]; linarith
  have hrows i : ∑ j, K i j = 0 := fold_actionKernel_zero_row T hform hσ i
  obtain ⟨_, _, _, _, hkernel⟩ := SpinActionKernelSpec.proof F
  have hsym i j : K i j = K j i :=
    LiftChartBounds.fold_conv_symmetric T (hkernel D.form hform σ hσ).1 i j
  have hrow i : ∑ j, |K i j| ≤ 2 * max F.upper 0 := by
    have h := LiftChartBounds.cut_fold_bound T hform σ
    have hsum := (h.1 i).2
    rw [tsum_fintype] at hsum
    refine (Finset.sum_le_sum fun j _ => ?_).trans (by simpa only [Real.norm_eq_abs] using hsum)
    exact le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg F.rate_pos.le (ObsEnergy.dist_nonneg T i j)))
  have hlarge : 1 ≤ 2 * A := by linarith
  have hnorm := kinetic_normalized_jets y v d u K hlarge hrow
    (fun i => (hfields i).2.2.1.mono (by linarith))
    (fun i => (hfields i).1.mono (by linarith))
    (fun i => (hfields i).2.2.2.mono (by linarith))
    (fun i j => by simpa only [u, two_mul] using (hfields i).2.1.sub (hfields j).2.1)
  have hY : b * t = g⁻¹ * R := by
    have hgb : b * g = g⁻¹ := by
      have hg : 0 < g := inv_pos.mpr (Real.sqrt_pos.mpr hb₀)
      have hg₂ : g ^ 2 = b⁻¹ := spinNoise_sq hb₀
      rw [← one_div]
      apply (eq_div_iff hg.ne').mpr
      rw [mul_assoc, ← pow_two, hg₂, mul_inv_cancel₀ hb₀.ne']
    change b * (g * R) = g⁻¹ * R
    rw [← mul_assoc, hgb]
  have hYY : b * t ^ 2 = R ^ 2 := by
    change b * (g * R) ^ 2 = R ^ 2
    rw [mul_pow, spinNoise_sq hb₀, ← mul_assoc, mul_inv_cancel₀ hb₀.ne', one_mul]
  have hunit : b * t ^ 4 / 2 = (b⁻¹ * R ^ 4) / 2 := by
    rw [show t = g * R from rfl, scaled_cost_units hb₀]
  have heq : (fun q =>
      let V := (D.commonRead e q).2
      LiftActionPart.value D .kinetic (D.commonRead e q).1 V -
        frozenKinetic D V - kineticQuadratic D V (clippedTangent D e q)) =ᶠ[nhds p]
      (fun q => (b * t ^ 4 / 2) * ∑ i, ∑ j, K i j *
        (-(d i q + d j q) * ‖u i j q‖ ^ 2 / 2 + d i q * inner ℝ (u i j q) (y j q) -
          d j q * inner ℝ (y i q) (u i j q) + d i q * d j q * inner ℝ (v i q) (v j q))) := by
    filter_upwards [coherent_at D hc] with q hq
    let V := (D.commonRead e q).2
    have hV i : (V (D.chart.parent i) : Amb n) = v i q :=
      modelParent_eq D hs₀ (hq _).le
    have hY' i : clippedTangent D e q i = R • y i q := modelTangent_eq D hs₀ (hq _)
    have hQ' i : ((D.commonRead e q).1 i : Amb n) = v i q + t • y i q + (t ^ 2 * d i q) • v i q :=
      commonRead_model D hs₀ (hq _) ((mul_le_mul_of_nonneg_left (norm_unitClip_le _)
        (abs_nonneg t)).trans ht)
    have hR' i j : v i q - v j q = t • u i j q := by
      dsimp [v, u]
      rw [modelParent_form D (hq _).le, modelParent_form D (hq _).le]
      simp [smul_sub, t]
    have hid := kinetic_defect K t (fun i => v i q) (fun i => y i q)
      (fun i => ((D.commonRead e q).1 i : Amb n)) (fun i => d i q) (fun i j => u i j q)
      hrows hsym (fun i => by rw [← hV i]; simp)
      (normalized_tangent_orthogonal D hs₀ hq) hQ' hR'
    change LiftActionPart.value D .kinetic (D.commonRead e q).1 V -
      frozenKinetic D V - kineticQuadratic D V (clippedTangent D e q) = _
    have hquad₁ : (∑ i, ∑ j, K i j * inner ℝ (clippedTangent D e q i)
        (clippedTangent D e q j)) = R ^ 2 * ∑ i, ∑ j, K i j * inner ℝ (y i q) (y j q) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hY' i, hY' j, real_inner_smul_left, real_inner_smul_right]
      ring
    have hquad₂ : (∑ i, ∑ j, K i j * inner ℝ (clippedTangent D e q i)
        (V (D.chart.parent j))) = R * ∑ i, ∑ j, K i j * inner ℝ (y i q) (v j q) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hY' i, hV j, real_inner_smul_left]
      ring
    have hquad : kineticQuadratic D V (clippedTangent D e q) =
        (b * t ^ 2) * (∑ i, ∑ j, K i j * inner ℝ (y i q) (y j q)) / 2 +
          (b * t) * (∑ i, ∑ j, K i j * inner ℝ (y i q) (v j q)) := by
      unfold kineticQuadratic
      rw [hquad₁, hquad₂, hYY, hY, mul_assoc]
    rw [LiftActionPart.value, folded_kinetic_action _ _ _ _ (zero_le_one.trans hσ)]
    rw [hquad]
    simp only [frozenKinetic, hV]
    simp only [mul_sub, Finset.sum_sub_distrib] at hid
    change (b / 2) * (∑ i, ∑ j, K i j *
          inner ℝ ((D.commonRead e q).1 i : Amb n) ((D.commonRead e q).1 j)) -
        (b / 2) * (∑ i, ∑ j, K i j * inner ℝ (v i q) (v j q)) -
        ((b * t ^ 2) * (∑ i, ∑ j, K i j * inner ℝ (y i q) (y j q)) / 2 +
          (b * t) * (∑ i, ∑ j, K i j * inner ℝ (y i q) (v j q))) = _
    linear_combination (b / 2) * hid
  have hjet := hnorm.smul (b * t ^ 4 / 2)
  refine (hjet.congr heq).mono ?_
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ b * t ^ 4 / 2), hunit]
  change (b⁻¹ * R ^ 4 / 2) * (Fintype.card (Fine D) * (2 * max F.upper 0) * C) ≤ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sites_card_bound L hs) (by positivity)) (by positivity))
    (by positivity)).trans_eq ?_
  dsimp [R, radius, b]
  ring_nf

end

end SigmaModel.LiftFlatScore
