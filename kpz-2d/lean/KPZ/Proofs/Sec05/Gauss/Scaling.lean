module

public import KPZ.Proofs.Sec05.Gauss.PeriodicProduct
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Sec05.Gauss.PairMass

/-!
The scale change of the pair potentials and the periodized Gaussian.
-/

open Filter MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal

namespace KPZ

/-- The sum over increasing pairs agrees with the nested sum of Lemma 5.5. -/
public theorem gauss_sum_pair {n : ℕ} (a : (Fin n × Fin n) → ℝ) :
    (∑ e : GaussPair n, a e.1) = ∑ i, ∑ j ∈ Finset.Ioi i, a (i, j) := by
  classical
  let S := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)
  have he : ∀ p : Fin n × Fin n, p ∈ S ↔ p.1 < p.2 := by simp [S]
  rw [← Finset.sum_subtype S he a]
  have hP : (Finset.univ : Finset (Fin n × Fin n)) = Finset.univ ×ˢ Finset.univ :=
    Finset.univ_product_univ.symm
  simp only [S, hP, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp

/-- The scaled period is at least two both in extended and real form. -/
public theorem gauss_scaled_period {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1 / 2) :
    2 ≤ l / ENNReal.ofReal r ∧ 2 ≤ (l / ENNReal.ofReal r).toReal := by
  have hp : l / ENNReal.ofReal r < ⊤ :=
    ENNReal.div_lt_top hlt.ne ((ne_of_gt (ENNReal.ofReal_pos.mpr hr)))
  have hr' : ENNReal.ofReal r ≤ ENNReal.ofReal (1 / 2 : ℝ) := ENNReal.ofReal_le_ofReal hr₁
  have h : (2 : ℝ≥0∞) ≤ l / ENNReal.ofReal r := by
    refine (ENNReal.le_div_iff_mul_le (Or.inl ((ne_of_gt (ENNReal.ofReal_pos.mpr hr))))
      (Or.inl ENNReal.ofReal_ne_top)).2 ?_
    have he : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) = 1 := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    calc
      _ ≤ (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) := by gcongr
      _ = 1 := he
      _ ≤ l := hl
  exact ⟨h, by exact_mod_cast ENNReal.toReal_mono hp.ne h⟩

/-- The sum of scaled pair potentials gives (V_{r,m}). -/
public theorem gauss_scale_potential {n : ℕ} (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    {r : ℝ} (hr : 0 < r) (m Y : Fin n → Plane) :
    let c (e : GaussPair n) := r⁻¹ • (m e.1.2 - m e.1.1)
    (∑ e : GaussPair n, gaussScaledPairPotential η (d / r) v (l / ENNReal.ofReal r) c e
      (toLp 2 Y)) = r ^ 2 * pairSumPotential η d v l (m + r • Y) := by
  dsimp only
  unfold pairSumPotential
  simp only [Finset.mul_sum]
  let a (p : Fin n × Fin n) :=
    r ^ 2 * periodize l (pairPotential η d v) ((m + r • Y) p.1 - (m + r • Y) p.2)
  rw [← gauss_sum_pair a]
  apply Finset.sum_congr rfl
  intro e _
  unfold a gaussScaledPairPotential
  rw [gaussPairDisplacement_apply]
  have he : Y e.1.1 - Y e.1.2 - r⁻¹ • (m e.1.2 - m e.1.1) =
      r⁻¹ • ((m + r • Y) e.1.1 - (m + r • Y) e.1.2) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_sub, smul_add, smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul]
    abel
  rw [he, gauss_periodize_pairPotential_scale η hr]

/-- At the center of the scaled pair law the variance-two heat kernel gives
the periodic Gaussian in the statement, including its factor (1/(4pi)). -/
public theorem gauss_scale_heat_center (l : ℝ≥0∞) {r : ℝ} (hr : 0 < r) (z : Plane) :
    periodize (l / ENNReal.ofReal r) (heatKernel 2) (r⁻¹ • (-z)) =
      (4 * Real.pi)⁻¹ * periodicGaussSum l r z := by
  have hl : ENNReal.ofReal r⁻¹ * l = l / ENNReal.ofReal r := by
    rw [ENNReal.ofReal_inv_of_pos hr, div_eq_mul_inv, mul_comm]
  let E : lattice l ≃ lattice l :=
    { toFun := fun β => ⟨-(β : Plane), WeightAux.neg_mem_lattice β.2⟩
      invFun := fun β => ⟨-(β : Plane), WeightAux.neg_mem_lattice β.2⟩
      left_inv := fun β => Subtype.ext (neg_neg β.1)
      right_inv := fun β => Subtype.ext (neg_neg β.1) }
  unfold periodize periodicGaussSum
  rw [← hl, ← (gaussLatticeDilation l (inv_pos.mpr hr)).tsum_eq]
  rw [← E.tsum_eq (fun β : lattice l => heatKernel 2
    (r⁻¹ • (-z) - (gaussLatticeDilation l (inv_pos.mpr hr) β : Plane))), ← tsum_mul_left]
  refine tsum_congr fun β => ?_
  change heatKernel 2 (r⁻¹ • (-z) - r⁻¹ • (-(β : Plane))) = _
  rw [← smul_sub, neg_sub_neg]
  unfold heatKernel
  rw [norm_smul, norm_sub_rev, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  have he : -((r⁻¹ * ‖z - (β : Plane)‖) ^ 2) / (2 * 2) =
      -‖z - (β : Plane)‖ ^ 2 / (4 * r ^ 2) := by
    field_simp [hr.ne']
    norm_num
  rw [he]
  ring

end KPZ
