module

public import SigmaModel.Defs.Cluster.Reversal
public import SigmaModel.Proofs.Bg.Laws.Tower.Rotation

/-! Coordinate reduction for ScreenDecayAtGrid at L6190. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.ScreenDecay

private theorem coord_measurable {n t w : ℕ} (x y : Site t w) (i : Fin n) :
    Measurable (fun q : Config (Site t w) n =>
      (q x : Amb n) i * (q y : Amb n) i) :=
  (((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp
    (continuous_subtype_val.comp (continuous_apply x))).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp
    (continuous_subtype_val.comp (continuous_apply y)))).measurable

private theorem coord_abs_le {n : ℕ} (q : Sph n) (i : Fin n) :
    |(q : Amb n) i| ≤ 1 := by
  have h := PiLp.norm_apply_le (q : Amb n) i
  simpa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp q.property] using h

theorem spinProduct_measurable {n t w : ℕ} (hn : 3 ≤ n) (x y : Site t w) :
    Measurable (screenSpinProduct hn x y) :=
  coord_measurable x y _

theorem spinProduct_abs_le {n t w : ℕ} (hn : 3 ≤ n) (x y : Site t w)
    (q : Config (Site t w) n) : |screenSpinProduct hn x y q| ≤ 1 := by
  unfold screenSpinProduct screenFirst
  rw [abs_mul]
  simpa using mul_le_mul (coord_abs_le (q x) _) (coord_abs_le (q y) _)
    (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

private theorem coordinate_integral_eq {n t w : ℕ} [NeZero t] [NeZero w]
    (hn : 3 ≤ n) (β : ℝ) (η : Config (Site t w) n) (x y : Site t w) (i : Fin n) :
    (∫ q, (q x : Amb n) i * (q y : Amb n) i ∂torusLaw β t w n) =
      ∫ q, screenSpinProduct hn x y q ∂torusLaw β t w n := by
  let j : Fin n := ⟨0, by omega⟩
  let R : Amb n ≃ₗᵢ[ℝ] Amb n :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j i)
  have hR := (Bg.CondLawRotation.proof n t w β Finset.univ η R).2.2
  have hm : Measurable (rotConfig R : Config (Site t w) n → Config (Site t w) n) := by
    apply Measurable.of_eval
    intro z
    exact (R.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable.comp
      (measurable_pi_apply z)
  have h := integral_map (μ := torusLaw β t w n) hm.aemeasurable
    (spinProduct_measurable hn x y).aestronglyMeasurable
  rw [hR] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [] with q
  change (q x : Amb n) i * (q y : Amb n) i = R (q x : Amb n) j * R (q y : Amb n) j
  simp [R, Equiv.swap_comm j i]

theorem dot_eq_first {n t w : ℕ} [NeZero t] [NeZero w]
    (hn : 3 ≤ n) (β : ℝ) (η : Config (Site t w) n) (x y : Site t w) :
    (∫ q, ⟪(q x : Amb n), (q y : Amb n)⟫_ℝ ∂torusLaw β t w n) =
      (n : ℝ) * ∫ q, screenSpinProduct hn x y q ∂torusLaw β t w n := by
  let := isProbabilityMeasure_torusLaw (n := n) (by omega) β t w
  have he (q : Config (Site t w) n) :
      ⟪(q x : Amb n), (q y : Amb n)⟫_ℝ =
        ∑ i : Fin n, (q x : Amb n) i * (q y : Amb n) i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  simp_rw [he]
  rw [integral_finsetSum _]
  · simp [coordinate_integral_eq hn β η x y]
  · intro i _
    exact Integrable.of_bound (coord_measurable x y i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_mul]
        simpa using mul_le_mul (coord_abs_le (q x) i) (coord_abs_le (q y) i)
          (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1))

end SigmaModel.ScreenDecay
