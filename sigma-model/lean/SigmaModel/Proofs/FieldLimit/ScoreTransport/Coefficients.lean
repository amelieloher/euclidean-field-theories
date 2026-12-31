module

public import SigmaModel.Defs.FieldLimit.Drift
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Rotation coefficients for the stopped transport score (L7993, L8051–L8055).
Period identification preserves the absolute weight budget. -/

public section

namespace SigmaModel

open MeasureTheory

noncomputable section

/-- Combining plane weights at wrapped sites does not increase their absolute mass. -/
theorem TorusChain.fieldCoarseWeight_abs_sum (X : TorusChain) (k : ℕ)
    (o : Lattice) (w : Lattice → ℝ) (hw : Summable (fun z => |w z|)) :
    (∑ Z : X.Grp k, |X.fieldCoarseWeight k o w Z|) ≤ ∑' z, |w z| := by
  let f : Lattice → X.Grp k := fun z => (X.per k).proj (o + z)
  have h (Z : X.Grp k) : |X.fieldCoarseWeight k o w Z| ≤
      ∑' z : {z // f z = Z}, |w z| := by
    have hs : Summable (fun z : {z // f z = Z} => ‖w z‖) := by
      simp only [Real.norm_eq_abs]
      exact hw.subtype (fun z => f z = Z)
    change |∑' z : {z // f z = Z}, w z| ≤ _
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs
  calc
    _ ≤ ∑ Z : X.Grp k, ∑' z : {z // f z = Z}, |w z| :=
      Finset.sum_le_sum fun Z _ => h Z
    _ = _ := by
      have ht := (hw.hasSum.tsum_fiberwise f).tsum_eq
      rwa [tsum_fintype] at ht

/-- A coordinate rotation has amplitude bounded by twice the absolute cell mass
when the test vector lies in the unit ball. -/
theorem TorusChain.fieldRotation_abs_le (X : TorusChain) {J n : ℕ}
    (k : Fin (J + 1)) (o : Lattice) (w : Lattice → ℝ) (u : Amb n) (hu : ‖u‖ ≤ 1)
    (q : X.LocHistory J n) (a : LiftLabel (X.Grp k) n) :
    |X.fieldRotation k o w u q a| ≤ 2 * |X.fieldCoarseWeight k o w a.1| := by
  have hq : ‖(q k a.1 : Amb n)‖ = 1 := mem_sphere_zero_iff_norm.mp (q k a.1).property
  have hu' (i : Fin n) : |u i| ≤ 1 :=
    (PiLp.norm_apply_le u i).trans hu
  have hq' (i : Fin n) : |(q k a.1 : Amb n) i| ≤ 1 :=
    (PiLp.norm_apply_le (q k a.1 : Amb n) i).trans_eq hq
  unfold fieldRotation pointRotation
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [show X.fieldCoarseWeight k o w a.1 * u a.2.1.2 * (q k a.1 : Amb n) a.2.1.1 -
      (q k a.1 : Amb n) a.2.1.2 * (X.fieldCoarseWeight k o w a.1 * u a.2.1.1) =
      X.fieldCoarseWeight k o w a.1 *
        (u a.2.1.2 * (q k a.1 : Amb n) a.2.1.1 -
          (q k a.1 : Amb n) a.2.1.2 * u a.2.1.1) by ring, abs_mul]
  rw [mul_comm (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
  rw [abs_mul, abs_mul]
  linarith [mul_le_mul (hu' a.2.1.2) (hq' a.2.1.1) (abs_nonneg _) zero_le_one,
    mul_le_mul (hq' a.2.1.2) (hu' a.2.1.1) (abs_nonneg _) zero_le_one]

/-- Rotation coefficients at the observed level are measurable. -/
theorem TorusChain.fieldRotation_measurable (X : TorusChain) {J n : ℕ}
    (k : Fin (J + 1)) (o : Lattice) (w : Lattice → ℝ) (u : Amb n) :
    Measurable (X.fieldRotation k o w u) := by
  apply Measurable.of_eval
  intro a
  unfold fieldRotation pointRotation
  have hr (i : Fin n) : Measurable (fun q : X.LocHistory J n =>
      (q k a.1 : Amb n) i) := by
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      (measurable_subtype_coe.comp ((measurable_pi_apply a.1).comp (measurable_pi_apply k)))
  exact (measurable_const.mul (hr _)).sub ((hr _).mul measurable_const)

/-- The sum of deterministic amplitude bounds over all rotation labels is controlled
by the absolute mass of finitely supported plane weights. -/
theorem TorusChain.fieldRotation_label_budget (X : TorusChain) (n k : ℕ)
    (o : Lattice) (w : Lattice →₀ ℝ) :
    (∑ a : LiftLabel (X.Grp k) n, 2 * |X.fieldCoarseWeight k o w a.1|) ≤
      2 * (n : ℝ)^2 * ∑ z ∈ w.support, |w z| := by
  classical
  have hz (z : Lattice) (hz : z ∉ w.support) : |w z| = 0 := by
    rw [Finsupp.notMem_support_iff.mp hz, abs_zero]
  have hw : Summable (fun z => |w z|) := summable_of_ne_finset_zero hz
  have hm := X.fieldCoarseWeight_abs_sum k o w hw
  rw [tsum_eq_sum (s := w.support) hz] at hm
  have hcard : (Fintype.card (Bg.RotPlane n) : ℝ) ≤ (n : ℝ)^2 := by
    exact_mod_cast (show Fintype.card (Bg.RotPlane n) ≤ n^2 from by
      simpa [Bg.RotPlane, pow_two] using
        Fintype.card_subtype_le (fun p : Fin n × Fin n => p.1 < p.2))
  calc
    _ = 2 * (Fintype.card (Bg.RotPlane n) : ℝ) *
        ∑ Z : X.Grp k, |X.fieldCoarseWeight k o w Z| := by
      simp [Fintype.sum_prod_type, mul_left_comm, mul_assoc, Finset.mul_sum]
    _ ≤ _ := by gcongr

end

end SigmaModel
