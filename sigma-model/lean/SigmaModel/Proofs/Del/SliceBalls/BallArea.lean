module

public import SigmaModel.Proofs.Del.SliceBalls.Fibre
public import SigmaModel.Proofs.Prob.BallPoincare.Chart
import SigmaModel.Proofs.Bg.Sphere.Polar.Caps

/-! Uniform area bounds for the product balls in `DelSliceBalls`, P2:L3933–3939. -/

@[expose] public section

namespace SigmaModel.DelSliceBalls

open Compact Del MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

/-- The mass of a chord ball in a product of a bounded number of spheres. -/
theorem product_ball_mass (N : ℕ) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
      ∀ (I : Type) [Fintype I], Fintype.card I ≤ N → ∀ q : Config I 3,
        c ≤ productUnif I 3 (ball q r) := by
  obtain ⟨c, _, hc, _, hcap, _⟩ := Bg.SpherePolar.cap_bounds 3 (by decide)
  let a := min 1 (ENNReal.ofReal (c * r ^ (3 - 1 : ℕ)))
  have ha : a ≠ 0 := by
    dsimp [a]
    exact (lt_min one_pos (ENNReal.ofReal_pos.mpr (by positivity))).ne'
  have ha₁ : a ≤ 1 := min_le_left _ _
  refine ⟨a ^ N, pow_ne_zero _ ha, ((pow_le_one₀ bot_le ha₁).trans_lt
    ENNReal.one_lt_top).ne, fun I _ hI q => ?_⟩
  have he : ball q r = univ.pi (fun i => ball (q i) r) := by
    ext v
    simp [mem_ball, dist_pi_lt_iff hr]
  have := isProbabilityMeasure_sphUnif (n := 3) (by decide)
  rw [he, productUnif, Measure.pi_pi]
  calc
    _ ≤ a ^ Fintype.card I := pow_le_pow_right_of_le_one' ha₁ hI
    _ = ∏ _ : I, a := by simp
    _ ≤ _ := Finset.prod_le_prod fun i _ => (min_le_right _ _).trans (hcap (q i) r hr hr₁)

variable {R : ℕ} [NeZero R] {P : Finset (Site R R)} {e q : Spins R 3}

/-- The probability average uses raw area restricted to the fibre ball. -/
def ballArea (P : Finset (Site R R)) (e q : Spins R 3) (r : ℝ) :
    Measure (Spins R 3) := normalize ((area P e).restrict (ball q r))

theorem area_restrict_eq (hq : agreesOff P e q) (r : ℝ) :
    (area P e).restrict (ball q r) =
      ((productUnif P 3).restrict (ball (fun x : P => q x) r)).map (attach P e) := by
  rw [area, Measure.restrict_map (attach_continuous P e).measurable measurableSet_ball]
  congr 2
  ext v
  change dist (attach P e v) q < r ↔ _
  conv_lhs => rw [← attach_of_agreesOff hq]
  rw [(attach_isometry P e).dist_eq]
  rfl

theorem area_ball_eq (hq : agreesOff P e q) (r : ℝ) :
    area P e (ball q r) = productUnif P 3 (ball (fun x : P => q x) r) := by
  have h := congrArg (fun μ : Measure (Spins R 3) => μ univ) (area_restrict_eq hq r)
  simpa [Measure.map_apply (attach_continuous P e).measurable MeasurableSet.univ] using h

theorem ballArea_eq_map (hq : agreesOff P e q) {r : ℝ} (hr : 0 < r) :
    ballArea P e q r = (probProductBall (fun x : P => q x) r).map (attach P e) := by
  unfold ballArea probProductBall normalize
  rw [Measure.map_smul _ (attach_continuous P e).measurable.aemeasurable,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ, area_ball_eq hq,
    area_restrict_eq hq, show {v : Config P 3 | ∀ i, dist (v i) (q i) < r} =
      ball (fun x : P => q x) r by ext v; exact (dist_pi_lt_iff hr).symm]

theorem ballArea_probability (hq : agreesOff P e q) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (ballArea P e q r) := by
  have := BallPoincare.productBall_probability (fun x : P => q x) hr
  rw [ballArea_eq_map hq hr]
  infer_instance

theorem ballArea_support (P : Finset (Site R R)) (e q : Spins R 3) (r : ℝ) :
    ∀ᵐ a ∂ballArea P e q r, a ∈ ball q r :=
  (ae_restrict_mem measurableSet_ball).filter_mono (Measure.ae_smul_measure_le _)

theorem ballArea_le {r : ℝ} {c : ℝ≥0∞} (hc : c ≤ area P e (ball q r)) :
    ballArea P e q r ≤ c⁻¹ • (area P e).restrict (ball q r) := by
  unfold ballArea normalize
  rw [Measure.restrict_apply_univ]
  intro s
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_left (ENNReal.inv_le_inv.mpr hc) _

end

end SigmaModel.DelSliceBalls
