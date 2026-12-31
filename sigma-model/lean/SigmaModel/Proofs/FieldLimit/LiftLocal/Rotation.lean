module

public import SigmaModel.Defs.FieldLimit.Drift
public import SigmaModel.Proofs.Cost.Copied.Fields
public import SigmaModel.Proofs.Lift.Preliminary.Arrays
public import SigmaModel.Proofs.FieldLimit.ScoreTransport.Coefficients

/-! FieldLiftLocal, L7999–L8012: the observed spin's weighted rotation array. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldLiftLocalAux

/-- The rotation coefficients of the wedge with a fixed vector at one site. -/
@[expose] noncomputable def rotationSite {n : ℕ} (u v : Amb n) : EuclideanSpace ℝ (Bg.RotPlane n) :=
  WithLp.toLp 2 fun τ => u τ.1.2 * v τ.1.1 - v τ.1.2 * u τ.1.1

theorem rotationSite_sub {n : ℕ} (u v w : Amb n) :
    rotationSite u (v-w) = rotationSite u v - rotationSite u w := by
  apply PiLp.ext
  intro τ
  simp [rotationSite]
  ring

/-- Uniform norm bound for the wedge coefficient map. -/
theorem rotationSite_norm {n : ℕ} (u v : Amb n) (hu : ‖u‖ ≤ 1) :
    ‖rotationSite u v‖ ≤ 2 * Real.sqrt (Fintype.card (Bg.RotPlane n)) * ‖v‖ := by
  have h (τ : Bg.RotPlane n) : |rotationSite u v τ| ≤ 2 * ‖v‖ := by
    change |u τ.1.2 * v τ.1.1 - v τ.1.2 * u τ.1.1| ≤ _
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul ((PiLp.norm_apply_le u τ.1.2).trans hu)
      (PiLp.norm_apply_le v τ.1.1) (abs_nonneg _) zero_le_one
    have h2 := mul_le_mul (PiLp.norm_apply_le v τ.1.2)
      ((PiLp.norm_apply_le u τ.1.1).trans hu) (abs_nonneg _) (norm_nonneg _)
    simp only [Real.norm_eq_abs, one_mul, mul_one] at h1 h2
    linarith
  rw [PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ τ : Bg.RotPlane n, (2*‖v‖)^2 := by
      apply Finset.sum_le_sum
      intro τ _
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h τ) 2
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow,
        mul_pow (2 * Real.sqrt (Fintype.card (Bg.RotPlane n)) : ℝ),
        mul_pow (2 : ℝ), Real.sq_sqrt (Nat.cast_nonneg _)]
      ring

theorem rotationSite_continuous {n : ℕ} (u : Amb n) :
    Continuous (rotationSite u) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro τ
  exact (continuous_const.mul (PiLp.continuous_apply 2 _ _)).sub
    ((PiLp.continuous_apply 2 _ _).mul continuous_const)

theorem fieldRotation_site {n J : ℕ} (X : TorusChain) (k : Fin (J+1))
    (o : Lattice) (w : Lattice → ℝ) (u : Amb n) (q : X.LocHistory J n) (x : X.Grp k) :
    liftAtSite (X.fieldRotation k o w u q) x =
      X.fieldCoarseWeight k o w x • rotationSite u (q k x : Amb n) := by
  apply PiLp.ext
  intro τ
  simp [liftAtSite, TorusChain.fieldRotation, pointRotation, rotationSite]
  ring

/-- Rotation of an Lp field by a fixed unit-ball vector has a uniform Lp bound. -/
theorem rotationSite_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    {n : ℕ} (u : Amb n) (hu : ‖u‖ ≤ 1) (v : Ω → Amb n)
    (hv : MemLp v p μ) :
    MemLp (fun q => rotationSite u (v q)) p μ ∧
      lpNorm (fun q => rotationSite u (v q)) p μ ≤
        (2 * Real.sqrt (Fintype.card (Bg.RotPlane n))) * lpNorm v p μ := by
  let C := 2 * Real.sqrt (Fintype.card (Bg.RotPlane n))
  have hM := (rotationSite_continuous u).comp_aestronglyMeasurable hv.aestronglyMeasurable
  have h : ∀ q, ‖rotationSite u (v q)‖ ≤ C * ‖v q‖ := fun q =>
    rotationSite_norm u (v q) hu
  have hm := (hv.norm.const_mul C)
  refine ⟨hm.of_le hM (.of_forall fun q => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (by dsimp [C]; positivity)]
    exact h q
  have hb := lpNorm_mono_real hm h
  change lpNorm (fun q => rotationSite u (v q)) p μ ≤ _
  rw [show (fun q => C * ‖v q‖) = C • (fun q => ‖v q‖) from rfl,
    lpNorm_const_smul, lpNorm_norm hv.aestronglyMeasurable] at hb
  change _ ≤ ‖C‖ * lpNorm v p μ at hb
  rw [Real.norm_of_nonneg (by dsimp [C]; positivity)] at hb
  exact hb

/-- Squared counting norms of the weighted differences of two families of observed
rotations. The right side separates weight differences from spin differences. -/
theorem weighted_rotation_difference {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 ≤ p)
    {n : ℕ} (u : Amb n) (hu : ‖u‖ ≤ 1) (w v : I → ℝ)
    (q r : I → Ω → Amb n)
    (hq : ∀ i, MemLp (q i) (ENNReal.ofReal p) μ)
    (hr : ∀ i, MemLp (r i) (ENNReal.ofReal p) μ)
    (hunit : ∀ i x, ‖q i x‖ ≤ 1)
    (D : ℝ) (hD : 0 ≤ D)
    (hch : ∀ i, lpNorm (q i - r i) (ENNReal.ofReal p) μ ≤ D) :
    Bg.MixedNorm.squareNorm μ p
      (fun i x => v i • rotationSite u (q i x) - w i • rotationSite u (r i x)) ≤
      (2 * Real.sqrt (Fintype.card (Bg.RotPlane n))) *
      (Real.sqrt (∑ i, (v i-w i)^2) + D * Real.sqrt (∑ i, w i^2)) := by
  let C := 2 * Real.sqrt (Fintype.card (Bg.RotPlane n))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let F (i : I) (x : Ω) := (v i-w i) • rotationSite u (q i x)
  let G (i : I) (x : Ω) := w i • rotationSite u (q i x - r i x)
  have hF (i : I) : MemLp (F i) (ENNReal.ofReal p) μ :=
    ((rotationSite_moment u hu (q i) (hq i)).1).const_smul (v i-w i)
  have hG (i : I) : MemLp (G i) (ENNReal.ofReal p) μ :=
    ((rotationSite_moment u hu _ ((hq i).sub (hr i))).1).const_smul (w i)
  have he : (fun i x => v i • rotationSite u (q i x) - w i • rotationSite u (r i x)) =
      F + G := by
    funext i x
    simp [F,G,rotationSite_sub,sub_smul,smul_sub]
  rw [he]
  have htriangle := LiftPreliminary.squareNorm_add (Ω := Ω) (I := I)
    (E := EuclideanSpace ℝ (Bg.RotPlane n)) μ p hp F G hF hG
  refine htriangle.trans ?_
  have hbF (i : I) : lpNorm (F i) (ENNReal.ofReal p) μ ≤ C*|v i-w i| := by
    have hqnorm : lpNorm (q i) (ENNReal.ofReal p) μ ≤ 1 := by
      have h := lpNorm_mono_real (f := q i) (g := fun _ => (1 : ℝ))
        (memLp_const (μ := μ) (p := ENNReal.ofReal p) (1 : ℝ)) (hunit i)
      simpa [lpNorm_const, ENNReal.ofReal_ne_zero_iff.mpr (by linarith : 0 < p)] using h
    rw [show F i = (v i-w i) • (fun x => rotationSite u (q i x)) from rfl,
      lpNorm_const_smul]
    change ‖v i-w i‖ * lpNorm (fun x => rotationSite u (q i x)) (ENNReal.ofReal p) μ ≤ _
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |v i-w i| * (C * lpNorm (q i) (ENNReal.ofReal p) μ) :=
        mul_le_mul_of_nonneg_left (rotationSite_moment u hu (q i) (hq i)).2 (abs_nonneg _)
      _ ≤ _ := by
        rw [mul_comm C]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqnorm hC)
          (abs_nonneg _)).trans_eq (by ring)
  have hbG (i : I) : lpNorm (G i) (ENNReal.ofReal p) μ ≤ (C*D)*|w i| := by
    rw [show G i = w i • (fun x => rotationSite u ((q i-r i) x)) from rfl,
      lpNorm_const_smul]
    change ‖w i‖ * lpNorm (fun x => rotationSite u ((q i-r i) x)) (ENNReal.ofReal p) μ ≤ _
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |w i| * (C * lpNorm (q i-r i) (ENNReal.ofReal p) μ) :=
        mul_le_mul_of_nonneg_left (rotationSite_moment u hu _ ((hq i).sub (hr i))).2
          (abs_nonneg _)
      _ ≤ _ := by
        rw [mul_comm (C*D)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hch i) hC) (abs_nonneg _)
  have count {E : Type} [NormedAddCommGroup E] (H : I → Ω → E) (a : I → ℝ)
      (c : ℝ) (hc : 0 ≤ c) (h : ∀ i, lpNorm (H i) (ENNReal.ofReal p) μ ≤ c*|a i|) :
      Bg.MixedNorm.squareNorm μ p H ≤ c * Real.sqrt (∑ i, a i^2) := by
    unfold Bg.MixedNorm.squareNorm
    calc
      _ ≤ Real.sqrt (∑ i, (c*|a i|)^2) := Real.sqrt_le_sqrt
        (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ lpNorm_nonneg (h i) 2)
      _ = _ := by
        simp_rw [mul_pow, sq_abs]
        rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
  have h := add_le_add (count F (fun i => v i-w i) C hC hbF)
    (count G w (C*D) (mul_nonneg hC hD) hbG)
  exact h.trans_eq (by ring)

end SigmaModel.FieldLiftLocalAux
