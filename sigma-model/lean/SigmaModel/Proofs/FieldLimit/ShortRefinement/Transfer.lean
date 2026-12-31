module

public import SigmaModel.Proofs.Mass.LocalDirection.Read
public import SigmaModel.Proofs.Mob.Telescope.Offsets
public import SigmaModel.Proofs.Mob.Nested.CellSums
public import SigmaModel.Proofs.Mob.MeanCloseness.Norms
public import SigmaModel.Proofs.Mob.TrialGradient.Direction
public import SigmaModel.Statements.FieldLimit.Scale
public import SigmaModel.Proofs.Mass.LocalDirection.Estimates

/-! FieldShortRefinement, L8116–L8125 and L8131.
Transfer of individual errors and ancestor averages as tests on lifted cells. -/

public section

namespace SigmaModel.FieldShortRefinementAux

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The normalized mean on an embedded cell equals the mean on its offsets. -/
theorem mean_on_offsets {R s n : ℕ} (a : Site R R) (hs : s ≤ R)
    (Z : ℝ) (q : Config (Site R R) n) :
    mobMean Z (square a s) q = mobMean Z Finset.univ (mobCellSpins (s := s) a q) := by
  unfold mobMean
  rw [CostTuples.square_card a hs, MobNested.square_sum a (Or.inr hs) (Or.inr hs)]
  simp [mobCellSpins, Fintype.card_prod, Fintype.card_fin, pow_two]

/-- Transfer a vector test of a lifted cell using the scalar norm test. -/
theorem vector_transfer {R P s n : ℕ} [NeZero R] [NeZero P] {β p K D : ℝ}
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (hK : 0 ≤ K)
    (transfer : ∀ (a : Site 0 0) (F : Config (square a s) n → ℝ), Measurable F →
      eLpNorm (massRead (t := R) (w := R) Subtype.val F) (ENNReal.ofReal p)
        (torusLaw β R R n) ≤ ENNReal.ofReal K *
      eLpNorm (massRead (t := P) (w := P) Subtype.val F) (ENNReal.ofReal (4 * p))
        (torusLaw β P P n))
    (F : Config (MobOffset s) n → E) (hF : Measurable F)
    (hm : ∀ a : Site P P, eLpNorm (fun q => F (mobCellSpins a q))
      (ENNReal.ofReal (4 * p)) (torusLaw β P P n) ≤ ENNReal.ofReal D)
    (o : Site R R) :
    eLpNorm (fun q => F (mobCellSpins o q)) (ENNReal.ofReal p)
      (torusLaw β R R n) ≤ ENNReal.ofReal (K * D) := by
  have h := MassLocalDirection.cell_transfer transfer (fun q => ‖F q‖) hF.norm o
  have hmeas {T : ℕ} (a : Site T T) :
      Measurable (fun q => F (mobCellSpins a q)) :=
    hF.comp (MassLocalDirection.continuous_cell a).measurable
  rw [eLpNorm_norm _ (hmeas o).aestronglyMeasurable,
    eLpNorm_norm _ (hmeas ((o.1.val : ZMod P), (o.2.val : ZMod P))).aestronglyMeasurable] at h
  rw [ENNReal.ofReal_mul hK]
  refine h.trans ?_
  gcongr
  exact hm _

/-- The average of offset tests over the child cells of one lifted cell. -/
def averageTest {s d n : ℕ} [NeZero (s * d)]
    {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (F : Config (MobOffset s) n → E) (q : Config (MobOffset (s*d)) n) : E :=
  ((d : ℝ) ^ 2)⁻¹ • ∑ u : MobOffset d, F (fun x => q (mobChild u x))

theorem averageTest_read {R s d n : ℕ} [NeZero s] [NeZero d] [NeZero (s*d)]
    {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (F : Config (MobOffset s) n → E) (o : Site R R) (q : Config (Site R R) n) :
    averageTest (d := d) F (mobCellSpins o q) =
      mobAverage o s d (fun a => F (mobCellSpins a q)) := by
  unfold averageTest mobAverage
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  funext x
  exact MobTelescope.child_cell rfl o q u x

theorem averageTest_measurable {s d n : ℕ} [NeZero (s*d)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {F : Config (MobOffset s) n → E} (hF : Measurable F) :
    Measurable (averageTest (d := d) F) := by
  unfold averageTest
  exact measurable_const.smul
    (Finset.measurable_sum _ fun u _ => hF.comp
      (Measurable.of_eval fun _ => measurable_pi_apply _))

/-- The child average of functions with the same Lp budget has that budget. -/
theorem average_moment {Ω : Type*} [MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω}
    {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 ≤ p) (F : MobOffset d → Ω → E)
    {C : ℝ} (hm : ∀ x, eLpNorm (F x) p μ ≤ ENNReal.ofReal C) :
    eLpNorm (fun q => ((d : ℝ) ^ 2)⁻¹ • ∑ x, F x q) p μ ≤ ENNReal.ofReal C := by
  change eLpNorm (((d : ℝ) ^ 2)⁻¹ • (fun q => ∑ x, F x q)) p μ ≤ _
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg (by positivity)]
  have hsum : eLpNorm (fun q => ∑ x, F x q) p μ ≤
      ∑ _ : MobOffset d, ENNReal.ofReal C := by
    have h := eLpNorm_sum_le (μ := μ) (s := Finset.univ) (f := F) hp
    rw [show (∑ x, F x) = fun q => ∑ x, F x q by funext q; simp] at h
    exact h.trans (Finset.sum_le_sum fun x _ => hm x)
  calc
    _ ≤ ENNReal.ofReal (((d : ℝ) ^ 2)⁻¹) * ∑ _ : MobOffset d, ENNReal.ofReal C := by
      gcongr
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      rw [← pow_two, ← ENNReal.ofReal_natCast (n := d), ← ENNReal.ofReal_pow (by positivity),
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity)]
      simp

/-- The cell error in L8118 as a test of the microscopic offsets alone. -/
@[expose] def errorTest {s n : ℕ} (Z α : ℝ) (y : (MobOffset s → Amb n) → Amb n)
    (q : Config (MobOffset s) n) : Amb n :=
  mobMean Z Finset.univ q - α⁻¹ • y (ambient q)

theorem errorTest_measurable {s n : ℕ} (Z α : ℝ) {y : (MobOffset s → Amb n) → Amb n}
    (hy : Continuous y) : Measurable (errorTest Z α y) := by
  unfold errorTest
  exact (MobMeanProof.measurable_mobMean _ _).sub
    ((MassLocalDirection.continuous_direction hy).const_smul α⁻¹).measurable

/-- The cell error has bounded moments from the mean-length estimate. -/
theorem error_moment {R s n : ℕ} [NeZero R] (hn : 3 ≤ n)
    {β p Z α C : ℝ} (hp : 1 ≤ p) (hs : s ≤ R) (hα : 1 / 2 ≤ α)
    (hC : 0 ≤ C) {y : (MobOffset s → Amb n) → Amb n} (hy : Continuous y)
    (hy₀ : ∀ q : Config (MobOffset s) n, ‖y (ambient q)‖ ≤ 1)
    (hm : ∀ a : Site R R, eLpNorm (fun q =>
        mobMean Z (square a s) q - meanDir q (square a s))
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal C)
    (a : Site R R) :
    eLpNorm (fun q => errorTest Z α y (mobCellSpins a q))
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (C + 3) := by
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  let X (q : Config (Site R R) n) := mobMean Z (square a s) q
  let U (q : Config (Site R R) n) := meanDir q (square a s)
  let Y (q : Config (Site R R) n) := y (ambient (mobCellSpins a q))
  have hU : eLpNorm U (ENNReal.ofReal p) μ ≤ 1 := by
    have h := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p)
      (MassLocalDirection.measurable_mean (square a s)).aestronglyMeasurable
      (ae_of_all μ fun q => MobTrialGradientProof.meanDir_norm_le q (square a s))
    simpa using h
  have hY : eLpNorm Y (ENNReal.ofReal p) μ ≤ 1 := by
    have h := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p)
      ((MassLocalDirection.continuous_direction hy).comp
        (MassLocalDirection.continuous_cell a)).aestronglyMeasurable
      (ae_of_all μ fun q => hy₀ (mobCellSpins a q))
    change eLpNorm Y _ μ ≤ _ at h
    simpa using h
  have hα' : 0 < α := by linarith
  have hαinv : α⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ hα').mpr
    linarith
  have hX : eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C + 1 := by
    rw [show X = (X - U) + U by abel]
    exact (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans (add_le_add (hm a) hU)
  have hYn : eLpNorm (- α⁻¹ • Y) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal 2 := by
    rw [neg_smul, eLpNorm_neg, eLpNorm_const_smul, Real.enorm_of_nonneg (by positivity)]
    calc
      _ ≤ ENNReal.ofReal α⁻¹ * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; exact ENNReal.ofReal_le_ofReal hαinv
  have he : (fun q => errorTest Z α y (mobCellSpins a q)) = X + (- α⁻¹ • Y) := by
    funext q
    rw [errorTest, ← mean_on_offsets a hs]
    simp [X, Y, sub_eq_add_neg, neg_smul]
  rw [he]
  refine (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
  refine (add_le_add hX hYn).trans ?_
  rw [add_assoc, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add hC (by norm_num)]
  norm_num

/-- In an ancestor average the radial correction cancels the mean error;
the remaining direction error costs its high-accuracy bound. -/
theorem error_average_moment {R s d n : ℕ} [NeZero R] {β p Z α C D : ℝ}
    (hp : 1 ≤ p) (hs : s ≤ R) (hd : 0 < d) (hα : 1 / 2 ≤ α)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    {y : (MobOffset s → Amb n) → Amb n}
    (hc : ∀ a : Site R R, eLpNorm (fun q => y (ambient (mobCellSpins a q)) -
        meanDir q (square a s)) (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal C)
    (hr : ∀ a : Site R R, eLpNorm (fun q => mobAverage a s d (fun a' =>
        meanDir q (square a' s) - α • mobMean Z (square a' s) q))
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal D)
    (a : Site R R) :
    eLpNorm (fun q => mobAverage a s d (fun a' => errorTest Z α y (mobCellSpins a' q)))
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (2 * (C + D)) := by
  let F (q : Config (Site R R) n) := mobAverage a s d (fun a' =>
    y (ambient (mobCellSpins a' q)) - meanDir q (square a' s))
  let H (q : Config (Site R R) n) := mobAverage a s d (fun a' =>
    meanDir q (square a' s) - α • mobMean Z (square a' s) q)
  have hF : eLpNorm F (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal C :=
    average_moment hd (ENNReal.one_le_ofReal.mpr hp) _ (fun x => hc _)
  have hH := hr a
  have hα' : 0 < α := by linarith
  have hinv : α⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ hα').mpr
    linarith
  have he : (fun q => mobAverage a s d (fun a' =>
      errorTest Z α y (mobCellSpins a' q))) = -(α⁻¹ • (F + H)) := by
    funext q
    simp only [F, H, mobAverage, Pi.neg_apply, Pi.smul_apply, Pi.add_apply,
      ← smul_add, ← Finset.sum_add_distrib, ← smul_neg]
    rw [smul_comm α⁻¹, ← Finset.sum_neg_distrib]
    simp only [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    rw [errorTest, ← mean_on_offsets _ hs]
    rw [show ∀ (x u v : Amb n), x - u + (u - v) = x - v by
      intro x u v; abel]
    rw [neg_sub, smul_sub, smul_smul, inv_mul_cancel₀ hα'.ne', one_smul]
  rw [he, eLpNorm_neg, eLpNorm_const_smul, Real.enorm_of_nonneg (by positivity)]
  calc
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal C + ENNReal.ofReal D) := by
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hinv)
        ((eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)).trans (add_le_add hF hH))
    _ = _ := by rw [← ENNReal.ofReal_add hC hD, ← ENNReal.ofReal_mul (by norm_num)]

end
end SigmaModel.FieldShortRefinementAux
