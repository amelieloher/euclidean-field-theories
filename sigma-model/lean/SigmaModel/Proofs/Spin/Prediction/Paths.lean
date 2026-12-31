module

public import SigmaModel.Proofs.Spin.Prediction.MomentBounds
public import SigmaModel.Proofs.Spin.Linear.Window
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Spatial paths for moments
L3404 and L3535. Nearest-neighbour Lp chord bounds extend linearly with
the lattice distance, even after projection onto a period.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open MeasureTheory
open scoped ENNReal NNReal

private theorem lp_dist_triangle {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (p : ℝ≥0) (hp : 1 ≤ p)
    (F G H : Ω → E) (_hF : StronglyMeasurable F) (_hG : StronglyMeasurable G)
    (_hH : StronglyMeasurable H) :
    eLpNorm (F-H) (p : ℝ≥0∞) μ ≤ eLpNorm (F-G) (p : ℝ≥0∞) μ +
      eLpNorm (G-H) (p : ℝ≥0∞) μ := by
  rw [show F-H = (F-G)+(G-H) by abel]
  exact eLpNorm_add_le (by exact_mod_cast hp : (1 : ℝ≥0∞) ≤ p)

private theorem line_moment {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (p : ℝ≥0) (hp : 1 ≤ p) (f : ℤ → Ω → E)
    (hf : ∀ x, StronglyMeasurable (f x)) (D : ℝ) (hD : 0 ≤ D)
    (hedge : ∀ x, eLpNorm (f (x+1)-f x) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal D) (x y : ℤ) :
    eLpNorm (f y-f x) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (D * |(y:ℝ)-x|) := by
  have forward (x y : ℤ) (hxy : x ≤ y) :
      eLpNorm (f y-f x) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (D*((y:ℝ)-x)) := by
    induction y, hxy using Int.leInduction with
    | base => simp
    | succ z hz ih =>
      refine (lp_dist_triangle μ p hp (f (z+1)) (f z) (f x) (hf _) (hf _) (hf _)).trans
        ((add_le_add (hedge z) ih).trans ?_)
      rw [← ENNReal.ofReal_add hD (mul_nonneg hD (by exact_mod_cast sub_nonneg.mpr hz))]
      apply ENNReal.ofReal_le_ofReal
      push_cast
      ring_nf
      exact le_rfl
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (by exact_mod_cast sub_nonneg.mpr h)]
    exact forward x y h
  · rw [abs_of_nonpos (by exact_mod_cast sub_nonpos.mpr h), neg_sub]
    rw [show f y-f x = -(f x-f y) by abel, eLpNorm_neg]
    exact forward y x h

theorem spatial_path_moment {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) (p : ℝ≥0) (hp : 1 ≤ p) (f : Lattice → Ω → E)
    (hf : ∀ x, StronglyMeasurable (f x)) (D : ℝ) (hD : 0 ≤ D)
    (he : ∀ x d, eLpNorm (f (x+unitStep d)-f x) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal D)
    (x y : Lattice) :
    eLpNorm (f y-f x) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (2*D*euclNorm (y-x)) := by
  classical
  have hc (x : Lattice) (d : Fin 2) (v : ℤ) :
      eLpNorm (f (Function.update x d v)-f x) (p : ℝ≥0∞) μ ≤
        ENNReal.ofReal (D*|(v:ℝ)-x d|) := by
    let F := fun a => f (Function.update x d a)
    have hstep (a : ℤ) :
        Function.update x d (a+1) = Function.update x d a + unitStep d := by
      funext j
      by_cases hj : j = d
      · subst j; simp [unitStep]
      · simp [unitStep, hj]
    have h := line_moment μ p hp F (fun _ => hf _) D hD
      (fun a => by simpa only [F,hstep] using he (Function.update x d a) d) (x d) v
    simpa [F, Function.update_eq_self] using h
  let z := Function.update x 0 (y 0)
  have hz : Function.update z 1 (y 1) = y := by funext j; fin_cases j <;> simp [z]
  have H₁ := hc x 0 (y 0)
  have H₂ := hc z 1 (y 1)
  rw [hz] at H₂
  have hh (d : Fin 2) : |(y d:ℝ)-x d| ≤ euclNorm (y-x) := by
    simpa only [Pi.sub_apply, Int.cast_sub] using ObsTorus.coord_abs_le (y-x) d
  have h₂ : |(y 1 : ℝ)-z 1| ≤ euclNorm (y-x) := by simpa [z] using hh 1
  refine (lp_dist_triangle μ p hp (f y) (f z) (f x) (hf _) (hf _) (hf _)).trans
    ((add_le_add H₂ H₁).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by
    have h₀ := mul_le_mul_of_nonneg_left (hh 0) hD
    have h₁ := mul_le_mul_of_nonneg_left h₂ hD
    linarith only [h₀,h₁])

end SigmaModel.SpinPredictionBounds

