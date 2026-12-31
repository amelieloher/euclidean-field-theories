module

public import SigmaModel.Proofs.Spin.Prediction.Paths

/-! Passing a nearest-neighbour moment bound to lower-order path moments,
as used for FieldKineticScore at L8038–L8044. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.FieldKinetic

/-- A fixed higher moment of each bond supplies lower moments of arbitrary
lattice chords, with a cost linear in displacement. -/
theorem path_moment_of_higher {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ≥0) (hp : 1 ≤ p)
    (q : ℝ≥0∞) (hpq : (p : ℝ≥0∞) ≤ q) (f : Lattice → Ω → E)
    (hf : ∀ x, StronglyMeasurable (f x)) {D : ℝ} (hD : 0 ≤ D)
    (he : ∀ x d, eLpNorm (f (x + unitStep d) - f x) q μ ≤ ENNReal.ofReal D)
    (x y : Lattice) :
    eLpNorm (f y - f x) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (2 * D * euclNorm (y-x)) :=
  SpinPredictionBounds.spatial_path_moment μ p hp f hf D hD
    (fun x d => (eLpNorm_le_eLpNorm_of_exponent_le hpq).trans (he x d)) x y

/-- Periodic spin readings of a lattice displacement satisfy the same lower
moment estimate, including periods shorter than the displacement. -/
theorem projected_chord_moment {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (μ : Measure (Config G n)) [IsProbabilityMeasure μ]
    (p : ℝ≥0) (hp : 1 ≤ p) (q : ℝ≥0∞) (hpq : (p : ℝ≥0∞) ≤ q)
    {D g : ℝ} (hD : 0 ≤ D) (hg : 0 ≤ g)
    (he : ∀ y d, eLpNorm (fun v : Config G n =>
      (v (T.proj (y + unitStep d)) : Amb n) - v (T.proj y)) q μ ≤ ENNReal.ofReal (D*g))
    (y z : Lattice) :
    eLpNorm (fun v : Config G n => (v (T.proj (y + z)) : Amb n) - v (T.proj y))
      (p : ℝ≥0∞) μ ≤ ENNReal.ofReal (2*D*euclNorm z*g) := by
  let f (y : Lattice) (v : Config G n) : Amb n := v (T.proj y)
  have hf (y : Lattice) : StronglyMeasurable (f y) := by
    exact (by dsimp [f]; fun_prop : Continuous (f y)).stronglyMeasurable
  have h := path_moment_of_higher μ p hp q hpq f hf (mul_nonneg hD hg) he y (y+z)
  refine h.trans_eq ?_
  rw [add_sub_cancel_left]
  congr 1
  ring

/-- All positive integer multiples of a desired moment up to a fixed order
are controlled by one higher bond moment. -/
theorem projected_chord_moments {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (μ : Measure (Config G n)) [IsProbabilityMeasure μ]
    (p : ℝ≥0) (hp : 1 ≤ p) (q : ℝ) (N : ℕ) (hpq : (N : ℝ) * p ≤ q)
    {D g : ℝ} (hD : 0 ≤ D) (hg : 0 ≤ g)
    (he : ∀ y d, eLpNorm (fun v : Config G n =>
      (v (T.proj (y + unitStep d)) : Amb n) - v (T.proj y)) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (D*g)) :
    ∀ (y z : Lattice) (m : ℕ), 1 ≤ m → m ≤ N →
      eLpNorm (fun v : Config G n => (v (T.proj (y + z)) : Amb n) - v (T.proj y))
        ((m*p : ℝ≥0) : ℝ≥0∞) μ ≤ ENNReal.ofReal (2*D*euclNorm z*g) := by
  intro y z m hm₁ hmN
  have hle : ((m*p : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hmN) p.coe_nonneg).trans hpq
  have hmP : 1 ≤ m*p := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm₁) hp
  exact projected_chord_moment T μ (m*p) hmP _ hle hD hg he y z

end SigmaModel.FieldKinetic
