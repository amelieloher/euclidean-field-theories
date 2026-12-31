module

public import KPZ.Proofs.Foundations.Flow.Value.MildReadout
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Insertion of the torus potential

The internal pair potential and the convolution with one further endpoint
are the first two spatial insertions in the proof of Lemma 5.2.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.Value

variable {n : ℕ} {l : ℝ≥0∞}
variable {η : Mollifier} {d v : ℝ} {Ω : Type} [MeasurableSpace Ω]
variable {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}

@[expose] def internalPairs (w : Plane → ℝ) (Z : Fin n → Plane) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, w (Z i - Z j)

@[expose] def externalPairs (w : Plane → ℝ) (z : Plane) (Z : Fin n → Plane) : ℝ :=
  ∑ i, w (Z i - z)

theorem measurable_internalPairs {w : Plane → ℝ} (hw : Measurable w) :
    Measurable (internalPairs (n := n) w) :=
  Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ =>
      hw.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))

theorem measurable_externalPairs {w : Plane → ℝ} (hw : Measurable w) :
    Measurable (fun p : (Fin n → Plane) × Plane => externalPairs w p.2 p.1) :=
  Finset.measurable_sum _ fun i _ =>
    hw.comp (((measurable_pi_apply i).comp measurable_fst).sub measurable_snd)

theorem internalPairs_nonneg {w : Plane → ℝ} (hw : ∀ z, 0 ≤ w z) (Z : Fin n → Plane) :
    0 ≤ internalPairs w Z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hw _

theorem internalPairs_bound {w : Plane → ℝ} {C : ℝ}
    (hw : ∀ z, 0 ≤ w z ∧ w z ≤ C) (Z : Fin n → Plane) :
    |internalPairs w Z| ≤ n * (n * C) := by
  have hC := (hw 0).1.trans (hw 0).2
  rw [abs_of_nonneg (internalPairs_nonneg (fun z => (hw z).1) Z)]
  calc
    _ ≤ ∑ _ : Fin n, n * C := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ ∑ _j ∈ Finset.Ioi i, C := Finset.sum_le_sum fun _ _ => (hw _).2
        _ = (Finset.Ioi i).card * C := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_univ (Finset.Ioi i)).trans_eq (Fintype.card_fin n)) hC
    _ = _ := by simp

theorem externalPairs_nonneg {w : Plane → ℝ} (hw : ∀ z, 0 ≤ w z) (z : Plane) (Z : Fin n → Plane) :
    0 ≤ externalPairs w z Z := Finset.sum_nonneg fun _ _ => hw _

theorem externalPairs_bound {w : Plane → ℝ} {C : ℝ} (hw : ∀ z, 0 ≤ w z ∧ w z ≤ C)
    (z : Plane) (Z : Fin n → Plane) : |externalPairs w z Z| ≤ n * C := by
  rw [abs_of_nonneg (externalPairs_nonneg (fun z => (hw z).1) z Z)]
  exact (Finset.sum_le_sum fun _ _ => (hw _).2).trans_eq (by simp)

theorem internalPairs_periodic (f : Plane → ℝ) :
    IsPeriodicTest l (internalPairs (n := n) (periodize l f)) := by
  intro β hb Z
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.add_apply, show Z i + β i - (Z j + β j) = (Z i - Z j + β i) + (-β j) by abel,
    WeightAux.periodize_add_lattice l f _ (WeightAux.neg_mem_lattice (hb j)),
    WeightAux.periodize_add_lattice l f _ (hb i)]

theorem externalPairs_periodic (f : Plane → ℝ) (z : Plane) :
    IsPeriodicTest l (externalPairs (n := n) (periodize l f) z) := by
  intro β hb Z
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, show Z i + β i - z = (Z i - z) + β i by abel,
    WeightAux.periodize_add_lattice l f _ (hb i)]

omit [MeasurableSpace Ω] in
theorem crossAt_readout {t : ℝ} {ω : Ω} {μ : Measure Path} [IsFiniteMeasure μ]
    {m : Measure Plane} [IsProbabilityMeasure m] {c : ℝ} (hc : 0 ≤ c)
    (hmap : (weightedPathMeasure μ t ω η d v ξ).map (fun X => X t) = ENNReal.ofReal c • m)
    (hW : Measurable (fun X => weight η d v ξ (Icc 0 t) X ω))
    {F : (Fin n → Path) → ℝ} {g : (Fin n → Plane) → ℝ}
    (hg : Measurable g) {B C : ℝ} (hB : ∀ Z, |g Z| ≤ B)
    (hw : Measurable (torusPotential η d v l))
    (hC : ∀ z, 0 ≤ torusPotential η d v l z ∧ torusPotential η d v l z ≤ C)
    (hread : ∀ z, testAt η d v ξ t (Measure.pi fun _ : Fin n => μ)
      (fun X => externalPairs (torusPotential η d v l) z (evalPositions t X) * F X) ω =
        c^n * ∫ Z, externalPairs (torusPotential η d v l) z Z * g Z
          ∂Measure.pi (fun _ : Fin n => m)) :
    crossAt η d v ξ t (Measure.pi fun _ : Fin n => μ) μ F ω =
      c^(n+1) * ∫ Z, (∑ i, ∫ z, torusPotential η d v l (Z i - z) ∂m) * g Z
        ∂Measure.pi (fun _ : Fin n => m) := by
  let w := torusPotential η d v l
  let p := Measure.pi fun _ : Fin n => m
  have hMe : Measurable (fun z => ∫ Z, externalPairs w z Z * g Z ∂p) := by
    have hh : Measurable (fun q : Plane × (Fin n → Plane) =>
        externalPairs w q.1 q.2 * g q.2) :=
      ((measurable_externalPairs hw).comp measurable_swap).mul (hg.comp measurable_snd)
    exact (hh.stronglyMeasurable.integral_prod_right' (ν := p)).measurable
  have hW0 (X : Path) : 0 ≤ weight η d v ξ (Icc 0 t) X ω := Real.exp_nonneg _
  have hF : Measurable (fun p : Plane × (Fin n → Plane) => externalPairs w p.1 p.2 * g p.2) :=
    ((measurable_externalPairs hw).comp measurable_swap).mul (hg.comp measurable_snd)
  have hFi : Integrable (fun p : Plane × (Fin n → Plane) => externalPairs w p.1 p.2 * g p.2)
      (m.prod p) := by
    apply Integrable.of_bound hF.aestronglyMeasurable (n * C * B)
    exact ae_of_all _ fun q => by
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (externalPairs_bound hC _ _) (hB _) (abs_nonneg _)
        ((abs_nonneg _).trans (externalPairs_bound hC q.1 q.2))
  have hrewrite (X : Path) :
      testAt η d v ξ t (Measure.pi fun _ : Fin n => μ)
        (fun Y => (∑ i, w (Y i t - X t)) * F Y) ω =
          c^n * ∫ Z, externalPairs w (X t) Z * g Z ∂p := hread (X t)
  change (∫ X, testAt η d v ξ t (Measure.pi fun _ : Fin n => μ)
    (fun Y => (∑ i, w (Y i t - X t)) * F Y) ω * weight η d v ξ (Icc 0 t) X ω ∂μ) = _
  simp_rw [hrewrite]
  rw [endpointIntegral hW hW0 hc hmap
    (f := fun z => c^n * ∫ Z, externalPairs w z Z * g Z ∂p) (hMe.const_mul _),
    integral_const_mul, ← mul_assoc, ← pow_succ']
  congr 1
  rw [integral_integral_swap hFi]
  apply integral_congr_ae
  exact ae_of_all _ fun Z => by
    dsimp only
    rw [integral_mul_const]
    unfold externalPairs
    rw [integral_finsetSum]
    intro i _
    apply Integrable.of_bound (hw.comp (measurable_const.sub measurable_id)).aestronglyMeasurable C
    exact ae_of_all _ fun z => by
      change ‖torusPotential η d v l (Z i - z)‖ ≤ C
      rw [Real.norm_of_nonneg (hC (Z i - z)).1]
      exact (hC _).2

end KPZ.Foundations.Value
