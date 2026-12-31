module

public import KPZ.Statements.Sec08.Removal
public import KPZ.Proofs.Sec08.RemovalRatio.Interaction
import KPZ.Proofs.Foundations.Profile.Moments
import KPZ.Proofs.Foundations.FeynmanKac.Pathwise
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averaging over the newly revealed noise

The two-replica moment formula inserts the pair potential (Steps 1, 2 and 4 of the proof of
Lemma 8.5). It can then be enlarged to the full deterministic bands because the potential is
nonnegative.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Removal

/-- Average a product of the fresh weights while keeping both paths fixed. -/
public theorem ratio_pair_weight_mean {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) {J : Set ℝ}
    (hJ : MeasurableSet J) (hJf : volume J < ⊤) (X Y : Path) :
    (∫⁻ ω, ENNReal.ofReal (weight η d v ξ J X ω) *
      ENNReal.ofReal (weight η d v ξ J Y ω) ∂P) =
      ENNReal.ofReal (Real.exp (∫ t in J,
        periodize l (pairPotential η d v) ((X - Y) t))) := by
  let p : Fin 2 → Path := ![X, Y]
  have h := Foundations.moments η d v l hd hv hdl Ω P ξ hξ 2
    (fun _ => J) (fun _ => hJ) (fun _ => hJf) p
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, h0, h1, Finset.sum_singleton,
    Finset.sum_empty, Set.inter_self, add_zero, p, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hp (X : Path) (ω : Ω) : 0 ≤ weight η d v ξ J X ω := (Real.exp_pos _).le
  simp only [ContinuousMap.sub_apply]
  rw [← h.2, ofReal_integral_eq_lintegral_ofReal h.1
    (Eventually.of_forall fun ω => mul_nonneg (hp X ω) (hp Y ω))]
  exact lintegral_congr fun ω => by rw [ENNReal.ofReal_mul (hp X ω)]

/-- Enlarging the common active set to the two disjoint reveal bands gives a
product of the two interval interactions. -/
public theorem ratio_interaction_two_bands {w : Plane → ℝ}
    (hw : Continuous w) {K : ℝ} (hw0 : ∀ x, 0 ≤ w x) (hwK : ∀ x, w x ≤ K)
    {A : Set ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hsub : A ⊆ Set.Ioc a b ∪ Set.Ioc c d) (X : Path) :
    ENNReal.ofReal (Real.exp (∫ t in A, w (X t))) ≤
      interaction w a b X * interaction w c d X := by
  have hm : Measurable (fun t => w (X t)) := (hw.comp X.continuous).measurable
  have hi (s t : ℝ) : IntervalIntegrable (fun u => w (X u)) volume s t :=
    Foundations.FeynmanKac.intervalIntegrable_of_bound hm
      (fun u => abs_of_nonneg (hw0 _) ▸ hwK _) s t
  have hdis : Disjoint (Set.Ioc a b) (Set.Ioc c d) :=
    Set.disjoint_left.2 fun u hu hu' => hu'.1.not_ge (hu.2.trans hbc)
  have hmono : (∫ t in A, w (X t)) ≤ ∫ t in Set.Ioc a b ∪ Set.Ioc c d, w (X t) := by
    exact setIntegral_mono_set (hi a b |>.1.union (hi c d).1)
      (Eventually.of_forall fun t => hw0 _) (Eventually.of_forall fun t ht => hsub ht)
  rw [setIntegral_union hdis measurableSet_Ioc (hi a b).1 (hi c d).1,
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hcd] at hmono
  unfold interaction
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hmono)

end KPZ.Removal
