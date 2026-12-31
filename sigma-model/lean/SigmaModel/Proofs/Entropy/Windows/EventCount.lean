module

public import SigmaModel.Statements.Entropy.Windows
public import SigmaModel.Proofs.Entropy.KL.Variational
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# EntropyEventCount (P2:L5565–5573).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

private theorem eventCount_of_variational.{u, v} (hV : EntropyVariational.Stmt.{u}) :
    EntropyEventCount.Stmt.{u, v} := by
  classical
  intro X I _ _ μ ν _ _ A p hp0 hp1 hA hKL hJ
  let f : X → ℝ := fun x => ∑ i, (A i).indicator (fun _ => (1:ℝ)) x
  have hfm : Measurable f := Finset.measurable_sum _ fun i _ => measurable_const.indicator (hA i)
  have hfb : ∀ x, |f x| ≤ Fintype.card I := by
    intro x
    have h0 : 0 ≤ f x := Finset.sum_nonneg fun i _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) x
    rw [abs_of_nonneg h0]
    calc f x ≤ ∑ _i : I, (1:ℝ) :=
      Finset.sum_le_sum fun i _ => Set.indicator_le_self' (fun _ _ => zero_le_one) x
      _ = _ := by simp
  have h := hV X μ ν hKL f _ hfm hfb
  have h1 : ∫ x, f x ∂μ = ∑ i, μ.real (A i) := by
    rw [integral_finsetSum _ fun i _ => (integrable_const (1:ℝ)).indicator (hA i)]
    simp [hA]
  have h2 : ∀ x, Real.exp (f x) =
      ∏ i, (1 + (Real.exp 1 - 1) * (A i).indicator (fun _ => (1:ℝ)) x) := by
    intro x
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hx : x ∈ A i <;> simp [hx]
  have h3 : ∫ x, Real.exp (f x) ∂ν =
      ∑ J : Finset I, (Real.exp 1 - 1) ^ J.card * ν.real (⋂ i ∈ J, A i) := by
    have : ∀ x, Real.exp (f x) = ∑ J : Finset I, (Real.exp 1 - 1) ^ J.card *
        (⋂ i ∈ J, A i).indicator (fun _ => (1:ℝ)) x := by
      intro x
      rw [h2, Finset.prod_one_add]
      refine Finset.sum_congr (by ext; simp) fun J _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      congr 1
      by_cases hx : ∀ i ∈ J, x ∈ A i
      · rw [Finset.prod_eq_one fun i hi => by simp [hx i hi]]
        rw [Set.indicator_of_mem]
        simpa using hx
      · push Not at hx
        obtain ⟨i, hi, hxi⟩ := hx
        rw [Finset.prod_eq_zero hi (by simp [hxi])]
        rw [Set.indicator_of_notMem]; simp; exact ⟨i, hi, hxi⟩
    simp_rw [this]
    have hm : ∀ J : Finset I, MeasurableSet (⋂ i ∈ J, A i) := fun J =>
      Finset.measurableSet_biInter J fun i _ => hA i
    rw [integral_finsetSum _ fun J _ => ((integrable_const (1:ℝ)).indicator (hm J)).const_mul _]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [integral_const_mul]; congr 1; exact integral_indicator_one (μ := ν) (hm J)
  have he : 0 ≤ Real.exp 1 - 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
  have h4 : ∫ x, Real.exp (f x) ∂ν ≤ (1 + (Real.exp 1 - 1) * p) ^ Fintype.card I := by
    rw [h3]
    calc _ ≤ ∑ J : Finset I, ((Real.exp 1 - 1) * p) ^ J.card := by
          refine Finset.sum_le_sum fun J _ => ?_
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hJ J) (pow_nonneg he _)
      _ = _ := by
          have := Finset.prod_one_add (s := (Finset.univ : Finset I))
            (f := fun _ => (Real.exp 1 - 1) * p)
          simp only [Finset.prod_const, Finset.card_univ, Finset.powerset_univ] at this
          exact this.symm
  have hpos : 0 < ∫ x, Real.exp (f x) ∂ν := by
    refine lt_of_lt_of_le zero_lt_one ?_
    have hi : Integrable (fun x => Real.exp (f x)) ν :=
      Integrable.of_bound (Real.measurable_exp.comp hfm).aestronglyMeasurable
        (Real.exp (Fintype.card I))
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.2 ((le_abs_self _).trans (hfb x)))
    calc (1:ℝ) = ∫ _x, (1:ℝ) ∂ν := by simp
      _ ≤ _ := integral_mono (integrable_const _) hi fun x => Real.one_le_exp
          (Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
  have h5 : Real.log (∫ x, Real.exp (f x) ∂ν) ≤ Fintype.card I * ((Real.exp 1 - 1) * p) := by
    refine (Real.log_le_log hpos h4).trans ?_
    rw [Real.log_pow]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + (Real.exp 1 - 1) * p by positivity)
    linarith
  rw [h1] at h
  calc _ ≤ _ := h
    _ ≤ _ := by linarith

theorem EntropyEventCount.proof : EntropyEventCount.Stmt :=
  eventCount_of_variational EntropyVariational.proof

end SigmaModel
