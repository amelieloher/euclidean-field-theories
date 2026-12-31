module

public import Phi44Eps.Defs.Lattice
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-!
# Lipschitz test functions of finitely many spins and observations

Paper `paper/phi44eps.tex`, line 3001: "Let `F` be a bounded Lipschitz function of finitely many spins". A test function `Ψ(φ, z)` depends on finitely many spins `φ(x)` and on finitely many
observations `z_t`; it has values in `[0,1]` and is Lipschitz. Two finite laws of pairs `(φ, z)` with the same integrals of all test functions are equal (`ext_of_tests`).
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace Phi44Eps.Proofs.LatticeChain

variable {T : Type}

/-- `Ψ` is a Lipschitz function of the spins in `s` and of the observations in `I`, with values in `[0,1]`. -/
structure IsTest (s : Finset Site) (I : Finset T) (L : ℝ) (Ψ : Field × (T → ℝ) → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ Ψ p
  le_one : ∀ p, Ψ p ≤ 1
  lip : ∀ p q, |Ψ p - Ψ q| ≤ L * (∑ x ∈ s, |p.1 x - q.1 x| + ∑ t ∈ I, |p.2 t - q.2 t|)

theorem IsTest.continuous {s : Finset Site} {I : Finset T} {L : ℝ} {Ψ : Field × (T → ℝ) → ℝ} (h : IsTest s I L Ψ) : Continuous Ψ := by
  refine continuous_iff_continuousAt.2 fun q => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => h.lip p q) ?_
  have hc : Continuous fun p : Field × (T → ℝ) => L * (∑ x ∈ s, |p.1 x - q.1 x| + ∑ t ∈ I, |p.2 t - q.2 t|) := by fun_prop
  simpa using hc.tendsto q

/-- A test function depends on finitely many coordinates, so it is measurable for the product σ-algebra, also if `T` is uncountable. -/
theorem IsTest.measurable {s : Finset Site} {I : Finset T} {L : ℝ} {Ψ : Field × (T → ℝ) → ℝ} (h : IsTest s I L Ψ) : Measurable Ψ := by
  classical
  let e : Field × (I → ℝ) → Field × (T → ℝ) := fun p => (p.1, fun t => if ht : t ∈ I then p.2 ⟨t, ht⟩ else 0)
  have he : Continuous e := by
    refine continuous_fst.prodMk (continuous_pi fun t => ?_)
    by_cases ht : t ∈ I
    · simp only [ht, dite_true]
      fun_prop
    · simp only [ht, dite_false]
      exact continuous_const
  have h1 : Ψ = (Ψ ∘ e) ∘ fun p : Field × (T → ℝ) => (p.1, I.restrict p.2) := by
    funext p
    refine sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm ((h.lip _ _).trans_eq ?_) (abs_nonneg _)))
    have h2 : ∑ t ∈ I, |p.2 t - (e (p.1, I.restrict p.2)).2 t| = 0 := Finset.sum_eq_zero fun t ht => by simp [e, ht]
    simp only [e, sub_self, abs_zero, Finset.sum_const_zero, zero_add] at h2 ⊢
    rw [h2, mul_zero]
  rw [h1]
  exact (h.continuous.comp he).measurable.comp (measurable_fst.prodMk ((Finset.measurable_restrict I).comp measurable_snd))

private theorem isTest_thickenedIndicator [DecidableEq T] (U : Finset (Site ⊕ T)) (F : Set (U → ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    IsTest U.toLeft U.toRight δ⁻¹ fun p : Field × (T → ℝ) => (thickenedIndicator hδ F (U.restrict (Sum.elim p.1 p.2)) : ℝ) := by
  refine ⟨fun p => NNReal.coe_nonneg _, fun p => by exact_mod_cast thickenedIndicator_le_one hδ F _, fun p q => ?_⟩
  have h1 := (lipschitzWith_thickenedIndicator hδ F).dist_le_mul (U.restrict (Sum.elim p.1 p.2)) (U.restrict (Sum.elim q.1 q.2))
  rw [NNReal.dist_eq, NNReal.coe_inv, Real.coe_toNNReal _ hδ.le] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hδ.le))
  have h2 : ∑ x ∈ U.toLeft, |p.1 x - q.1 x| + ∑ t ∈ U.toRight, |p.2 t - q.2 t| = ∑ k ∈ U, |(Sum.elim p.1 p.2 : Site ⊕ T → ℝ) k - Sum.elim q.1 q.2 k| := by
    conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := U), Finset.sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr]
  rw [h2]
  refine (dist_pi_le_iff (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun k => ?_
  exact Finset.single_le_sum (f := fun k => |(Sum.elim p.1 p.2 : Site ⊕ T → ℝ) k - Sum.elim q.1 q.2 k|) (fun _ _ => abs_nonneg _) k.2

theorem ext_of_tests {M M' : Measure (Field × (T → ℝ))} [IsFiniteMeasure M] [IsFiniteMeasure M']
    (h : ∀ (s : Finset Site) (I : Finset T) (L : ℝ) (Ψ : Field × (T → ℝ) → ℝ), IsTest s I L Ψ → ∫ p, Ψ p ∂M = ∫ p, Ψ p ∂M') : M = M' := by
  classical
  let e := (MeasurableEquiv.sumPiEquivProdPi fun _ : Site ⊕ T => ℝ).symm
  have he (p : Field × (T → ℝ)) : e p = Sum.elim p.1 p.2 := by
    funext k
    rcases k with k | k <;> rfl
  refine e.map_measurableEquiv_injective ?_
  have hr (U : Finset (Site ⊕ T)) : Measurable (U.restrict ∘ e) := (Finset.measurable_restrict U).comp e.measurable
  have hfin (U : Finset (Site ⊕ T)) : (M.map e).map U.restrict = (M'.map e).map U.restrict := by
    rw [Measure.map_map (Finset.measurable_restrict U) e.measurable, Measure.map_map (Finset.measurable_restrict U) e.measurable]
    have key (F : Set (U → ℝ)) (hF : IsClosed F) : (M.map (U.restrict ∘ e)).real F = (M'.map (U.restrict ∘ e)).real F := by
      have hδ (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
      have h1 := tendsto_integral_thickenedIndicator_of_isClosed (M.map (U.restrict ∘ e)) hF hδ tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := tendsto_integral_thickenedIndicator_of_isClosed (M'.map (U.restrict ∘ e)) hF hδ tendsto_one_div_add_atTop_nhds_zero_nat
      refine tendsto_nhds_unique (h1.congr fun n => ?_) h2
      have hc : Continuous fun z : U → ℝ => (thickenedIndicator (hδ n) F z : ℝ) := NNReal.continuous_coe.comp (thickenedIndicator (hδ n) F).continuous
      rw [integral_map (hr U).aemeasurable hc.aestronglyMeasurable, integral_map (hr U).aemeasurable hc.aestronglyMeasurable]
      simp only [Function.comp_apply, he]
      exact h _ _ _ _ (isTest_thickenedIndicator U F (hδ n))
    have key' (F : Set (U → ℝ)) (hF : IsClosed F) : M.map (U.restrict ∘ e) F = M'.map (U.restrict ∘ e) F := (measureReal_eq_measureReal_iff).1 (key F hF)
    refine ext_of_generate_finite _ ?_ isPiSystem_isClosed (fun F hF => key' F hF) (key' _ isClosed_univ)
    rw [BorelSpace.measurable_eq (α := U → ℝ), borel_eq_generateFrom_isClosed]
  exact IsProjectiveLimit.unique (P := fun U : Finset (Site ⊕ T) => (M.map e).map U.restrict) (fun _ => rfl) fun U => (hfin U).symm

end Phi44Eps.Proofs.LatticeChain
