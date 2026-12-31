module

public import Phi44.Statements.Foundations.S1011.FreeState
public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Statements.S9.GibbsMoments
import Phi44.Proofs.S1011.Free.Cut
import Phi44.Proofs.S1011.Free.Limit
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The free state and its nonnegative correlations (paper lines 113 and 2748). -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44.Proofs

private theorem boxMeans_nonnegative (h : GriffithsGinibre.Stmt) {g : ℝ} (hg : 0 < g)
    (lam : ℝ) (r m : ℕ) (xs : Fin m → Site) :
    0 ≤ ∫ φ, ∏ i, φ (xs i) ∂boxGibbs g lam r := by
  rw [boxGibbs, ← dataSpecification_uniform]
  exact ((h g hg).2 (box r) (SiteData.uniform lam 0) (SiteData.uniform lam 0) m xs
    (fun _ => le_rfl) (fun _ _ => zero_le_one)).1

private theorem localMonomial_test {s : Finset Site} {m : ℕ} (xs : Fin m → s) :
    Continuous (fun z : s → ℝ => ∏ i, z (xs i)) ∧
      PolyBounded (fun z : s → ℝ => ∏ i, z (xs i)) := by
  constructor
  · fun_prop
  · refine ⟨1, m, fun z => ?_⟩
    rw [one_mul, Finset.abs_prod]
    have he : (∏ _i : Fin m, (1 + ∑ j, |z j|)) = (1 + ∑ j, |z j|) ^ m := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← he]
    refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => ?_)
    exact (Finset.single_le_sum (f := fun j : s => |z j|)
      (fun j _ => abs_nonneg (z j)) (Finset.mem_univ (xs i))).trans
      (le_add_of_nonneg_left zero_le_one)

/-- The signs of the box pair moments pass to any local-moment limit (paper line 2748). -/
theorem freeStateCorrelationsNonnegativeOfLimit_of (h : GriffithsGinibre.Stmt) :
    FreeStateCorrelationsNonnegative.ofLimit.Stmt := by
  classical
  intro g hg lam ν _hprob hν x
  let s : Finset Site := {0, x}
  let xs : Fin 2 → s := ![⟨0, Finset.mem_insert_self _ _⟩,
    ⟨x, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩]
  have hc := (hν.2 s _ (localMonomial_test xs).1 (localMonomial_test xs).2).2.2
  have hn := fun r => boxMeans_nonnegative h hg lam r 2 (fun i => (xs i).val)
  have he (φ : Field) : (∏ i, φ (xs i).val) = φ 0 * φ x := by
    simp [xs, Fin.prod_univ_two]
  simp only [restrictTo, he] at hc hn
  exact ge_of_tendsto hc (Eventually.of_forall hn)

private theorem boxMeans_zero_of_outside {g lam : ℝ} {r m : ℕ} (xs : Fin m → Site)
    (i : Fin m) (hi : xs i ∉ box r) :
    (∫ φ, (∏ j, φ (xs j)) ∂boxGibbs g lam r) = 0 := by
  classical
  have hc : Continuous (fun φ : Field => ∏ j, φ (xs j)) := by fun_prop
  rw [boxGibbs, specification, integral_smul_measure,
    integral_map (measurable_glue (box r) 0).aemeasurable hc.aestronglyMeasurable]
  have hz (z : box r → ℝ) : ∏ j, glue (box r) z 0 (xs j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [glue, hi, dite_false, Pi.zero_apply])
  simp only [hz, integral_zero, smul_zero]

private theorem boxMeans_mono (h : GriffithsGinibre.Stmt) (p : DataGibbsIsProbability.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {m : ℕ} (xs : Fin m → Site) :
    Monotone (fun r => ∫ φ, (∏ j, φ (xs j)) ∂boxGibbs g lam r) := by
  classical
  intro r t hrt
  by_cases hs : ∀ i, xs i ∈ box r
  · let U := box r
    let V := box t
    let D := cutBoxData lam U
    let E : SiteData Site := SiteData.uniform lam 0
    let f (z : U → ℝ) := ∏ i, z ⟨xs i, hs i⟩
    have hf : Continuous f := by dsimp [f]; fun_prop
    have hr : Measurable (U.restrict : Field → (U → ℝ)) := U.continuous_restrict.measurable
    have hmap (D' : SiteData Site) (S : Finset Site) :
        (∫ z, f z ∂(dataSpecification g D' S 0).map U.restrict) =
          ∫ φ, (∏ i, φ (xs i)) ∂dataSpecification g D' S 0 := by
      have hi := ((p g hg).1 D' S 0).2 m xs
      have hi' : Integrable f ((dataSpecification g D' S 0).map U.restrict) :=
        (integrable_map_measure hf.aestronglyMeasurable hr.aemeasurable).2 hi
      exact integral_map (μ := dataSpecification g D' S 0) hr.aemeasurable hi'.aestronglyMeasurable
    have hcut := map_restrict_cutBox p hg lam (box_subset_of_le hrt)
    change (dataSpecification g D V 0).map U.restrict =
      (dataSpecification g E U 0).map U.restrict at hcut
    have he := (hmap D V).symm.trans ((congrArg (fun μ => ∫ z, f z ∂μ) hcut).trans (hmap E U))
    have hb (x : Site) (k : Fin 4) : 0 ≤ D.bond x k ∧ D.bond x k ≤ E.bond x k := by
      simp only [D, E, cutBoxData, SiteData.uniform]
      split_ifs <;> exact ⟨by norm_num, by norm_num⟩
    have hcomp := ((h g hg).2 V D E m xs (fun _ => le_rfl) (fun x k => (hb x k).1)).2.1
      (fun _ => rfl) (fun _ => le_rfl) (fun x k => (hb x k).2)
    rw [he] at hcomp
    simpa only [E, dataSpecification_uniform, boxGibbs, U, V] using hcomp
  · obtain ⟨i, hi⟩ := not_forall.mp hs
    change (∫ φ, (∏ j, φ (xs j)) ∂boxGibbs g lam r) ≤
      ∫ φ, (∏ j, φ (xs j)) ∂boxGibbs g lam t
    rw [boxMeans_zero_of_outside xs i hi]
    exact boxMeans_nonnegative h hg lam t m xs

private theorem boxPowers_mono (h : GriffithsGinibre.Stmt) (p : DataGibbsIsProbability.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) (s : Finset Site) (powers : s →₀ ℕ) :
    Monotone (fun r => ∫ φ, (∏ i : s, φ i ^ powers i) ∂boxGibbs g lam r) := by
  classical
  let I := Σ i : s, Fin (powers i)
  let e := (Fintype.equivFin I).symm
  let xs (j : Fin (Fintype.card I)) : Site := (e j).1.val
  have hp (φ : Field) : (∏ j, φ (xs j)) = ∏ i : s, φ i ^ powers i := by
    calc
      _ = ∏ j : I, φ j.1.val := e.prod_comp _
      _ = _ := by
        rw [Fintype.prod_sigma]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simpa only [hp] using boxMeans_mono h p hg lam xs

/-- Existence of the free-state probability law and convergence locally with all moments. -/
theorem freeStateLaw_of (h1 : GibbsMoments.Stmt) (h2 : GriffithsGinibre.Stmt)
    (h3 : DataGibbsIsProbability.Stmt) : FreeStateLaw.Stmt := by
  intro g hg lam
  have hp (n : ℕ) : IsProbabilityMeasure (boxGibbs g lam n) := by
    rw [boxGibbs, ← dataSpecification_uniform]
    exact ((h3 g hg).1 (SiteData.uniform lam 0) (box n) 0).1
  obtain ⟨ν, ht, hν⟩ := box_limit_of_monotone_monomials h1 hg hp (boxPowers_mono h2 h3 hg lam)
  refine ⟨hp, ⟨ν, ht⟩, ?_⟩
  rw [freeState_eq_of_tendsto ht]
  exact hν

end Phi44.Proofs
