module

public import Phi44Eps.Defs.S5.Volume
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Phi44Eps.Proofs.Foundations.Convergence.Targets
import Phi44Eps.Proofs.Foundations.Convergence.Uniqueness

/-!
# Local convergence of laws of fields

Paper `paper/phi44eps.tex`, lines 983 and 1058–1060. Two general facts about sequences of laws on `ℝ^{ℤ³}`.

* `tendsto_of_convergesLocally`: local convergence, with all moments and exponential moments, implies weak convergence. So the literal limit `freeState` is the local limit
  (`freeState_eq_of_isFreeState`).
* `exists_limit_of_laplace`: if the Laplace transforms of finitely many spins converge, then the laws converge locally and weakly to a law with exponential moments.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology BoundedContinuousFunction

namespace Phi44Eps.Proofs.Sources

theorem expBounded_exp_abs {ι : Type*} [Fintype ι] (C : ℝ) : ExpBounded fun z : ι → ℝ => Real.exp (C * ∑ i, |z i|) := by
  refine ⟨|C| + 1, fun z => ?_⟩
  have hS : 0 ≤ ∑ i, |z i| := sum_nonneg fun _ _ => abs_nonneg _
  have h1 : Real.exp (C * ∑ i, |z i|) ≤ Real.exp ((|C| + 1) * ∑ i, |z i|) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) hS)
  rw [Real.abs_exp]
  exact h1.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [abs_nonneg C]))

theorem expBounded_monomial {ι : Type*} [Fintype ι] {m : ℕ} (x : Fin m → ι) : ExpBounded fun z : ι → ℝ => ∏ i, z (x i) := by
  obtain ⟨s, C, hC⟩ := Convergence.monomial_expBound x
  have hC0 : 0 ≤ C := by
    by_contra! hneg
    exact absurd ((abs_nonneg _).trans (hC 0)) (not_le.2 (mul_neg_of_neg_of_pos hneg (Real.exp_pos _)))
  refine ⟨C, fun z => (hC z).trans ?_⟩
  gcongr
  exact subset_univ s

theorem continuous_restrictTo (s : Finset Site) : Continuous (restrictTo s) := by
  unfold restrictTo
  fun_prop

/-- The exponential moments as functions of finitely many spins. -/
private theorem exp_restrictTo (s : Finset Site) (C : ℝ) (φ : Field) :
    Real.exp (C * ∑ i, |restrictTo s φ i|) = Real.exp (C * ∑ x ∈ s, |φ x|) := by
  rw [← sum_coe_sort s fun x => |φ x|]
  rfl

/-- The local limit has exponential moments. -/
theorem hasExpMoments_of_convergesLocally {ι : Type*} {μ : ι → Measure Field} {l : Filter ι} {ν : Measure Field} (hν : IsProbabilityMeasure ν)
    (h : ConvergesLocally μ l ν) : HasExpMoments ν := by
  refine ⟨hν, fun s C => ?_⟩
  simpa only [exp_restrictTo] using (h s _ (by fun_prop) (expBounded_exp_abs C)).1

/-- Convergence of all means of functions of finitely many spins gives the hypotheses of `localLimitExists`. -/
private theorem uniform_of_means {μ : ℕ → Measure Field} (hμ : ∀ n, HasExpMoments (μ n))
    (h : ∀ (s : Finset Site) (F : (s → ℝ) → ℝ), Continuous F → ExpBounded F → ∃ a : ℝ, Tendsto (fun n => ∫ φ, F (restrictTo s φ) ∂μ n) atTop (𝓝 a)) :
    HasUniformExpMoments μ atTop ∧ ∀ (m : ℕ) (x : Fin m → Site), ∃ a : ℝ, Tendsto (fun n => spinMoment (μ n) univ x) atTop (𝓝 a) := by
  classical
  refine ⟨⟨Eventually.of_forall fun n => (hμ n).1, fun s C => ?_⟩, fun m x => ?_⟩
  · obtain ⟨a, ha⟩ := h s _ (by fun_prop) (expBounded_exp_abs C)
    simp only [exp_restrictTo] at ha
    exact ⟨a + 1, (ha.eventually_le_const (lt_add_one a)).mono fun n hn => ⟨(hμ n).2 s C, hn⟩⟩
  · have hx (i : Fin m) : x i ∈ univ.image x := mem_image_of_mem x (mem_univ i)
    exact h (univ.image x) (fun z => ∏ i, z ⟨x i, hx i⟩) (by fun_prop) (expBounded_monomial _)

/-- A local limit is also the weak limit. -/
theorem tendsto_of_convergesLocally {μ : ℕ → Measure Field} (hμ : ∀ n, HasExpMoments (μ n)) {ν : Measure Field} (hν : IsProbabilityMeasure ν)
    (h : ConvergesLocally μ atTop ν) (F : Field →ᵇ ℝ) : Tendsto (fun n => ∫ φ, F φ ∂μ n) atTop (𝓝 (∫ φ, F φ ∂ν)) := by
  classical
  obtain ⟨h1, h2⟩ := uniform_of_means hμ fun s F hF hb => ⟨_, (h s F hF hb).2.2⟩
  obtain ⟨ν', hν', hloc, hweak⟩ := localLimitExists ℕ atTop μ h1 h2
  have he : ν' = ν := by
    refine lawDeterminedByMoments Site ν' ν hν' (hasExpMoments_of_convergesLocally hν h) fun m x => ?_
    have hx (i : Fin m) : x i ∈ univ.image x := mem_image_of_mem x (mem_univ i)
    have hc : Continuous fun z : {y // y ∈ univ.image x} → ℝ => ∏ i, z ⟨x i, hx i⟩ := by fun_prop
    exact tendsto_nhds_unique (hloc _ _ hc (expBounded_monomial _)).2.2 (h _ _ hc (expBounded_monomial _)).2.2
  exact he ▸ hweak F

/-- If the Laplace transforms of finitely many spins converge, then the laws converge. -/
theorem exists_limit_of_laplace {μ : ℕ → Measure Field} (hμ : ∀ n, HasExpMoments (μ n))
    (h : ∀ (s : Finset Site) (t : s → ℝ), ∃ a : ℝ, Tendsto (fun n => ∫ φ, Real.exp (∑ x : s, t x * φ x) ∂μ n) atTop (𝓝 a)) :
    ∃ ν : Measure Field, IsProbabilityMeasure ν ∧ ConvergesLocally μ atTop ν := by
  have key : ∀ (s : Finset Site) (F : (s → ℝ) → ℝ), Continuous F → ExpBounded F →
      ∃ a : ℝ, Tendsto (fun n => ∫ φ, F (restrictTo s φ) ∂μ n) atTop (𝓝 a) := fun s F hF hb => by
    have hm := (continuous_restrictTo s).measurable
    have hI (n : ℕ) {G : (s → ℝ) → ℝ} (hG : Continuous G) : ∫ z, G z ∂(μ n).map (restrictTo s) = ∫ φ, G (restrictTo s φ) ∂μ n :=
      integral_map hm.aemeasurable hG.aestronglyMeasurable
    have hexp (n : ℕ) : HasExpMoments ((μ n).map (restrictTo s)) := by
      have hP := (hμ n).1
      refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hP, fun u C => ?_⟩
      have hc : Continuous fun z : s → ℝ => Real.exp (C * ∑ x ∈ u, |z x|) := by fun_prop
      rw [integrable_map_measure hc.aestronglyMeasurable hm.aemeasurable]
      refine ((hμ n).2 (u.map (Function.Embedding.subtype _)) C).congr (ae_of_all _ fun φ => ?_)
      simp only [sum_map, Function.comp_apply, restrictTo]
      rfl
    obtain ⟨ν, -, hν, -⟩ := convergenceFromLaplace s ℕ atTop (fun n => (μ n).map (restrictTo s)) (Eventually.of_forall hexp) fun t => by
      obtain ⟨a, ha⟩ := h s t
      refine ⟨a, ha.congr fun n => ?_⟩
      rw [hI n (by fun_prop)]
      rfl
    exact ⟨_, (hν F hF hb).2.2.congr fun n => hI n hF⟩
  obtain ⟨h1, h2⟩ := uniform_of_means hμ key
  obtain ⟨ν, hν, hloc, -⟩ := localLimitExists ℕ atTop μ h1 h2
  exact ⟨ν, hν.1, hloc⟩

end Phi44Eps.Proofs.Sources
