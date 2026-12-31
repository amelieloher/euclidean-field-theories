module

public import Phi44Eps.Statements.Foundations.FndA.Convergence
import Phi44Eps.Proofs.Foundations.Convergence.Limit
import Phi44Eps.Proofs.Foundations.Convergence.Uniqueness

/-!
# Convergence of laws from moments and from Laplace transforms, and local limits

A function converges along a filter if it converges along every finer ultrafilter. Along an ultrafilter the laws converge (`exists_limit`), and the limit does not depend
on the ultrafilter, because its moments (or its Laplace transform) are given and determine it. No extension theorem and no continuity theorem for characteristic
functions is needed, and the filter is arbitrary.
-/

public section

open MeasureTheory Filter Finset
open scoped Topology BoundedContinuousFunction

namespace Phi44Eps.Proofs

private theorem HasUniformExpMoments.mono {X ι : Type*} {μ : ι → Measure (X → ℝ)} {l l' : Filter ι} (h : HasUniformExpMoments μ l) (hl : l' ≤ l) :
    HasUniformExpMoments μ l' :=
  ⟨h.1.filter_mono hl, fun s C => (h.2 s C).imp fun _ hK => hK.filter_mono hl⟩

/-- **A law with exponential moments is determined by its moments.** -/
theorem lawDeterminedByMoments : Phi44Eps.LawDeterminedByMoments.Stmt := fun _ _ _ hμ hν h => Convergence.eq_of_moments hμ hν h

/-- If the moments converge along `l` to numbers `a`, every limit along a finer ultrafilter has the moments `a`. -/
private theorem spinMoment_eq {X ι : Type*} {μ : ι → Measure (X → ℝ)} {l : Filter ι} {U : Ultrafilter ι} (hU : ↑U ≤ l) {ν : Measure (X → ℝ)}
    (hν : ∀ (s : Finset X) (C : ℝ) (F : (X → ℝ) → ℝ), Continuous F → (∀ φ, |F φ| ≤ C * Real.exp (C * ∑ x ∈ s, |φ x|)) →
      Tendsto (fun i => ∫ φ, F φ ∂μ i) U (𝓝 (∫ φ, F φ ∂ν)))
    {m : ℕ} {x : Fin m → X} {a : ℝ} (ha : Tendsto (fun i => spinMoment (μ i) univ x) l (𝓝 a)) : spinMoment ν univ x = a := by
  obtain ⟨s, C, hb⟩ := Convergence.monomial_expBound x
  exact tendsto_nhds_unique (hν s C _ (by fun_prop) hb) (ha.mono_left hU)

/-- **Convergence from convergence of the moments**, on a finite set of spins. -/
theorem convergenceFromMoments : Phi44Eps.ConvergenceFromMoments.Stmt := by
  intro X _ ι l μ ν hμ hν hm F hF ⟨C, hC⟩
  refine ⟨Convergence.integrable_of_expBound (hν.2 univ C) hF.measurable.aestronglyMeasurable hC, Convergence.eventually_integrable hμ hF.measurable hC, ?_⟩
  refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  obtain ⟨ν', hν', -, hlim⟩ := Convergence.exists_limit U (HasUniformExpMoments.mono hμ hU)
  obtain rfl : ν' = ν := Convergence.eq_of_moments hν' hν fun m x => spinMoment_eq hU hlim (hm m x)
  exact hlim univ C F hF hC

/-- `exp (C ∑ |φ(x)|)` is at most the sum of `exp ⟨t,φ⟩` over the vectors `t` with the entries `±C`, for `C ≥ 0`. -/
private theorem exp_abs_le {X : Type*} [Fintype X] [DecidableEq X] (C : ℝ) (φ : X → ℝ) :
    Real.exp (C * ∑ x, |φ x|) ≤ ∑ p : X → Bool, Real.exp (∑ x, (if p x then C else -C) * φ x) := by
  refine le_trans (Real.exp_le_exp.2 ?_) (single_le_sum (f := fun p : X → Bool => Real.exp (∑ x, (if p x then C else -C) * φ x))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ fun x => decide (0 ≤ φ x)))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases h : 0 ≤ φ x
  · simp [h, abs_of_nonneg h]
  · simp [h, abs_of_neg (not_le.1 h)]

/-- Convergent Laplace transforms give uniform exponential moments. -/
private theorem hasUniformExpMoments_of_laplace {X ι : Type*} [Fintype X] {l : Filter ι} {μ : ι → Measure (X → ℝ)} (hμ : ∀ᶠ i in l, HasExpMoments (μ i))
    (h : ∀ t : X → ℝ, ∃ a : ℝ, Tendsto (fun i => ∫ φ, Real.exp (∑ x, t x * φ x) ∂μ i) l (𝓝 a)) : HasUniformExpMoments μ l := by
  classical
  refine ⟨hμ.mono fun _ hi => hi.1, fun s C => ?_⟩
  choose a ha using h
  let t : (X → Bool) → X → ℝ := fun p x => if p x then |C| else -|C|
  refine ⟨∑ p, (a (t p) + 1), ?_⟩
  have hev : ∀ᶠ i in l, ∀ p, ∫ φ, Real.exp (∑ x, t p x * φ x) ∂μ i ≤ a (t p) + 1 :=
    eventually_all.2 fun p => (ha (t p)).eventually_le_const (lt_add_one _)
  filter_upwards [hμ, hev] with i hi hp
  refine ⟨hi.2 s C, ?_⟩
  have hint : ∀ p, Integrable (fun φ : X → ℝ => Real.exp (∑ x, t p x * φ x)) (μ i) := fun p => Convergence.integrable_exp_linear hi (t p)
  calc ∫ φ, Real.exp (C * ∑ x ∈ s, |φ x|) ∂μ i ≤ ∫ φ, ∑ p, Real.exp (∑ x, t p x * φ x) ∂μ i := by
        refine integral_mono (hi.2 s C) (integrable_finsetSum _ fun p _ => hint p) fun φ => (Real.exp_le_exp.2 ?_).trans (exp_abs_le |C| φ)
        exact mul_le_mul (le_abs_self C) (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => abs_nonneg _)
          (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg C)
    _ = ∑ p, ∫ φ, Real.exp (∑ x, t p x * φ x) ∂μ i := integral_finsetSum _ fun p _ => hint p
    _ ≤ ∑ p, (a (t p) + 1) := sum_le_sum fun p _ => hp p

/-- **Convergence from convergence of the Laplace transforms**, on a finite set of spins. -/
theorem convergenceFromLaplace : Phi44Eps.ConvergenceFromLaplace.Stmt := by
  intro X _ ι l _ μ hμ h
  have hu := hasUniformExpMoments_of_laplace hμ h
  choose a ha using h
  have key : ∀ U : Ultrafilter ι, ↑U ≤ l → ∃ ν : Measure (X → ℝ), HasExpMoments ν ∧ (∀ t : X → ℝ, ∫ φ, Real.exp (∑ x, t x * φ x) ∂ν = a t) ∧
      ∀ F : (X → ℝ) → ℝ, Continuous F → ExpBounded F → Tendsto (fun i => ∫ φ, F φ ∂μ i) U (𝓝 (∫ φ, F φ ∂ν)) := fun U hU => by
    obtain ⟨ν, hν, -, hlim⟩ := Convergence.exists_limit U (HasUniformExpMoments.mono hu hU)
    refine ⟨ν, hν, fun t => ?_, fun F hF ⟨C, hC⟩ => hlim univ C F hF hC⟩
    obtain ⟨C, hC⟩ := Convergence.linear_expBound t
    exact tendsto_nhds_unique (hlim univ C _ (by fun_prop) hC) ((ha t).mono_left hU)
  obtain ⟨ν, hν, hνa, -⟩ := key (Ultrafilter.of l) (Ultrafilter.of_le l)
  refine ⟨ν, hν, fun F hF ⟨C, hC⟩ => ⟨Convergence.integrable_of_expBound (hν.2 univ C) hF.measurable.aestronglyMeasurable hC,
    Convergence.eventually_integrable hu hF.measurable hC, (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_⟩, fun ν' hν' h' => ?_⟩
  · obtain ⟨ν', hν', hνa', hlim⟩ := key U hU
    obtain rfl : ν' = ν := Convergence.eq_of_laplace hν' hν fun t => (hνa' t).trans (hνa t).symm
    exact hlim F hF ⟨C, hC⟩
  · exact Convergence.eq_of_laplace hν' hν fun t => (tendsto_nhds_unique (h' t) (ha t)).trans (hνa t).symm

/-- **Local limits exist.** -/
theorem localLimitExists : Phi44Eps.LocalLimitExists.Stmt := by
  intro ι l _ μ hμ h
  choose a ha using h
  have key : ∀ U : Ultrafilter ι, ↑U ≤ l → ∃ ν : Measure Field, HasExpMoments ν ∧ (∀ (m : ℕ) (x : Fin m → Site), spinMoment ν univ x = a m x) ∧
      (∀ F : Field →ᵇ ℝ, Tendsto (fun i => ∫ φ, F φ ∂μ i) U (𝓝 (∫ φ, F φ ∂ν))) ∧
      ∀ (s : Finset Site) (C : ℝ) (F : Field → ℝ), Continuous F → (∀ φ, |F φ| ≤ C * Real.exp (C * ∑ x ∈ s, |φ x|)) →
        Tendsto (fun i => ∫ φ, F φ ∂μ i) U (𝓝 (∫ φ, F φ ∂ν)) := fun U hU => by
    obtain ⟨ν, hν, hw, hlim⟩ := Convergence.exists_limit U (HasUniformExpMoments.mono hμ hU)
    exact ⟨ν, hν, fun m x => spinMoment_eq hU hlim (ha m x), hw, hlim⟩
  obtain ⟨ν, hν, hνa, -⟩ := key (Ultrafilter.of l) (Ultrafilter.of_le l)
  have huniq : ∀ ν' : Measure Field, HasExpMoments ν' → (∀ (m : ℕ) (x : Fin m → Site), spinMoment ν' univ x = a m x) → ν' = ν := fun ν' hν' h' =>
    Convergence.eq_of_moments hν' hν fun m x => (h' m x).trans (hνa m x).symm
  refine ⟨ν, hν, fun s F hF ⟨C, hC⟩ => ?_, fun F => (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_⟩
  · have hFc : Continuous fun φ : Field => F (restrictTo s φ) := hF.comp (by unfold restrictTo; fun_prop)
    have hb : ∀ φ : Field, |F (restrictTo s φ)| ≤ C * Real.exp (C * ∑ x ∈ s, |φ x|) := fun φ => by
      rw [← sum_coe_sort s fun x => |φ x|]
      exact hC _
    refine ⟨Convergence.integrable_of_expBound (hν.2 s C) hFc.measurable.aestronglyMeasurable hb, Convergence.eventually_integrable hμ hFc.measurable hb,
      (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_⟩
    obtain ⟨ν', hν', hνa', -, hlim⟩ := key U hU
    obtain rfl := huniq ν' hν' hνa'
    exact hlim s C _ hFc hb
  · obtain ⟨ν', hν', hνa', hw, -⟩ := key U hU
    obtain rfl := huniq ν' hν' hνa'
    exact hw F

end Phi44Eps.Proofs
