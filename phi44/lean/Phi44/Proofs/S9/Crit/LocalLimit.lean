module

public import Phi44.Statements.S9.GibbsMoments
public import Phi44.Statements.Foundations.S1011.FreeState
public import Phi44.Statements.Foundations.S9.Correlation
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Local limits with moments for the free state and the tuned tori
at paper lines 2890 and 2898. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs

private theorem restrict_measurable (s : Finset Site) : Measurable (restrictTo s) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- Bounded continuous cylinder tests determine a finite measure of fields. -/
public theorem critical_local_ext {μ ν : Measure Field} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (s : Finset Site) (F : BoundedContinuousFunction (s → ℝ) ℝ),
      ∫ φ, F (restrictTo s φ) ∂μ = ∫ φ, F (restrictTo s φ) ∂ν) : μ = ν := by
  have hcyl (A : Set Field) (hA : A ∈ measurableCylinders (fun _ : Site => ℝ)) : μ A = ν A := by
    obtain ⟨s, B, hB, rfl⟩ := (mem_measurableCylinders A).mp hA
    have hm : μ.map (restrictTo s) = ν.map (restrictTo s) := by
      let μs : FiniteMeasure (s → ℝ) := ⟨μ.map (restrictTo s), inferInstance⟩
      let νs : FiniteMeasure (s → ℝ) := ⟨ν.map (restrictTo s), inferInstance⟩
      have he : μs = νs := FiniteMeasure.ext_of_forall_integral_eq fun F => by
        change ∫ z, F z ∂μ.map (restrictTo s) = ∫ z, F z ∂ν.map (restrictTo s)
        rw [integral_map (restrict_measurable s).aemeasurable F.continuous.aestronglyMeasurable,
          integral_map (restrict_measurable s).aemeasurable F.continuous.aestronglyMeasurable]
        exact h s F
      exact congrArg FiniteMeasure.toMeasure he
    have he := congrArg (fun τ : Measure (s → ℝ) => τ B) hm
    change μ (restrictTo s ⁻¹' B) = ν (restrictTo s ⁻¹' B)
    simpa only [Measure.map_apply (restrict_measurable s) hB] using he
  refine Measure.ext_of_generateFrom_of_cover (T := {univ})
    generateFrom_measurableCylinders.symm (countable_singleton _) isPiSystem_measurableCylinders
    (sUnion_singleton _) ?_ ?_ ?_
  · rintro t (rfl : t = univ)
    exact measure_ne_top _ _
  · rintro t (rfl : t = univ) A hA
    rw [inter_univ]
    exact hcyl A hA
  · rintro t (rfl : t = univ)
    exact hcyl _ (univ_mem_measurableCylinders _)

private theorem bounded_poly {s : Finset Site} (F : BoundedContinuousFunction (s → ℝ) ℝ) : PolyBounded F := by
  refine ⟨‖F‖, 0, fun z => ?_⟩
  simpa only [pow_zero, mul_one, ← Real.norm_eq_abs] using F.norm_coe_le_norm z

/-- A sequence of finite measures has at most one local limit with moments. -/
public theorem critical_local_limit_unique {μs : ℕ → Measure Field} {μ ν : Measure Field}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : ConvergesLocallyWithMoments μs μ)
    (hν : ConvergesLocallyWithMoments μs ν) : μ = ν := by
  apply critical_local_ext
  intro s F
  exact tendsto_nhds_unique (hμ s F F.continuous (bounded_poly F)).2.2
    (hν s F F.continuous (bounded_poly F)).2.2

/-- Local convergence tests include the product of two coordinates. -/
public theorem critical_two_point_limit {μs : ℕ → Measure Field} {μ : Measure Field}
    (h : ConvergesLocallyWithMoments μs μ) (x y : Site) :
    Integrable (fun φ => φ x * φ y) μ ∧
      (∀ᶠ n in atTop, Integrable (fun φ => φ x * φ y) (μs n)) ∧
      Tendsto (fun n => ∫ φ, φ x * φ y ∂μs n) atTop (𝓝 (∫ φ, φ x * φ y ∂μ)) := by
  classical
  let s : Finset Site := {x, y}
  let i : s := ⟨x, by simp [s]⟩
  let j : s := ⟨y, by simp [s]⟩
  let F (z : s → ℝ) := z i * z j
  have hF : Continuous F := by unfold F; fun_prop
  have hP : PolyBounded F := by
    refine ⟨1, 2, fun z => ?_⟩
    have hbound (k : s) : |z k| ≤ 1 + ∑ l, |z l| :=
      (Finset.single_le_sum (fun l _ => abs_nonneg (z l)) (Finset.mem_univ k)).trans (by linarith)
    simp only [F, abs_mul, one_mul, pow_two]
    exact mul_le_mul (hbound i) (hbound j) (abs_nonneg _) (by positivity)
  exact h s F hF hP

private theorem eventually_mem_box (x : Site) : ∀ᶠ n in atTop, x ∈ box n := by
  classical
  filter_upwards [eventually_ge_atTop (Finset.univ.sup fun i => (x i).natAbs)] with n hn
  rw [box, Fintype.mem_piFinset]
  intro i
  have hi : (x i).natAbs ≤ n := (Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)).trans hn
  rw [Finset.mem_Icc]
  have hi' : |x i| ≤ (n : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hi
  exact abs_le.mp hi'

private theorem local_subseq {μs : ℕ → Measure Field} {μ : Measure Field} {σ : ℕ → ℕ}
    (h : ConvergesLocallyWithMoments μs μ) (hσ : StrictMono σ) :
    ConvergesLocallyWithMoments (μs ∘ σ) μ := by
  intro s F hF hP
  obtain ⟨hi, hj, hk⟩ := h s F hF hP
  exact ⟨hi, hσ.tendsto_atTop.eventually hj, hk.comp hσ.tendsto_atTop⟩

/-- Under Lemma 9.1 the literal free state is a tempered Gibbs measure. -/
public theorem critical_freeState_tempered (hmom : GibbsMoments.Stmt)
    (hfree : FreeStateLaw.Stmt) {g : ℝ} (hg : 0 < g) (m : ℝ) :
    IsTemperedGibbs g m 0 (freeState g m) := by
  obtain ⟨_, _, _, hbox, _⟩ := hmom g hg {(m, (0 : ℝ))} isCompact_singleton
  have hρ (n : ℕ) : ExteriorBoundedBy (box n) 0 0 := fun _ _ => by simp
  have hdecay : Tendsto (fun n : ℕ => (0 : ℝ) ^ 2 * (2⁻¹ : ℝ) ^ distToExterior (box n) 0)
      atTop (𝓝 0) := by simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul] using tendsto_const_nhds
  obtain ⟨σ, μ, hσ, hμ, hconv⟩ := hbox m 0 (fun _ => m) (fun _ => 0) (fun _ => 0) box (fun _ => 0)
    eventually_mem_box hρ hdecay tendsto_const_nhds tendsto_const_nhds
  have hfree' := (hfree g hg m).2.2
  let : IsProbabilityMeasure (freeState g m) := hfree'.1
  let : IsProbabilityMeasure μ := hμ.1.1
  have heq : freeState g m = μ := critical_local_limit_unique (local_subseq hfree'.2 hσ) hconv
  exact heq ▸ hμ

/-- Subsequential compactness for growing tori whose bare masses converge. -/
public theorem critical_torus_subsequence (hmom : GibbsMoments.Stmt)
    {g a : ℝ} (hg : 0 < g) {L : ℕ → ℕ} [∀ M, NeZero (L M)] {mass : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hmass : Tendsto mass atTop (𝓝 a)) :
    ∃ (σ : ℕ → ℕ) (μ : Measure Field), StrictMono σ ∧ IsTemperedGibbs g a 0 μ ∧
      ConvergesLocallyWithMoments (fun n => torusLaw (L (σ n)) (torusGibbs (L (σ n)) (mass (σ n)) g)) μ := by
  obtain ⟨_, _, _, _, htorus⟩ := hmom g hg {(a, (0 : ℝ))} isCompact_singleton
  let L' (n : ℕ) := L n - 1
  have hL' : Tendsto L' atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [tendsto_atTop.1 hL (k + 1)] with n hn
    dsimp only [L']
    omega
  obtain ⟨σ, μ, hσ, hμ, hconv⟩ := htorus a 0 mass (fun _ => 0) L' hL' hmass tendsto_const_nhds
  have hL'eq (n : ℕ) : L' n + 1 = L n := by
    have hne : L n ≠ 0 := NeZero.ne _
    dsimp only [L']
    omega
  have hchange (N N' : ℕ) [NeZero N] [NeZero N'] (he : N = N') (m : ℝ) :
      torusLaw N (torusGibbsField N m g 0) = torusLaw N' (torusGibbs N' m g) := by
    subst N'
    rw [torusGibbsField_zero]
  have hmeas (n : ℕ) := hchange _ _ (hL'eq (σ n)) (mass (σ n))
  exact ⟨σ, μ, hσ, hμ, by simpa only [hmeas] using hconv⟩

end Phi44.Proofs
