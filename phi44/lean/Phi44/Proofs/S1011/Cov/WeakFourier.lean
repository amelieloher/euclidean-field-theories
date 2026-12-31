module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-! Weak convergence from the Fourier coefficients of finite measures, as used at paper line 3083. -/

namespace Phi44.Proofs

open Filter MeasureTheory UnitAddTorus
open scoped Topology

private theorem torus_test_integrable {d : Type*} [Fintype d]
    (μ : FiniteMeasure (UnitAddTorus d)) (f : C(UnitAddTorus d, ℂ)) :
    Integrable f (μ : Measure (UnitAddTorus d)) :=
  f.continuous.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset
    isClosed_closure (Set.subset_univ _))

/-- Fourier coefficient convergence includes convergence of the mass and hence controls
the uniform approximation of any continuous test by a trigonometric polynomial. -/
public theorem covariance_tendsto_of_fourier {d : Type*} [Fintype d]
    {μ : ℕ → FiniteMeasure (UnitAddTorus d)} {ν : FiniteMeasure (UnitAddTorus d)}
    (h : ∀ k : d → ℤ, Tendsto (fun n => ∫ x, mFourier k x ∂(μ n : Measure _)) atTop
      (𝓝 (∫ x, mFourier k x ∂(ν : Measure _)))) :
    Tendsto μ atTop (𝓝 ν) := by
  have hmass : Tendsto (fun n => (μ n : Measure (UnitAddTorus d)).real Set.univ) atTop
      (𝓝 ((ν : Measure (UnitAddTorus d)).real Set.univ)) := by
    have hz := Complex.continuous_re.continuousAt.tendsto.comp (h 0)
    simpa [Function.comp_def, mFourier_zero, integral_const, smul_eq_mul] using hz
  let B := (ν : Measure (UnitAddTorus d)).real Set.univ + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hν : (ν : Measure (UnitAddTorus d)).real Set.univ ≤ B := le_add_of_nonneg_right zero_le_one
  have hμ : ∀ᶠ n in atTop, (μ n : Measure (UnitAddTorus d)).real Set.univ ≤ B :=
    (hmass.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ hn => hn.le
  let conv (f : C(UnitAddTorus d, ℂ)) : Prop :=
    Tendsto (fun n => ∫ x, f x ∂(μ n : Measure _)) atTop (𝓝 (∫ x, f x ∂(ν : Measure _)))
  have hpoly : ∀ f ∈ Submodule.span ℂ (Set.range (mFourier (d := d))), conv f := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨k, rfl⟩ := hf
      exact h k
    | zero => simp [conv]
    | add f g _ _ hf hg =>
      simpa only [conv, ContinuousMap.add_apply,
        integral_add (torus_test_integrable _ _) (torus_test_integrable _ _)] using hf.add hg
    | smul a f _ hf =>
      simpa only [conv, ContinuousMap.smul_apply, integral_smul] using hf.const_smul a
  refine (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr fun f => ?_
  let F : C(UnitAddTorus d, ℂ) := f.toContinuousMap
  change conv F
  have hdense : F ∈ closure (↑(Submodule.span ℂ (Set.range (mFourier (d := d)))) :
      Set C(UnitAddTorus d, ℂ)) := by
    change F ∈ (Submodule.span ℂ (Set.range (mFourier (d := d)))).topologicalClosure
    rw [span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  unfold conv
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (3 * B)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨P, hP, hFP⟩ := Metric.mem_closure_iff.mp hdense δ hδ
  have hdist (σ : FiniteMeasure (UnitAddTorus d))
      (hσ : (σ : Measure (UnitAddTorus d)).real Set.univ ≤ B) :
      dist (∫ x, F x ∂(σ : Measure _)) (∫ x, P x ∂(σ : Measure _)) < ε / 3 := by
    rw [dist_eq_norm, ← integral_sub (torus_test_integrable σ F) (torus_test_integrable σ P)]
    have hb : ∀ᵐ x ∂(σ : Measure (UnitAddTorus d)), ‖F x - P x‖ ≤ ‖F - P‖ :=
      Eventually.of_forall fun x => (F - P).norm_coe_le_norm x
    calc
      _ ≤ ‖F - P‖ * (σ : Measure (UnitAddTorus d)).real Set.univ :=
        norm_integral_le_of_norm_le_const hb
      _ ≤ ‖F - P‖ * B := mul_le_mul_of_nonneg_left hσ (norm_nonneg _)
      _ < δ * B := mul_lt_mul_of_pos_right (by simpa only [dist_eq_norm] using hFP) hB
      _ = ε / 3 := by dsimp [δ]; field_simp
  filter_upwards [hμ, Metric.tendsto_nhds.mp (hpoly P hP) (ε / 3) (by positivity)]
    with n hn hPn
  have hleft := hdist (μ n) hn
  have hright := hdist ν hν
  rw [dist_comm] at hright
  have ht := dist_triangle (∫ x, F x ∂(μ n : Measure _)) (∫ x, P x ∂(μ n : Measure _))
    (∫ x, F x ∂(ν : Measure _))
  have hs := dist_triangle (∫ x, P x ∂(μ n : Measure _)) (∫ x, P x ∂(ν : Measure _))
    (∫ x, F x ∂(ν : Measure _))
  linarith only [ht, hs, hleft, hPn, hright]

end Phi44.Proofs
