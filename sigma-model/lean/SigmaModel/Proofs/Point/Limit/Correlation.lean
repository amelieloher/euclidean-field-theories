module

public import SigmaModel.Proofs.Point.Limit.LocalHeat

/-! PointCorrelationLimit, L458–L463 and L7800–L7848. -/

public section

open MeasureTheory Filter
open scoped Topology InnerProductSpace

namespace SigmaModel

private theorem correlation_of_local (h : PointLocalHeatLimit.Stmt) :
    PointCorrelationLimit.Stmt := by
  intro n hn β hβ μ hμprob hμ l x y τ hτ
  classical
  unfold corrHarmonic
  apply tendsto_finsetSum
  intro i _
  let A : Finset (Site 0 0) := {x, y}
  let a : A := ⟨x, by simp [A]⟩
  let b : A := ⟨y, by simp [A]⟩
  let F : Config A n → ℂ := fun r => (harmonic l (r b : Amb n) i : ℝ)
  let G : Config A n → ℂ := fun r => (harmonic l (r a : Amb n) i : ℝ)
  have hm (z : A) : Measurable
      (fun r : Config A n => ((harmonic l (r z : Amb n) i : ℝ) : ℂ)) := by
    have h1 : Measurable fun r : Config A n => (r z : Amb n) := by fun_prop
    have h2 : Measurable fun T : Tensor n l => T i := by fun_prop
    exact Complex.measurable_ofReal.comp (h2.comp ((measurable_harmonic l).comp h1))
  have hb : ∃ M : ℝ, ∀ r, ‖F r‖ + ‖G r‖ ≤ M := by
    refine ⟨2, fun r => ?_⟩
    have h1 := (PiLp.norm_apply_le (harmonic l (r b : Amb n)) i).trans
      (norm_harmonic_le l (r b : Amb n))
    have h2 := (PiLp.norm_apply_le (harmonic l (r a : Amb n)) i).trans
      (norm_harmonic_le l (r a : Amb n))
    dsimp [F, G]
    rw [Complex.norm_real, Complex.norm_real]
    linarith
  let f := harmonicL2 μ l y i
  let g := harmonicL2 μ l x i
  have (R : ℕ) : IsProbabilityMeasure (torusLaw β (R + 3) (R + 3) n) :=
    isProbabilityMeasure_torusLaw (by omega) β _ _
  let fR (R : ℕ) := harmonicL2 (torusLaw β (R + 3) (R + 3) n) l (toTorus (R + 3) y) i
  let gR (R : ℕ) := harmonicL2 (torusLaw β (R + 3) (R + 3) n) l (toTorus (R + 3) x) i
  have hh := h n hn β hβ μ hμ A F G (hm b) (hm a) hb f g
    (MemLp.coeFn_toLp _) (MemLp.coeFn_toLp _) fR gR
    (fun R => MemLp.coeFn_toLp _) (fun R => MemLp.coeFn_toLp _) τ hτ
  have ht : Tendsto (fun R => ⟪gR R, heat (torusLaw β (R + 3) (R + 3) n) τ (fR R)⟫_ℂ)
      atTop (𝓝 ⟪g, heat μ τ f⟫_ℂ) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hh (ε / 2) (by positivity)] with R hR
    rw [dist_eq_norm]
    exact (hR τ ⟨hτ, le_rfl⟩).trans_lt (by linarith)
  exact Complex.continuous_re.continuousAt.tendsto.comp ht

theorem PointCorrelationLimit.proof_of (h : PointFreeHeatApprox.Stmt) :
    PointCorrelationLimit.Stmt :=
  correlation_of_local (PointLocalHeatLimit.proof_of h)

end SigmaModel
