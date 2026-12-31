module

public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.Taylor.PJ1
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The hypotheses of Laplace's estimate for `∫_R exp(-(βf + u + β⁻¹w))`

On `E = EuclideanSpace ℝ ι`, with `f(0) = 0`, `Df(0) = 0`, a positive second Taylor coefficient, `f ≥ c|x|²`
and `u, w` bounded on `R ⊇ ball(0,ρ)`: in the variable `y = x/s` (`β = s⁻²`) the exponent is
`Ys s y = s⁻²f(sy) + u(sy) + s²w(sy) = Y₀ + sY₁ + s²Y₂ + O(s³(1+|y|)⁵)` with the Taylor coefficients
`Y₀ = f₂ + u(0)`, `Y₁ = f₃ + u₁`, `Y₂ = f₄ + u₂ + w(0)` (`tcoef`), and `LapHyp 2` holds (`lapHyp`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open MeasureTheory Finset YMFlow.Lib.Laplace

variable {ι : Type} [Fintype ι]

/-- The Taylor coefficient `(j!)⁻¹ D^j g(0)[y,…,y]`. -/
def tcoef (g : EuclideanSpace ℝ ι → ℝ) (j : ℕ) (y : EuclideanSpace ℝ ι) : ℝ :=
  ((j.factorial : ℝ))⁻¹ * iteratedFDeriv ℝ j g 0 (fun _ => y)

theorem tcoef_smul (g : EuclideanSpace ℝ ι → ℝ) (j : ℕ) (s : ℝ) (y : EuclideanSpace ℝ ι) :
    tcoef g j (s • y) = s ^ j * tcoef g j y := by
  unfold tcoef
  have h : (fun _ : Fin j => s • y) = fun i => (fun _ : Fin j => s) i • (fun _ : Fin j => y) i := rfl
  rw [h, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

theorem tcoef_zero (g : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι) : tcoef g 0 y = g 0 := by
  simp [tcoef]

theorem continuous_tcoef (g : EuclideanSpace ℝ ι → ℝ) (j : ℕ) : Continuous (tcoef g j) := by
  unfold tcoef
  exact continuous_const.mul ((iteratedFDeriv ℝ j g 0).cont.comp (continuous_pi fun _ => continuous_id))

theorem abs_tcoef_le (g : EuclideanSpace ℝ ι → ℝ) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |tcoef g j y| ≤ C * ‖y‖ ^ j := by
  refine ⟨((j.factorial : ℝ))⁻¹ * ‖iteratedFDeriv ℝ j g 0‖, by positivity, fun y => ?_⟩
  unfold tcoef
  rw [abs_mul, abs_of_pos (by positivity), mul_assoc]
  gcongr
  have := (iteratedFDeriv ℝ j g 0).le_opNorm (fun _ => y)
  simpa [Finset.prod_const, Real.norm_eq_abs] using this

/-- The coefficients `Y₀, Y₁, Y₂` of the exponent (zero beyond). -/
def Ylap (f u w : EuclideanSpace ℝ ι → ℝ) (j : ℕ) (y : EuclideanSpace ℝ ι) : ℝ :=
  if j = 0 then tcoef f 2 y + u 0 else if j = 1 then tcoef f 3 y + tcoef u 1 y
  else if j = 2 then tcoef f 4 y + tcoef u 2 y + w 0 else 0

/-- The exponent in the variable `y = x/s`, `β = s⁻²`. -/
def Yscal (f u w : EuclideanSpace ℝ ι → ℝ) (s : ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  (s ^ 2)⁻¹ * f (s • y) + u (s • y) + s ^ 2 * w (s • y)

/-- The region in the variable `y`. -/
def Sscal (R : Set (EuclideanSpace ℝ ι)) (s : ℝ) : Set (EuclideanSpace ℝ ι) := (fun y => s • y) ⁻¹' R

/-- The hypotheses on `f, u, w, R`. -/
structure LapData (f u w : EuclideanSpace ℝ ι → ℝ) (R : Set (EuclideanSpace ℝ ι)) : Prop where
  meas : MeasurableSet R
  cf : ContDiffAt ℝ 5 f 0
  cu : ContDiffAt ℝ 3 u 0
  cw : ContDiffAt ℝ 1 w 0
  f0 : f 0 = 0
  f1 : ∀ y, tcoef f 1 y = 0
  hess : ∃ c : ℝ, 0 < c ∧ ∀ y, c * ‖y‖ ^ 2 ≤ tcoef f 2 y
  ball : ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball 0 ρ ⊆ R
  coer : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ R, c * ‖x‖ ^ 2 ≤ f x
  bdd : ∃ M : ℝ, ∀ x ∈ R, |u x| ≤ M ∧ |w x| ≤ M
  contf : ContinuousOn f R
  contu : ContinuousOn u R
  contw : ContinuousOn w R

/-- Taylor's bound of order `n` at `0` in the form `|g(x) - Σ_{j≤n} tcoef g j x| ≤ C|x|^{n+1}`. -/
theorem taylor_tcoef (g : EuclideanSpace ℝ ι → ℝ) (n : ℕ) (hg : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) g 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ ρ →
      |g x - ∑ j ∈ range (n + 1), tcoef g j x| ≤ C * ‖x‖ ^ (n + 1) := by
  obtain ⟨ρ, hρ, C, hC⟩ := YMFlow.Lib.Taylor.taylor_line g n hg
  refine ⟨ρ, hρ, max C 0, le_max_right _ _, fun x hx => ?_⟩
  refine (hC x hx).trans ?_
  gcongr
  exact le_max_left _ _

end YMFlow.M3.Proofs.VacuumGraphs
