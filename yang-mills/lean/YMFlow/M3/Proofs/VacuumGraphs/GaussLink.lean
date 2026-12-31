module

public import YMFlow.M3.Proofs.VacuumGraphs.LapLog
public import YMFlow.M3.Proofs.VacuumGraphs.GaussRatio
public import YMFlow.M3.Proofs.VacuumGraphs.Moments

/-!
# The coefficient of `β⁻¹` is the graph sum

If `Y₀(y) = ½ yᵀMy + u(0)` with `M` positive definite and `Y₁(y) = Q₁(Py)`, `Y₂(y) = Q₂(Py)` for the vertex
polynomials of `vx`, then `coefLap = E[Q₂ - Q₁²/2]` under `N(0, P M⁻¹ Pᵀ)`, the graph sum with the line
`P M⁻¹ Pᵀ`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open MeasureTheory ProbabilityTheory Finset Matrix YMFlow.Lib.Laplace

variable {ι : Type} [Fintype ι]

theorem tcoef_add {f g : EuclideanSpace ℝ ι → ℝ} {i : ℕ} (hf : ContDiffAt ℝ i f 0) (hg : ContDiffAt ℝ i g 0)
    (y : EuclideanSpace ℝ ι) : tcoef (fun x => f x + g x) i y = tcoef f i y + tcoef g i y := by
  unfold tcoef
  rw [fun_iteratedFDeriv_add_apply hf hg, _root_.add_apply, mul_add]

theorem tcoef_sub_const (f : EuclideanSpace ℝ ι → ℝ) (c : ℝ) {i : ℕ} (hi : i ≠ 0) (hf : ContDiffAt ℝ i f 0)
    (y : EuclideanSpace ℝ ι) : tcoef (fun x => f x - c) i y = tcoef f i y := by
  have e : (fun x => f x - c) = fun x => f x + (fun _ => -c) x := funext fun x => by simp [sub_eq_add_neg]
  rw [e, tcoef_add hf contDiffAt_const]
  unfold tcoef
  rw [iteratedFDeriv_const_of_ne hi]
  simp

variable {σ : Type} [Fintype σ] [DecidableEq σ] (vx : VKind → (d : ℕ) → (Fin d → σ) → ℝ)

omit [DecidableEq σ] in
theorem continuous_vpoly (κ : VKind) (d : ℕ) : Continuous (vpoly vx κ d) := by
  unfold vpoly
  refine continuous_finsetSum _ fun is _ => continuous_const.mul (continuous_finsetProd _ fun t _ => ?_)
  exact (EuclideanSpace.proj (𝕜 := ℝ) (is t)).continuous

omit [DecidableEq σ] in
theorem continuous_Q (vx : VKind → (d : ℕ) → (Fin d → σ) → ℝ) :
    Continuous fun z => Q2 vx z - Q1 vx z ^ 2 / 2 := by
  have h1 : Continuous (Q1 vx) := continuous_finsetSum _ fun a _ => (continuous_vpoly vx _ _).div_const _
  have h2 : Continuous (Q2 vx) := continuous_finsetSum _ fun a _ => (continuous_vpoly vx _ _).div_const _
  exact h2.sub ((h1.pow 2).div_const 2)

variable [DecidableEq ι]

/-- **`coefLap` is the graph sum** with the line `P M⁻¹ Pᵀ`. -/
theorem coefLap_eq_absGraphSum {f u w : EuclideanSpace ℝ ι → ℝ} {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (P : Matrix σ ι ℝ)
    (h0 : ∀ y, tcoef f 2 y = 1 / 2 * (y.ofLp ⬝ᵥ M *ᵥ y.ofLp))
    (h1 : ∀ y, tcoef f 3 y + tcoef u 1 y = Q1 vx (YMFlow.Lib.Gaussian.matCLM P y))
    (h2 : ∀ y, tcoef f 4 y + tcoef u 2 y + w 0 = Q2 vx (YMFlow.Lib.Gaussian.matCLM P y)) :
    coefLap f u w = absGraphSum vx (fun a b => (P * M⁻¹ * Pᵀ) a b) := by
  obtain ⟨Lm, hL⟩ := exists_whiten hM
  have hY0 : ∀ y, Ylap f u w 0 y = 1 / 2 * (y.ofLp ⬝ᵥ M *ᵥ y.ofLp) + u 0 := fun y => by
    simp only [Ylap, if_pos, h0]
  have hY : ∀ y, Ylap f u w 2 y - Ylap f u w 1 y ^ 2 / 2 =
      (fun z => Q2 vx z - Q1 vx z ^ 2 / 2) (YMFlow.Lib.Gaussian.matCLM P y) := fun y => by
    simp only [Ylap, one_ne_zero, two_ne_zero, if_false, if_true, OfNat.ofNat_ne_one]
    rw [h1, h2]
  have hPSD : (P * M⁻¹ * Pᵀ).PosSemidef := by
    have := (hM.inv.posSemidef).mul_mul_conjTranspose_same P
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hSym : ∀ i j, (P * M⁻¹ * Pᵀ) i j = (P * M⁻¹ * Pᵀ) j i := fun i j => by
    have := hPSD.isHermitian.apply j i
    simpa using this
  unfold coefLap Zlap
  simp_rw [hY0, hY]
  rw [ratio_mvGaussian hL P _ (continuous_Q vx) (u 0), expect_eq_absGraphSum vx hPSD hSym]

end YMFlow.M3.Proofs.VacuumGraphs
