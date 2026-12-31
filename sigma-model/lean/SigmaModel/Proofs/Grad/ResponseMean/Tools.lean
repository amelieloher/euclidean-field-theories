module

public import SigmaModel.Defs.Euclid.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# GradResponseMean: general facts
P2:L3169. Testing the weak first Witten equation against constants removes the Dirichlet term.
The other two facts bound an integral against a probability measure by `L²` norms. None of
them has a hypothesis of the gradient part.
-/

public section

namespace SigmaModel.GradResponseMean

open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal NNReal

variable {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The mean of a square integrable function is at most its `L²` norm. -/
theorem norm_integral_le_euclidLp [IsProbabilityMeasure μ] {f : Ω → F} (hf : MemLp f 2 μ) :
    ‖∫ z, f z ∂μ‖ ≤ euclidLp μ 2 f := by
  refine (norm_integral_le_integral_norm f).trans ?_
  rw [integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (p := 1) (q := 2) one_le_two)

/-- The Cauchy–Schwarz inequality for two square integrable functions. -/
theorem abs_integral_mul_le_euclidLp {f h : Ω → ℝ} (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) :
    |∫ z, f z * h z ∂μ| ≤ euclidLp μ 2 f * euclidLp μ 2 h := by
  have e : ∫ z, f z * h z ∂μ = ⟪hf.toLp f, hh.toLp h⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with z h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [e]
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [Lp.norm_toLp, Lp.norm_toLp]
  rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

omit [DecidableEq ι] in
private theorem jets_const (a : ℝ) :
    Bg.HasPolynomialJets (fun _ : EuclidCoords ι d => a) := by
  refine ⟨contDiff_const, fun r => ⟨|a|, 0, abs_nonneg _, fun z => ?_⟩⟩
  rw [pow_zero, mul_one]
  rcases r with _ | r
  · simp
  · rw [iteratedFDeriv_const_of_ne r.succ_ne_zero]
    simp

/-- The first Witten equation, tested against the constant in the coordinate `c`: the
Dirichlet term vanishes and the mean of the Hessian applied to the solution is the mean of
the source (P2:L3169–3171). -/
theorem integral_hess_mul_of_solves {b : ℝ} {W : EuclidCoords ι d → ℝ}
    {f r : EuclidCoords ι d → EuclidCoords ι d}
    {dr : EuclidCoords ι d → EuclidIndex ι d 1 → EuclidCoord ι d → ℝ}
    (h : EuclidSolves (j := 1) b W (fun z A => f z (A 0)) (fun z A => r z (A 0)) dr)
    (c : EuclidCoord ι d) :
    ∫ z, ∑ e, Bg.coordDeriv e (Bg.coordDeriv c W) z * r z e ∂euclidLaw b W =
      ∫ z, f z c ∂euclidLaw b W := by
  obtain ⟨-, -, heq⟩ := h
  set v : EuclidCoords ι d → EuclidTensor ι d 1 :=
    fun _ A => if A = fun _ => c then 1 else 0 with hv
  have he := heq v fun A => jets_const _
  have hd (z : EuclidCoords ι d) (A : EuclidIndex ι d 1) (a : EuclidCoord ι d) :
      Bg.coordDeriv a (fun t => v t A) z = 0 := by
    simp [Bg.coordDeriv, hv]
  have hsum (z : EuclidCoords ι d) (u : EuclidIndex ι d 1 → ℝ) :
      ∑ A, u A * v z A = u fun _ => c := by
    simp [hv, mul_ite]
  have hmass (z : EuclidCoords ι d) :
      euclidMass W z (fun A : EuclidIndex ι d 1 => r z (A 0)) (fun _ => c) =
        ∑ e, Bg.coordDeriv e (Bg.coordDeriv c W) z * r z e := by
    unfold euclidMass
    rw [Fin.sum_univ_one]
    refine sum_congr rfl fun e _ => ?_
    change Bg.coordDeriv e (Bg.coordDeriv c W) z *
      r z (Function.update (fun _ : Fin 1 => c) 0 e 0) = _
    rw [Function.update_self]
  simp only [hd, mul_zero, sum_const_zero, zero_add] at he
  have h1 (z : EuclidCoords ι d) :
      ∑ A, euclidMass W z (fun A : EuclidIndex ι d 1 => r z (A 0)) A * v z A =
        ∑ e, Bg.coordDeriv e (Bg.coordDeriv c W) z * r z e :=
    (hsum z _).trans (hmass z)
  have h2 (z : EuclidCoords ι d) : ∑ A : EuclidIndex ι d 1, f z (A 0) * v z A = f z c :=
    hsum z _
  simp only [h1, h2] at he
  exact he

end SigmaModel.GradResponseMean
