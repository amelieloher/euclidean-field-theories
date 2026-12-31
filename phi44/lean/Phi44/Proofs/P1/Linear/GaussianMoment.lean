module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Fourth moments from scalar Gaussian projections

Only the laws of the individual basis projections are needed. Summing their
squares in (L²) bounds the fourth moment of the Hilbert norm.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace

namespace Phi44.Proofs.Linear

variable {Ω ι H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

public noncomputable def standardFourth : ℝ := ∫ x, x ^ 4 ∂gaussianReal 0 1

public theorem standardFourth_nonneg : 0 ≤ standardFourth :=
  integral_nonneg fun x => by positivity

private theorem gaussianFourth {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) :
    MemLp (fun ω => X ω ^ 2) 2 P ∧
      (∫ ω, X ω ^ 4 ∂P) = standardFourth * (v : ℝ) ^ 2 := by
  have h4 : MemLp X 4 P := hX.memLp (memLp_id_gaussianReal' 4 (by norm_num))
  have hi : Integrable (fun ω => X ω ^ 4) P := by
    have hn (ω : Ω) : 0 ≤ X ω ^ 4 := by positivity
    simpa only [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (hn _)] using
      h4.integrable_norm_pow (p := 4) (by norm_num)
  refine ⟨(memLp_two_iff_integrable_sq (hX.aemeasurable.pow_const 2).aestronglyMeasurable).mpr ?_, ?_⟩
  · simpa only [← pow_mul, Nat.reduceMul] using hi
  · let Q := gaussianReal 0 1
    let a := Real.sqrt (v : ℝ)
    have hstd : HasLaw (id : ℝ → ℝ) Q Q := ⟨measurable_id.aemeasurable, Measure.map_id⟩
    have ha : a ^ 2 = (v : ℝ) := Real.sq_sqrt v.coe_nonneg
    have hscale : HasLaw (fun x : ℝ => a * x) (gaussianReal 0 v) Q := by
      have h := gaussianReal_const_mul hstd a
      rw [mul_zero, mul_one] at h
      have hv : NNReal.mk (a ^ 2) (sq_nonneg a) = v := NNReal.eq ha
      rw [hv] at h
      exact h
    have hx4 : (∫ ω, X ω ^ 4 ∂P) = ∫ x, x ^ 4 ∂gaussianReal 0 v :=
      hX.integral_comp (f := fun x : ℝ => x ^ 4) (by fun_prop)
    have hs4 : (∫ x, (a * x) ^ 4 ∂Q) = ∫ x, x ^ 4 ∂gaussianReal 0 v :=
      hscale.integral_comp (f := fun x : ℝ => x ^ 4) (by fun_prop)
    rw [hx4, ← hs4]
    simp only [mul_pow, integral_const_mul, Q, standardFourth]
    rw [show a ^ 4 = (v : ℝ) ^ 2 by rw [← ha]; ring, mul_comm]

/-- Fourth moment bound for a Hilbert-valued variable whose basis projections are centred Gaussian. -/
public theorem hilbert_gaussian_fourth_bound [Countable ι] (b : HilbertBasis ι ℝ H)
    (Z : Ω → H) (v : ι → ℝ≥0) (hv : Summable fun i => (v i : ℝ))
    (hZ : ∀ i, HasLaw (fun ω => ⟪b i, Z ω⟫_ℝ) (gaussianReal 0 (v i)) P) :
    ∃ C ≥ (0 : ℝ), C = standardFourth ∧ Integrable (fun ω => ‖Z ω‖ ^ 4) P ∧
      (∫ ω, ‖Z ω‖ ^ 4 ∂P) ≤ C * (∑' i, (v i : ℝ)) ^ 2 := by
  let X (i : ι) (ω : Ω) : ℝ := ⟪b i, Z ω⟫_ℝ
  let S (i : ι) : Lp ℝ 2 P := (gaussianFourth (hZ i)).1.toLp (fun ω => X i ω ^ 2)
  have hS (i : ι) : ‖S i‖ ^ 2 = standardFourth * (v i : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← (gaussianFourth (hZ i)).2]
    apply integral_congr_ae
    filter_upwards [(gaussianFourth (hZ i)).1.coeFn_toLp] with ω hω
    change S i ω = X i ω ^ 2 at hω
    rw [hω, Real.inner_apply]
    ring
  have hn (i : ι) : ‖S i‖ = Real.sqrt standardFourth * (v i : ℝ) := by
    have he : ‖S i‖ ^ 2 = (Real.sqrt standardFourth * (v i : ℝ)) ^ 2 := by
      rw [hS, mul_pow, Real.sq_sqrt standardFourth_nonneg]
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp he) with h | h
    · exact h
    · linarith [norm_nonneg (S i), mul_nonneg (Real.sqrt_nonneg standardFourth) (v i).coe_nonneg]
  have hsum : Summable (fun i => ‖S i‖) := by
    simp_rw [hn]
    exact hv.mul_left _
  have hae : (fun ω => (∑' i, S i : Lp ℝ 2 P) ω) =ᵐ[P] fun ω => ‖Z ω‖ ^ 2 := by
    have h := Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.2 hsum)
    have hSae : ∀ᵐ ω ∂P, ∀ i, S i ω = X i ω ^ 2 :=
      ae_all_iff.mpr fun i => (gaussianFourth (hZ i)).1.coeFn_toLp
    filter_upwards [h, hSae] with ω hω hs
    have hp := b.hasSum_inner_mul_inner (Z ω) (Z ω)
    simp_rw [hs] at hω
    rw [real_inner_self_eq_norm_sq] at hp
    have he (i : ι) : ⟪Z ω, b i⟫_ℝ * ⟪b i, Z ω⟫_ℝ = X i ω ^ 2 := by
      simp only [X, real_inner_comm (Z ω), pow_two]
    simp_rw [he] at hp
    exact hω.unique hp
  have hI := ((Lp.memLp (∑' i, S i)).ae_eq hae).integrable_sq
  refine ⟨standardFourth, standardFourth_nonneg, rfl,
    by simpa only [← pow_mul, Nat.reduceMul] using hI, ?_⟩
  have heq : (∫ ω, ‖Z ω‖ ^ 4 ∂P) = ‖∑' i, S i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hae] with ω hω
    rw [hω, Real.inner_apply]
    ring
  rw [heq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_tsum_le_tsum_norm hsum) 2).trans_eq ?_
  simp_rw [hn, tsum_mul_left, mul_pow, Real.sq_sqrt standardFourth_nonneg]

end Phi44.Proofs.Linear
