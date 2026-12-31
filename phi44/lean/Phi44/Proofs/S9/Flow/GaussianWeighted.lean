module

public import Phi44.Defs.S7.ReferenceLaw
public import Phi44.Proofs.S9.Flow.PeriodicScore
import Phi44.Proofs.S9.Flow.WeightedLimit
public import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Tactic.FunProp

/-!
# Weighted weak convergence of the Gaussian reference laws

Finite-coordinate Fourier expectations depend on finitely many entries of
the covariance matrix. The tightness argument then gives the weighted
weak limit used at paper line 2934.
-/

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped Matrix Topology

namespace Phi44.Proofs

variable [MeasurableSpace (lp (fun _ : Site => ℝ) 1)] [BorelSpace (lp (fun _ : Site => ℝ) 1)]

private theorem refLaw_fourier {b m N : ℕ} [NeZero b] [NeZero N]
    {ν t : ℝ} (hC : (refCov b m N ν t).PosSemidef) {w : Site → ℝ}
    (hw : Summable (fun i => |w i|)) (s : Finset Site) (a : Site → ℝ) :
    (∫ x : (lp (fun _ : Site => ℝ) 1), Complex.exp ((↑(∑ i ∈ s, a i * x i) : ℂ) * Complex.I)
      ∂((refLaw b m N ν t).map (criticalFlow_periodicField w hw))) =
    Complex.exp (-(↑(∑ i ∈ s, ∑ j ∈ s,
      (a i * w i) * refCov b m N ν t ((fun x : Site => (fun k => (x k : ZMod N))) i) ((fun x : Site => (fun k => (x k : ZMod N))) j) * (a j * w j)) : ℂ) / 2) := by
  classical
  let A (k : TorusSite N) := ∑ i ∈ s, if (fun x : Site => (fun k => (x k : ZMod N))) i = k then a i * w i else 0
  let v : EuclideanSpace ℝ (TorusSite N) := toLp 2 A
  have hsum (f : TorusSite N → ℝ) :
      ∑ k, A k * f k = ∑ i ∈ s, (a i * w i) * f ((fun x : Site => (fun k => (x k : ZMod N))) i) := by
    simp only [A, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by simp
  have hsum' (f : TorusSite N → ℝ) :
      ∑ k, f k * A k = ∑ i ∈ s, f ((fun x : Site => (fun k => (x k : ZMod N))) i) * (a i * w i) := by
    simpa only [mul_comm] using hsum f
  have hQ : v ⬝ᵥ refCov b m N ν t *ᵥ v =
      ∑ i ∈ s, ∑ j ∈ s, (a i * w i) *
        refCov b m N ν t ((fun x : Site => (fun k => (x k : ZMod N))) i) ((fun x : Site => (fun k => (x k : ZMod N))) j) * (a j * w j) := by
    change (∑ k, A k * (∑ l, refCov b m N ν t k l * A l)) = _
    rw [hsum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hsum', Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  have hm := (criticalFlow_periodicField_continuous (N := N) hw).measurable
  rw [refLaw, Measure.map_map hm (by fun_prop), integral_map (hm.comp (by fun_prop)).aemeasurable]
  · have he (z : EuclideanSpace ℝ (TorusSite N)) :
        ∑ i ∈ s, a i * criticalFlow_periodicField w hw (ofLp z) i = inner ℝ z v := by
      rw [PiLp.inner_apply]
      change (∑ i ∈ s, a i * (w i * z ((fun x : Site => (fun k => (x k : ZMod N))) i))) = ∑ k, A k * z k
      rw [hsum]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    simp_rw [Function.comp_apply, he]
    rw [← charFun_apply, charFun_multivariateGaussian hC, hQ, inner_zero_right]
    simp [neg_div]
  · have hc : Continuous (fun x : (lp (fun _ : Site => ℝ) 1) => ∑ i ∈ s, a i * x i) :=
      continuous_finsetSum _ fun i _ =>
        continuous_const.mul (lp.evalCLM ℝ (fun _ : Site => ℝ) 1 i).continuous
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hc).mul
      continuous_const)).aestronglyMeasurable

/-- Entrywise convergence of the Gaussian covariance and tightness of the
weighted periodizations give weak convergence on the weighted field space. -/
public theorem criticalFlow_gaussianWeighted_limit {b : ℕ} [NeZero b] (m : ℕ)
    {N : ℕ → ℕ} [∀ n, NeZero (N n)] {ν t : ℕ → ℝ}
    (hC : ∀ n, (refCov b m (N n) (ν n) (t n)).PosSemidef)
    {w : Site → ℝ} (hw : Summable (fun i => |w i|))
    (μ : ℕ → ProbabilityMeasure (lp (fun _ : Site => ℝ) 1))
    (hμ : ∀ n, (μ n : Measure (lp (fun _ : Site => ℝ) 1)) =
      (refLaw b m (N n) (ν n) (t n)).map (criticalFlow_periodicField w hw))
    (hT : IsTightMeasureSet (range fun n => (μ n : Measure (lp (fun _ : Site => ℝ) 1))))
    (hlim : ∀ i j : Site, ∃ l : ℝ, Tendsto (fun n =>
      refCov b m (N n) (ν n) (t n) ((fun x : Site => (fun k => (x k : ZMod (N n)))) i) ((fun x : Site => (fun k => (x k : ZMod (N n)))) j)) atTop (𝓝 l)) :
    ∃ ξ : ProbabilityMeasure (lp (fun _ : Site => ℝ) 1), Tendsto μ atTop (𝓝 ξ) := by
  classical
  apply criticalFlow_weightedLimit μ hT
  intro s a
  choose L hL using hlim
  have h := tendsto_finsetSum s fun i _ => tendsto_finsetSum s fun j _ =>
    ((hL i j).const_mul (a i * w i)).mul_const (a j * w j)
  have h' := Complex.continuous_exp.continuousAt.tendsto.comp
    (((Complex.continuous_ofReal.continuousAt.tendsto.comp h).neg).div_const 2)
  refine ⟨_, h'.congr fun n => ?_⟩
  rw [hμ n, refLaw_fourier (hC n) (w := w) hw s a]
  rfl

end Phi44.Proofs
