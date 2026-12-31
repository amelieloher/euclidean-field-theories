module

public import SigmaModel.Proofs.Entropy.Roots.Pairs
public import SigmaModel.Proofs.Entropy.Roots.FiniteLog
public import SigmaModel.Proofs.Entropy.Roots.LogLimitTools

/-!
# Limit of normalized real-rooted polynomials
P2:L5268–5279, `EntropyRootLogLimit`. Apply the finite paired-root bounds
and pass to the limit in both values and logarithmic Taylor coefficients.
-/

public section

namespace SigmaModel
namespace EntropyRootLogLimit

open Filter Set Finset EntropyRootAnalysis
open scoped Topology

private theorem rotated_product {k : ℕ} (p : Polynomial ℝ) (r : Fin k → ℝ)
    (h : ∀ z : ℂ, Polynomial.aeval z p = ∏ i, (1 - z ^ 2 / (r i : ℂ) ^ 2))
    (z : ℂ) :
    Polynomial.aeval (-Complex.I * z) p =
      ∏ i, (1 + ((1 / r i ^ 2 : ℝ) : ℂ) * z ^ 2) := by
  rw [h]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_pow, neg_sq, Complex.I_sq]
  push_cast
  ring

private theorem limit_positive {ι : Type*} {l : Filter ι} [l.NeBot]
    {v : ι → ℂ} {V : ℂ} (h : Tendsto v l (𝓝 V))
    (hv : ∀ j, v j = (v j).re ∧ 1 ≤ (v j).re) :
    V = V.re ∧ 1 ≤ V.re := by
  have hre := (Complex.continuous_re.tendsto V).comp h
  refine ⟨tendsto_nhds_unique h ?_, ge_of_tendsto hre (Eventually.of_forall fun j => (hv j).2)⟩
  exact ((Complex.continuous_ofReal.tendsto V.re).comp hre).congr (fun j => (hv j).1.symm)

theorem proof : EntropyRootLogLimit.Stmt := by
  intro p F hp hF
  choose k r hr hprod using fun j =>
    EntropyRootPairs.proof (p j) (hp j).1 (hp j).2.1 (hp j).2.2
  let a (j : ℕ) (i : Fin (k j)) : ℝ := 1 / (r j i) ^ 2
  have ha (j : ℕ) (i : Fin (k j)) : 0 ≤ a j i := by dsimp [a]; positivity
  let Q (j : ℕ) (z : ℂ) := ∏ i, (1 + (a j i : ℂ) * z ^ 2)
  let H (z : ℂ) := F (-Complex.I * z)
  let L (j : ℕ) (z : ℂ) := Complex.log (Q j z)
  let G (z : ℂ) := Complex.log (H z)
  have hQeq (j : ℕ) (z : ℂ) : Q j z = Polynomial.aeval (-Complex.I * z) (p j) :=
    (rotated_product (p j) (r j) (hprod j) z).symm
  have hQ : TendstoLocallyUniformly Q H atTop := by
    have h := hF.comp (fun z : ℂ => -Complex.I * z) (by fun_prop)
    simpa only [Function.comp_def, ← hQeq] using h
  have hpoint (z : ℂ) : Tendsto (fun j => Q j z) atTop (𝓝 (H z)) :=
    (tendstoLocallyUniformlyOn_univ.mpr hQ).tendsto_at (mem_univ z)
  have hH0 : H 0 = 1 := by
    apply tendsto_nhds_unique (hpoint 0)
    exact tendsto_const_nhds.congr (fun j => by simp [Q])
  have hdiff (j : ℕ) : Differentiable ℂ (Q j) := by
    have h : Q j = fun z => Polynomial.aeval (-Complex.I * z) (p j) := funext (hQeq j)
    rw [h]
    exact (Polynomial.differentiable_aeval (p j)).comp (by fun_prop :
      Differentiable ℂ (fun z : ℂ => -Complex.I * z))
  have hderiv (n : ℕ) : Tendsto (fun j => iteratedDeriv n (L j) 0) atTop
      (𝓝 (iteratedDeriv n G 0)) :=
    tendsto_iteratedDeriv_log (tendstoLocallyUniformlyOn_univ.mpr hQ) isOpen_univ
      (Eventually.of_forall fun j => (hdiff j).differentiableOn) (mem_univ 0)
      (by rw [hH0]; simp) n
  have hre (n : ℕ) : Tendsto (fun j => (iteratedDeriv n (L j) 0).re) atTop
      (𝓝 (iteratedDeriv n G 0).re) :=
    (Complex.continuous_re.tendsto _).comp (hderiv n)
  have him (n : ℕ) : (iteratedDeriv n G 0).im = 0 := by
    apply tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp (hderiv n))
    refine tendsto_const_nhds.congr (fun j => ?_)
    change (0 : ℝ) = (iteratedDeriv n
      (fun z : ℂ => Complex.log (∏ i, (1 + (a j i : ℂ) * z ^ 2))) 0).im
    rw [product_deriv, Complex.ofReal_im]
  have hpos (t : ℝ) : H t = (H t).re ∧ 1 ≤ (H t).re := by
    apply limit_positive (hpoint t)
    intro j
    obtain ⟨h, hge⟩ := product_real Finset.univ (a j) (fun i _ => ha j i) t
    change Q j t = _ at h
    rw [h, Complex.ofReal_re]
    exact ⟨rfl, hge⟩
  have hlog (t : ℝ) : Tendsto (fun j => Real.log (Q j t).re) atTop
      (𝓝 (Real.log (H t).re)) :=
    ((Complex.continuous_re.tendsto _).comp (hpoint t)).log (by linarith [(hpos t).2])
  refine ⟨him, hpos, ?_, ?_⟩
  · intro t
    apply le_of_tendsto_of_tendsto (hlog t) (((hre 2).mul_const (t ^ 2)).div_const 2)
    exact Eventually.of_forall fun j =>
      product_quadratic Finset.univ (a j) (fun i _ => ha j i) t
  · intro l t
    have hsum : Tendsto (fun j => ∑ n ∈ range (2 * l + 1),
        (iteratedDeriv n (L j) 0).re * t ^ n / (n.factorial : ℝ)) atTop
        (𝓝 (∑ n ∈ range (2 * l + 1), (iteratedDeriv n G 0).re * t ^ n /
          (n.factorial : ℝ))) :=
      tendsto_finsetSum _ fun n _ => ((hre n).mul_const _).div_const _
    apply le_of_tendsto_of_tendsto ((hlog t).sub hsum).abs
      (((hre (2 * l + 2)).abs.mul_const _).div_const _)
    exact Eventually.of_forall fun j =>
      product_remainder Finset.univ (a j) (fun i _ => ha j i) t l

end EntropyRootLogLimit
end SigmaModel
