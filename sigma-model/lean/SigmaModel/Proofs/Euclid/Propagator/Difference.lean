module

public import SigmaModel.Statements.Euclid.Coupling
public import SigmaModel.Proofs.Euclid.Propagator.Exists
public import SigmaModel.Proofs.Euclid.Propagator.Pairing
public import SigmaModel.Proofs.Euclid.Inverse.Hessian

/-!
# Duhamel identity for the propagator (P2:L2579)
-/

public section

namespace SigmaModel

open Finset

noncomputable section

/-- The equation in the initial-time variable follows by reversing the continuous
path and pairing the resulting backward solution with each forward column. -/
theorem EuclidPropagator.hasDerivAt_start
    {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {d : ℕ}
    {V : EuclidCoords ι d → ℝ} {γ : ℝ} {Y : Ω → ℝ → EuclidCoords ι d}
    {H : EuclidPropagator Ω ι d} (hV : EuclidPotential V γ)
    (hH : H.IsSolution V Y) (ξ : Ω) (hy : Continuous (Y ξ))
    (t s : ℝ) (c e : EuclidCoord ι d) :
    HasDerivAt (fun s => H ξ t s c e)
      (∑ k, H ξ t s c k * euclidHess V (Y ξ s) k e) s := by
  let Z : Unit → ℝ → EuclidCoords ι d := fun _ r => Y ξ (-r)
  have hz : Continuous (fun r : ℝ => Y ξ (-r)) := hy.comp continuous_neg
  obtain ⟨J,hJ⟩ := EuclidPropagatorExists.proof d γ V Z hV
    (hz.measurable.comp measurable_snd) (fun _ => hz)
  let U := fun (r : ℝ) (i j : EuclidCoord ι d) => J () (-r) (-t) i j
  have hd (r : ℝ) (i j : EuclidCoord ι d) :
      HasDerivAt (fun r => U r i j) (∑ k, euclidHess V (Y ξ r) i k * U r k j) r := by
    have h := (hJ.2.2 () (-t) (-r) i j).comp r (hasDerivAt_neg r)
    simpa [U, Z, Function.comp_def] using h
  have heq (r : ℝ) (i j : EuclidCoord ι d) : H ξ t r i j = U r j i := by
    have hp := LinearODE.conserved_pairing (fun v => euclidHess V (Y ξ v))
      (fun v k => U v k i) (fun v k => H ξ v r k j)
      (fun v k l => EuclidInverse.hess_symm hV.2.1 _ _ _)
      (fun v k => hd v k i) (fun v k => hH.2.2 ξ r v k j) r t
    have hUt (k : EuclidCoord ι d) : U t k i = if k = i then 1 else 0 := by
      simp [U, hJ.2.1, Matrix.one_apply]
    simp only [hH.2.1, Matrix.one_apply, hUt, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at hp
    exact hp.symm
  have h := hd s e c
  have hfun : (fun r => H ξ t r c e) = fun r => U r e c := by
    funext r
    exact heq r c e
  rw [hfun]
  convert h using 1
  apply sum_congr rfl
  intro k _
  rw [heq s c k, EuclidInverse.hess_symm hV.2.1 (Y ξ s) k e]
  ring

theorem EuclidPropagatorDifference.proof : EuclidPropagatorDifference.Stmt := by
  intro ι Ω _ _ _ d γ W V X Y G H hW hV hc hG hH ξ s t hst c e
  let u := fun r i => H ξ t r c i
  let v := fun r i => G ξ r s i e
  let a := fun r => euclidHess V (Y ξ r)
  let b := fun r => euclidHess W (X ξ r)
  have hu (r : ℝ) (i : EuclidCoord ι d) :
      HasDerivAt (fun r => u r i) (∑ k, u r k * a r k i) r :=
    EuclidPropagator.hasDerivAt_start hV hH ξ (hc ξ).2 t r c i
  have hv (r : ℝ) (i : EuclidCoord ι d) :
      HasDerivAt (fun r => v r i) (-(∑ k, b r i k * v r k)) r :=
    hG.2.2 ξ s r i e
  have hd := LinearODE.product_derivative a b u v hu hv
  have hcont : Continuous (fun r => ∑ i, ∑ k, u r i * (a r i k - b r i k) * v r k) := by
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro k _
    exact ((continuous_iff_continuousAt.mpr (fun r => (hu r i).continuousAt)).mul
      (((hV.continuous_hess i k).comp (hc ξ).2).sub
        ((hW.continuous_hess i k).comp (hc ξ).1))).mul
      (continuous_iff_continuousAt.mpr fun r => (hv r k).continuousAt)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := s) (b := t) (fun r _ => hd r) (hcont.intervalIntegrable _ _)
  have h₁ (i : EuclidCoord ι d) : u t i = if c = i then 1 else 0 := by
    simp [u, hH.2.1, Matrix.one_apply]
  have h₂ (i : EuclidCoord ι d) : v s i = if i = e then 1 else 0 := by
    simp [v, hG.2.1, Matrix.one_apply]
  simp only [h₁, h₂, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero,
    sum_ite_eq, sum_ite_eq', mem_univ, ite_true] at hint
  change u s e - v t c = -(∫ r in s..t, ∑ i, ∑ k, u r i * (a r i k - b r i k) * v r k)
  linarith

end

end SigmaModel

