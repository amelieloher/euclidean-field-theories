module

public import SigmaModel.Proofs.Euclid.Pair.Blocks
public import SigmaModel.Proofs.Euclid.Propagator.Difference
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Response comparison along two synchronous paths
P2:L2579–2586. Transposed Duhamel identity and block estimates.
-/

public section

open MeasureTheory Finset
open scoped Matrix

namespace SigmaModel.EuclidPair

noncomputable section

variable {ι : Type} [Fintype ι] {d : ℕ}

theorem vecMul_site_le (A : Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ)
    (L : ι → ι → ℝ) (hL : ∀ x y, 0 ≤ L x y)
    (hA : ∀ x y (v w : Fin d → ℝ),
      |∑ k, ∑ l, v k * A (x,k) (y,l) * w l| ≤
        L x y * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ *
          ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖)
    (f : EuclidCoords ι d) (x : ι) :
    ‖euclidSite (f ᵥ* A) x‖ ≤ ∑ y, L y x * ‖euclidSite f y‖ := by
  convert transpose_site_le A L hL hA f x using 2
  ext c
  change (f ᵥ* A) (x,c) = ∑ e, A e (x,c) * f e
  simp [Matrix.vecMul, dotProduct, mul_comm]

theorem hs_vecMul_site_le (A : Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ)
    (f : EuclidCoords ι d) (x : ι) :
    ‖euclidSite (f ᵥ* A) x‖ ≤ ∑ y,
      ‖(WithLp.toLp 2 (fun kl : Fin d × Fin d => A (y,kl.1) (x,kl.2)) :
        EuclideanSpace ℝ (Fin d × Fin d))‖ * ‖euclidSite f y‖ :=
  vecMul_site_le A _ (fun _ _ => norm_nonneg _) (fun y z => hs_bilinear
    (fun k l => A (y,k) (z,l))) f x

/-- The response term with a Hessian difference between two propagators. -/
theorem triple_vecMul_bound
    (G H D : Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ)
    (L K : ι → ι → ℝ) (hL : ∀ x y, 0 ≤ L x y) (hK : ∀ x y, 0 ≤ K x y)
    (hG : ∀ x y (v w : Fin d → ℝ),
      |∑ k, ∑ l, v k * G (x,k) (y,l) * w l| ≤
        L x y * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ *
          ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖)
    (hH : ∀ x y (v w : Fin d → ℝ),
      |∑ k, ∑ l, v k * H (x,k) (y,l) * w l| ≤
        K x y * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ *
          ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖)
    (f : EuclidCoords ι d) (x : ι) :
    ‖euclidSite (f ᵥ* H ᵥ* D ᵥ* G) x‖ ≤
      ∑ y, ∑ z, ∑ k, L y x * K k z *
        ‖(WithLp.toLp 2 (fun kl : Fin d × Fin d => D (z,kl.1) (y,kl.2)) :
          EuclideanSpace ℝ (Fin d × Fin d))‖ * ‖euclidSite f k‖ := by
  refine (vecMul_site_le G L hL hG _ x).trans ?_
  refine sum_le_sum fun y _ => ?_
  refine (mul_le_mul_of_nonneg_left (hs_vecMul_site_le D (f ᵥ* H) y) (hL y x)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (vecMul_site_le H K hK hH f z)
    (mul_nonneg (hL y x) (norm_nonneg _))).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by ring

variable [DecidableEq ι]

/-- Duhamel on a source that is held fixed at the terminal time. -/
theorem source_duhamel {Ω : Type} [MeasurableSpace Ω]
    {γ : ℝ} {W V : EuclidCoords ι d → ℝ}
    (hW : EuclidPotential W γ) (hV : EuclidPotential V γ)
    {X Y : Ω → ℝ → EuclidCoords ι d} (hc : ∀ ξ, Continuous (X ξ) ∧ Continuous (Y ξ))
    {G H : EuclidPropagator Ω ι d} (hG : G.IsSolution W X) (hH : H.IsSolution V Y)
    (ξ : Ω) (t : ℝ) (ht : 0 ≤ t) (f : EuclidCoords ι d) (x : ι) :
    euclidSite (f ᵥ* H ξ t 0 - f ᵥ* G ξ t 0) x =
      -(∫ r in (0 : ℝ)..t, euclidSite
        (f ᵥ* H ξ t r ᵥ* (euclidHess V (Y ξ r) - euclidHess W (X ξ r)) ᵥ*
          G ξ r 0) x) := by
  let D : ℝ → Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ := fun r =>
    euclidHess V (Y ξ r) - euclidHess W (X ξ r)
  have h₁ (i j : EuclidCoord ι d) : Continuous (fun r => H ξ t r i j) :=
    continuous_iff_continuousAt.mpr fun r =>
      (EuclidPropagator.hasDerivAt_start hV hH ξ (hc ξ).2 t r i j).continuousAt
  have h₂ (i j : EuclidCoord ι d) : Continuous (fun r => G ξ r 0 i j) :=
    continuous_iff_continuousAt.mpr fun r => (hG.2.2 ξ 0 r i j).continuousAt
  have hD (i j : EuclidCoord ι d) : Continuous (fun r => D r i j) :=
    ((hV.continuous_hess i j).comp (hc ξ).2).sub ((hW.continuous_hess i j).comp (hc ξ).1)
  let F (c e : EuclidCoord ι d) (r : ℝ) :=
    ∑ i, ∑ k, H ξ t r c i * D r i k * G ξ r 0 k e
  have hF (c e : EuclidCoord ι d) : Continuous (F c e) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
      ((h₁ c i).mul (hD i k)).mul (h₂ k e)
  have heq (r : ℝ) (e : EuclidCoord ι d) :
      (f ᵥ* H ξ t r ᵥ* D r ᵥ* G ξ r 0) e = ∑ c, f c * F c e r := by
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
    simp only [Matrix.vecMul, Matrix.mul_apply, dotProduct, F, mul_sum]
    apply sum_congr rfl
    intro c _
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    ring
  have hC : Continuous (fun r => euclidSite (f ᵥ* H ξ t r ᵥ* D r ᵥ* G ξ r 0) x) := by
    unfold euclidSite
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro k
    simp only [heq]
    exact continuous_finsetSum _ fun c _ => continuous_const.mul (hF c (x,k))
  ext k
  change (f ᵥ* H ξ t 0) (x,k) - (f ᵥ* G ξ t 0) (x,k) =
    -(∫ r in (0 : ℝ)..t, euclidSite (f ᵥ* H ξ t r ᵥ* D r ᵥ* G ξ r 0) x) k
  have hLin := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) k).intervalIntegral_comp_comm
    (hC.intervalIntegrable (μ := volume) 0 t)
  simp only [PiLp.proj_apply] at hLin
  rw [← hLin]
  simp only [euclidSite, heq]
  rw [intervalIntegral.integral_finsetSum (f := fun c r => f c * F c (x,k) r)
    (fun c _ => (continuous_const.mul (hF c (x,k))).intervalIntegrable 0 t)]
  simp only [intervalIntegral.integral_const_mul, Matrix.vecMul, dotProduct, ← sum_neg_distrib,
    ← mul_neg, ← mul_sub, ← sum_sub_distrib]
  exact sum_congr rfl fun c _ => congrArg (fun r => f c * r)
    (EuclidPropagatorDifference.proof d γ W V X Y G H hW hV hc hG hH ξ 0 t ht c (x,k))

end

end SigmaModel.EuclidPair
