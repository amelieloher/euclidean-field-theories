module

public import SigmaModel.Statements.Euclid.Flow
public import SigmaModel.Proofs.Euclid.Inverse.Conjugation
public import SigmaModel.Proofs.Euclid.Propagator.Energy

/-!
# Weighted propagator bound (P2:L2566–2569)
-/

public section

namespace SigmaModel

open Finset
open scoped BigOperators

noncomputable section

private theorem abs_dot_le {I : Type*} [Fintype I] (v u : I → ℝ) :
    |∑ i, v i * u i| ≤ ‖(WithLp.toLp 2 v : EuclideanSpace ℝ I)‖ *
      Real.sqrt (∑ i, u i ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq (R := ℝ) univ v u
  rw [← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)] at h
  have hn : 0 ≤ ∑ i, u i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hp : 0 ≤ ‖(WithLp.toLp 2 v : EuclideanSpace ℝ I)‖ *
      Real.sqrt (∑ i, u i ^ 2) := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  apply abs_le_of_sq_le_sq _ hp
  rw [mul_pow, Real.sq_sqrt hn]
  exact h

private theorem bound_of_conjugation {ι Ω : Type} [Fintype ι] [DecidableEq ι]
    [PseudoMetricSpace ι] [MeasurableSpace Ω] (d : ℕ) (γ a M : ℝ)
    (W : EuclidCoords ι d → ℝ) (B : ι → ι → ℝ)
    (X : Ω → ℝ → EuclidCoords ι d) (G : EuclidPropagator Ω ι d)
    (hc : EuclidConjugation.Stmt) (hW : EuclidPotential W γ)
    (hB : EuclidRange W B a M) (hG : G.IsSolution W X)
    (ξ : Ω) (s t : ℝ) (hst : s ≤ t) (x y : ι) (v w : Fin d → ℝ) :
    |∑ k, ∑ l, v k * G ξ t s (x,k) (y,l) * w l| ≤
      Real.exp (-γ * (t-s) / 2 - euclidRate γ a M * dist x y) *
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ *
      ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖ := by
  let r := euclidRate γ a M
  let p := fun z : ι => r * dist z y
  have hr : 0 ≤ r := le_min hB.1.le (Real.sqrt_nonneg _)
  have hp (i j : ι) : |p i - p j| ≤ r * dist i j := by
    dsimp [p]
    rw [← mul_sub, abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le i j y) hr
  let u := fun (τ : ℝ) (c : EuclidCoord ι d) =>
    Real.exp (p c.1) * ∑ l, G ξ τ s c (y,l) * w l
  let q := fun (τ : ℝ) (c : EuclidCoord ι d) =>
    -(∑ e, Real.exp (p c.1 - p e.1) * euclidHess W (X ξ τ) c e * u τ e)
  have hd (τ : ℝ) (c : EuclidCoord ι d) :
      HasDerivAt (fun τ => u τ c) (q τ c) τ := by
    convert (HasDerivAt.fun_sum (u := (univ : Finset (Fin d)))
      (fun l _ => (hG.2.2 ξ s τ c (y,l)).mul_const (w l))).const_mul
        (Real.exp (p c.1)) using 1
    dsimp [q,u]
    simp only [Real.exp_sub, neg_mul, sum_neg_distrib, mul_sum, sum_mul]
    let F : EuclidCoord ι d → Fin d → ℝ := fun e l => G ξ τ s e (y,l)
    change -(∑ e, ∑ l, Real.exp (p c.1) / Real.exp (p e.1) *
        euclidHess W (X ξ τ) c e * (Real.exp (p e.1) * (F e l * w l))) =
      Real.exp (p c.1) * -(∑ l, ∑ e, euclidHess W (X ξ τ) c e * F e l * w l)
    rw [mul_neg]
    simp only [mul_sum]
    rw [sum_comm (s := (univ : Finset (Fin d)))]
    congr 1
    apply sum_congr rfl
    intro e he
    apply sum_congr rfl
    intro l hl
    field_simp
  have hq (τ : ℝ) : 2 * (∑ c, u τ c * q τ c) ≤ -γ * ∑ c, u τ c ^ 2 := by
    have h := hc d γ a M W B hW hB p hp (X ξ τ) (u τ)
    dsimp [q]
    simp only [mul_neg, sum_neg_distrib]
    rw [show (∑ c, u τ c * ∑ e, Real.exp (p c.1 - p e.1) *
        euclidHess W (X ξ τ) c e * u τ e) =
        ∑ c, ∑ e, u τ c * (Real.exp (p c.1 - p e.1) *
          euclidHess W (X ξ τ) c e * u τ e) by simp only [mul_sum]]
    have he : (∑ c, ∑ e, u τ c * (Real.exp (p c.1 - p e.1) *
          euclidHess W (X ξ τ) c e * u τ e)) =
        ∑ c, ∑ e, Real.exp (p c.1 - p e.1) * u τ c *
          euclidHess W (X ξ τ) c e * u τ e := by
      apply sum_congr rfl
      intro c _
      apply sum_congr rfl
      intro e _
      ring
    rw [he]
    linarith
  have hinit (c : EuclidCoord ι d) :
      u s c = if c.1 = y then w c.2 else 0 := by
    rcases c with ⟨i,k⟩
    by_cases h : i = y
    · subst i
      simp [u, hG.2.1, p, Matrix.one_apply, Prod.mk.injEq]
    · simp [u, hG.2.1, Prod.mk.injEq, h]
  have hs : (∑ c, u s c ^ 2) =
      ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [hinit, Fintype.sum_prod_type]
    simp [ite_pow, sq]
  have he := PropagatorEnergy.decay u q γ s t hst hd hq
  rw [hs] at he
  have hb : (∑ k, u t (x,k) ^ 2) ≤
      (Real.exp (-γ * (t-s) / 2) *
      ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul]
    rw [show (↑(2 : ℕ) : ℝ) * (-γ * (t-s) / 2) = -γ * (t-s) by push_cast; ring]
    rw [Fintype.sum_prod_type] at he
    exact le_trans (single_le_sum (f := fun i => ∑ k, u t (i,k) ^ 2)
      (fun i _ => sum_nonneg fun k _ => sq_nonneg _) (mem_univ x)) he
  have hn : Real.sqrt (∑ k, u t (x,k) ^ 2) ≤ Real.exp (-γ * (t-s) / 2) *
      ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖ := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨mul_nonneg (Real.exp_pos _).le (norm_nonneg _), hb⟩
  have hdot := (abs_dot_le v (fun k => u t (x,k))).trans
    (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  have hid : (∑ k, v k * u t (x,k)) =
      Real.exp (p x) * ∑ k, ∑ l, v k * G ξ t s (x,k) (y,l) * w l := by
    simp only [u, mul_sum]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    ring
  rw [hid, abs_mul, abs_of_pos (Real.exp_pos _)] at hdot
  calc
    _ ≤ (‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ *
        (Real.exp (-γ * (t-s) / 2) *
        ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖)) / Real.exp (p x) :=
      (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using hdot)
    _ = _ := by
      rw [Real.exp_sub]
      dsimp [p,r]
      ring

theorem EuclidPropagatorBound.proof :
    EuclidPropagatorBound.Stmt := by
  intro ι Ω _ _ _ _ d γ a M W B X G hW hB hG ξ s t hst x y v w
  exact bound_of_conjugation d γ a M W B X G EuclidConjugation.proof hW hB hG ξ s t hst
    x y v w

end

end SigmaModel

