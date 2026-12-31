module

public import SigmaModel.Proofs.Grad.CoordinateMoments.Potential
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# GradCoordinateMoments: the compressed precision and its inverse
P2:L3135–3139. Completeness of a tangent frame, the lower bound and the row moment of the
compression `M` of the precision, and the identity `1 - M K = R` for the compression `K` of
the covariance, whose right side carries two normal projections.
-/

public section

namespace SigmaModel.GradCoordinateMoments

open Finset Matrix
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad
open scoped RealInnerProductSpace

variable {g : Grid} {d : ℕ} {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}

theorem norm_frameVec (h : Field D V E) (c : EuclidCoord g.X d) : ‖frameVec E c‖ = 1 := by
  obtain ⟨e, he⟩ := (h.frame c.1).2.1
  unfold frameVec
  rw [he, e.norm_map, PiLp.norm_single, norm_one]

theorem inner_frameVec_site (h : Field D V E) (x : g.X) (k l : Fin d) :
    ⟪frameVec E (x, k), frameVec E (x, l)⟫ = if k = l then 1 else 0 := by
  obtain ⟨e, he⟩ := (h.frame x).2.1
  unfold frameVec
  dsimp only
  rw [he, e.inner_map_map]
  simpa using orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)) k l

theorem inner_pred_frameVec (h : Field D V E) (c : EuclidCoord g.X d) :
    ⟪D.pred V c.1, frameVec E c⟫ = 0 :=
  (h.frame c.1).2.2 _

/-- The frame vectors and the predicted direction form an orthonormal basis. -/
theorem sum_inner_frameVec (h : Field D V E) (x : g.X) (u v : Amb (d+1)) :
    ∑ j, ⟪u, frameVec E (x, j)⟫ * ⟪frameVec E (x, j), v⟫ =
      ⟪u, v⟫ - ⟪u, D.pred V x⟫ * ⟪D.pred V x, v⟫ := by
  set b : Fin (d+1) → Amb (d+1) := Fin.cons (D.pred V x) (fun j => frameVec E (x, j)) with hb
  have ho : Orthonormal ℝ b := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact (h.frame x).1
      · exact norm_frameVec h _
    · induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => exact inner_pred_frameVec h (x, j)
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          change ⟪frameVec E (x, i), D.pred V x⟫ = 0
          rw [real_inner_comm]
          exact inner_pred_frameVec h (x, i)
        | succ j =>
          change ⟪frameVec E (x, i), frameVec E (x, j)⟫ = 0
          rw [inner_frameVec_site h, ite_eq_right]
          exact fun e => hij (congrArg Fin.succ e)
  have hs : ⊤ ≤ Submodule.span ℝ (Set.range b) :=
    (ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  have hsum := (OrthonormalBasis.mk ho hs).sum_inner_mul_inner u v
  rw [OrthonormalBasis.coe_mk, Fin.sum_univ_succ] at hsum
  simp only [hb, Fin.cons_zero, Fin.cons_succ] at hsum
  linarith

theorem compressed_symm (hA : ∀ x y, g.A D.φ D.incoming.K x y = g.A D.φ D.incoming.K y x)
    (c c' : EuclidCoord g.X d) : compressed D E c c' = compressed D E c' c := by
  change g.A D.φ D.incoming.K c.1 c'.1 * ⟪frameVec E c, frameVec E c'⟫ =
    g.A D.φ D.incoming.K c'.1 c.1 * ⟪frameVec E c', frameVec E c⟫
  rw [hA, real_inner_comm]

/-- The compression keeps the lower bound of the precision. -/
theorem compressed_lower (h : Field D V E) {κ : ℝ}
    (hlow : ∀ f : g.X → ℝ, κ * ∑ x, f x ^ 2 ≤ quadratic (g.A D.φ D.incoming.K) f)
    (v : EuclidCoords g.X d) :
    κ * ∑ c, v c ^ 2 ≤ ∑ c, ∑ c', v c * compressed D E c c' * v c' := by
  set A := g.A D.φ D.incoming.K with hAdef
  set w : g.X → Amb (d+1) := fun x => ∑ k, v (x, k) • frameVec E (x, k) with hw
  have hform : (∑ c, ∑ c', v c * compressed D E c c' * v c') =
      ∑ x, ∑ y, A x y * ⟪w x, w y⟫ := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only [Fintype.sum_prod_type (f := fun c' => v (x, _) * compressed D E (x, _) c' * v c')]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp only [hw, sum_inner, inner_sum, mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    refine sum_congr rfl fun l _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    change v (x, k) * (A x y * ⟪frameVec E (x, k), frameVec E (y, l)⟫) * v (y, l) = _
    ring
  have hcomp : (∑ x, ∑ y, A x y * ⟪w x, w y⟫) = ∑ i, quadratic A (fun x => w x i) := by
    unfold quadratic
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun i _ => by ring
  have hnorm (x : g.X) : ∑ i, w x i ^ 2 = ∑ k, v (x, k) ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq, ← real_inner_self_eq_norm_sq]
    simp only [hw, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      inner_frameVec_site h]
    refine sum_congr rfl fun k _ => ?_
    simp [pow_two]
  have hsum : (∑ c : EuclidCoord g.X d, v c ^ 2) = ∑ i, ∑ x, w x i ^ 2 := by
    rw [Fintype.sum_prod_type, sum_comm (f := fun i x => w x i ^ 2)]
    exact sum_congr rfl fun x _ => (hnorm x).symm
  rw [hform, hcomp, hsum, mul_sum]
  exact sum_le_sum fun i _ => hlow _

/-- The row moment of the compression, in units of the block side. -/
theorem compressed_moment (h : Field D V E) {a B : ℝ} (hg : 1 ≤ (g.L : ℝ))
    (hrow : ∀ x, ∑ y, |g.A D.φ D.incoming.K x y| * (siteDist x y : ℝ) ^ 2 *
      Real.exp (a * siteDist x y / g.L) ≤ B) (c : EuclidCoord g.X d) :
    ∑ c' : EuclidCoord g.X d, ((siteDist c.1 c'.1 : ℝ) / g.L) ^ 2 *
      Real.exp (a * ((siteDist c.1 c'.1 : ℝ) / g.L)) * |compressed D E c c'| ≤ d * B := by
  set A := g.A D.φ D.incoming.K with hAdef
  set F : g.X → ℝ := fun y => |A c.1 y| * (siteDist c.1 y : ℝ) ^ 2 *
    Real.exp (a * siteDist c.1 y / g.L) with hF
  have hterm (c' : EuclidCoord g.X d) : ((siteDist c.1 c'.1 : ℝ) / g.L) ^ 2 *
      Real.exp (a * ((siteDist c.1 c'.1 : ℝ) / g.L)) * |compressed D E c c'| ≤ F c'.1 := by
    have h1 : |compressed D E c c'| ≤ |A c.1 c'.1| := by
      change |A c.1 c'.1 * ⟪frameVec E c, frameVec E c'⟫| ≤ _
      rw [abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_frameVec h, norm_frameVec h, mul_one]
    have h2 : ((siteDist c.1 c'.1 : ℝ) / g.L) ^ 2 ≤ (siteDist c.1 c'.1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_self (Nat.cast_nonneg _) hg) 2
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (abs_nonneg _) (sq_nonneg _))
      (Real.exp_nonneg (a * ((siteDist c.1 c'.1 : ℝ) / g.L)))
    rw [hF]
    dsimp only
    rw [mul_div_assoc]
    exact le_of_eq_of_le (by ring) (h3.trans_eq (by ring))
  refine (sum_le_sum fun c' _ => hterm c').trans ?_
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hrow c.1) (Nat.cast_nonneg _)

/-- The compression of a covariance. -/
@[expose] noncomputable def compressedCov (E : Frame d g.X) (C : Matrix g.X g.X ℝ) :
    Matrix (EuclidCoord g.X d) (EuclidCoord g.X d) ℝ :=
  Matrix.of fun c c' => C c.1 c'.1 * ⟪frameVec E c, frameVec E c'⟫

/-- The error of the compressed inverse, with its two normal factors. -/
@[expose] noncomputable def normalError (D : ConditionalData g d) (V : Config g.Y (d+1))
    (E : Frame d g.X) (C : Matrix g.X g.X ℝ) :
    Matrix (EuclidCoord g.X d) (EuclidCoord g.X d) ℝ :=
  Matrix.of fun c c' => ∑ w, g.A D.φ D.incoming.K c.1 w * C w c'.1 *
    (⟪frameVec E c, D.pred V w⟫ * ⟪D.pred V w, frameVec E c'⟫)

theorem compressed_mul_cov (h : Field D V E) (C : Matrix g.X g.X ℝ)
    (hC : g.A D.φ D.incoming.K * C = 1) :
    compressed D E * compressedCov E C = 1 - normalError D V E C := by
  ext c c'
  set A := g.A D.φ D.incoming.K with hAdef
  have hAC : ∑ w, A c.1 w * C w c'.1 = (1 : Matrix g.X g.X ℝ) c.1 c'.1 := by
    rw [← hC, mul_apply]
  have h1 : (compressed D E * compressedCov E C) c c' =
      ∑ w, A c.1 w * C w c'.1 * (⟪frameVec E c, frameVec E c'⟫ -
        ⟪frameVec E c, D.pred V w⟫ * ⟪D.pred V w, frameVec E c'⟫) := by
    rw [mul_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun w _ => ?_
    rw [← sum_inner_frameVec h w (frameVec E c) (frameVec E c'), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    change (A c.1 w * ⟪frameVec E c, frameVec E (w, j)⟫) *
      (C w c'.1 * ⟪frameVec E (w, j), frameVec E c'⟫) = _
    ring
  have h2 : (1 : Matrix g.X g.X ℝ) c.1 c'.1 * ⟪frameVec E c, frameVec E c'⟫ =
      (1 : Matrix (EuclidCoord g.X d) (EuclidCoord g.X d) ℝ) c c' := by
    rcases c with ⟨x, k⟩
    rcases c' with ⟨y, l⟩
    by_cases hxy : x = y
    · subst hxy
      rw [one_apply_eq, one_mul, inner_frameVec_site h, one_apply]
      simp
    · rw [one_apply_ne hxy, zero_mul, one_apply_ne]
      exact fun e => hxy (congrArg Prod.fst e)
  rw [h1, Matrix.sub_apply, ← h2, ← hAC, sum_mul]
  change _ = _ - ∑ w, A c.1 w * C w c'.1 *
    (⟪frameVec E c, D.pred V w⟫ * ⟪D.pred V w, frameVec E c'⟫)
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun w _ => by ring

/-- The inverse of the compression minus the compression of the inverse. -/
theorem inv_sub_compressedCov (h : Field D V E) (C : Matrix g.X g.X ℝ)
    (hC : g.A D.φ D.incoming.K * C = 1)
    (N : Matrix (EuclidCoord g.X d) (EuclidCoord g.X d) ℝ) (hN : N * compressed D E = 1) :
    N - compressedCov E C = N * normalError D V E C := by
  have h1 := congrArg (N * ·) (compressed_mul_cov h C hC)
  simp only [← Matrix.mul_assoc, hN, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one] at h1
  rw [h1]
  abel

/-- A frame vector has a component along another direction of at most the chord. -/
theorem abs_inner_frameVec_pred (h : Field D V E) (c : EuclidCoord g.X d) (w : g.X) :
    |⟪frameVec E c, D.pred V w⟫| ≤ ‖D.pred V w - D.pred V c.1‖ := by
  have h1 : ⟪frameVec E c, D.pred V w⟫ = ⟪frameVec E c, D.pred V w - D.pred V c.1⟫ := by
    rw [inner_sub_right, real_inner_comm (D.pred V c.1), inner_pred_frameVec h, sub_zero]
  rw [h1]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_frameVec h, one_mul]

end SigmaModel.GradCoordinateMoments
