module

public import SigmaModel.Proofs.Stiff.Convexity.Derivatives
public import SigmaModel.Defs.Euclid.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Site blocks of the derivatives of a potential

p.cpt.inverse, P2:L2520–2550. A symmetric envelope of the site blocks of the Hessian gives
the lower and upper bounds of `EuclidPotential`.
-/

public section

namespace SigmaModel.ConditionalConvexity

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- The coordinates of one site. -/
@[expose] noncomputable def siteL (x : ι) : EuclidCoords ι d →L[ℝ] Amb d :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (x, a))

/-- Insertion of a vector at one site. -/
@[expose] noncomputable def insL (x : ι) : Amb d →L[ℝ] EuclidCoords ι d :=
  ContinuousLinearMap.pi fun c => if c.1 = x then EuclideanSpace.proj c.2 else 0

omit [Fintype ι] [DecidableEq ι] in
theorem siteL_apply (x : ι) (z : EuclidCoords ι d) : siteL x z = euclidSite z x := rfl

omit [Fintype ι] in
theorem insL_apply (x : ι) (v : Amb d) (c : ι × Fin d) :
    insL x v c = if c.1 = x then v c.2 else 0 := by
  rw [insL, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

omit [Fintype ι] in
theorem siteL_insL (x y : ι) (v : Amb d) :
    siteL x (insL y v) = if x = y then v else 0 := by
  ext a
  change insL y v (x, a) = _
  rw [insL_apply]
  split_ifs <;> rfl

theorem sum_insL_siteL (z : EuclidCoords ι d) : ∑ x, insL x (siteL x z) = z := by
  funext c
  rw [Finset.sum_apply, Finset.sum_eq_single c.1]
  · rw [insL_apply, ite_eq_left rfl]
    rfl
  · intro x _ hx
    rw [insL_apply, ite_eq_right (Ne.symm hx)]
  · simp

omit [DecidableEq ι] in
theorem sum_sq_coords (z : EuclidCoords ι d) :
    ∑ c, z c ^ 2 = ∑ x, ‖siteL x z‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

omit [Fintype ι] in
theorem insL_single (x : ι) (a : Fin d) :
    insL x (EuclideanSpace.single a (1 : ℝ)) = Pi.single (x, a) 1 := by
  funext c
  rw [insL_apply, Pi.single_apply]
  rcases c with ⟨y, b⟩
  by_cases hy : y = x <;> simp [hy]

omit [Fintype ι] in
theorem sum_smul_single_eq_insL (x : ι) (v : Fin d → ℝ) :
    ∑ k, v k • (Pi.single (x, k) 1 : EuclidCoords ι d) = insL x (WithLp.toLp 2 v) := by
  funext c
  rw [insL_apply, Finset.sum_apply]
  rcases c with ⟨y, b⟩
  by_cases hy : y = x
  · subst hy
    rw [ite_eq_left rfl, sum_eq_single b]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  · rw [ite_eq_right hy]
    exact sum_eq_zero fun k _ => by simp [hy]

theorem euclidHess_eq_fderiv2 {W : EuclidCoords ι d → ℝ} (hW : ContDiff ℝ 2 W)
    (z : EuclidCoords ι d) (a c : EuclidCoord ι d) :
    euclidHess W z a c = fderiv ℝ (fderiv ℝ W) z (Pi.single c 1) (Pi.single a 1) := by
  have hdf : ContDiff ℝ 1 (fderiv ℝ W) := hW.fderiv_right (by norm_num)
  have h := (ContinuousLinearMap.apply ℝ ℝ (Pi.single a 1 : EuclidCoords ι d)).hasFDerivAt.comp z
    (hdf.differentiable (by simp) z).hasFDerivAt
  change fderiv ℝ (fun y => fderiv ℝ W y (Pi.single a 1)) z (Pi.single c 1) = _
  rw [show (fun y => fderiv ℝ W y (Pi.single a 1)) =
    ⇑(ContinuousLinearMap.apply ℝ ℝ (Pi.single a 1 : EuclidCoords ι d)) ∘ fderiv ℝ W
    from rfl, h.fderiv]
  rfl

theorem fderiv2_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : E → ℝ}
    (hW : ContDiff ℝ 2 W) (z u w : E) :
    fderiv ℝ (fderiv ℝ W) z u w = fderiv ℝ (fderiv ℝ W) z w u :=
  (hW.contDiffAt.isSymmSndFDerivAt (by simp)).eq u w

/-- The block read by `EuclidRange` is the second derivative on inserted vectors. -/
theorem block_sum_eq {W : EuclidCoords ι d → ℝ} (hW : ContDiff ℝ 2 W)
    (z : EuclidCoords ι d) (x y : ι) (v w : Fin d → ℝ) :
    ∑ k, ∑ l, v k * euclidHess W z (x, k) (y, l) * w l =
      fderiv ℝ (fderiv ℝ W) z (insL x (WithLp.toLp 2 v)) (insL y (WithLp.toLp 2 w)) := by
  rw [← sum_smul_single_eq_insL x v, ← sum_smul_single_eq_insL y w]
  simp only [map_sum, map_smul, _root_.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [euclidHess_eq_fderiv2 hW, fderiv2_symm hW]
  ring

theorem inner_grad (W : EuclidCoords ι d → ℝ) (z : EuclidCoords ι d) (x : ι) (u : Amb d) :
    inner ℝ u (euclidSite (euclidGrad W z) x) = fderiv ℝ W z (insL x u) := by
  rw [PiLp.inner_apply, show insL x u = ∑ k, u k • (Pi.single (x, k) 1 : EuclidCoords ι d) from
    (sum_smul_single_eq_insL x (fun k => u k)).symm, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul]
  change euclidGrad W z (x, k) * u k = u k * _
  rw [mul_comm]
  rfl

theorem norm_grad_le (W : EuclidCoords ι d → ℝ) (z : EuclidCoords ι d) (x : ι) {D : ℝ}
    (hD : 0 ≤ D) (h : ∀ u : Amb d, fderiv ℝ W z (insL x u) ≤ D * ‖u‖) :
    ‖euclidSite (euclidGrad W z) x‖ ≤ D := by
  have h1 := h (euclidSite (euclidGrad W z) x)
  rw [← inner_grad, real_inner_self_eq_norm_sq, sq] at h1
  rcases eq_or_lt_of_le (norm_nonneg (euclidSite (euclidGrad W z) x)) with h0 | h0
  · rw [← h0]; exact hD
  · exact le_of_mul_le_mul_right h1 h0

/-- The site blocks of a bilinear form are bounded by `H`. -/
@[expose] def BlockBound (B : EuclidCoords ι d →L[ℝ] EuclidCoords ι d →L[ℝ] ℝ)
    (H : ι → ι → ℝ) : Prop :=
  ∀ x y (v w : Amb d), |B (insL x v) (insL y w)| ≤ H x y * ‖v‖ * ‖w‖

omit [DecidableEq ι] in
/-- The Schur bound of a symmetric nonnegative matrix. -/
theorem schur_bound (H : ι → ι → ℝ) (hn : ∀ x y, 0 ≤ H x y) (hs : ∀ x y, H x y = H y x)
    {R : ℝ} (hR : ∀ x, ∑ y, H x y ≤ R) (a : ι → ℝ) :
    ∑ x, ∑ y, H x y * a x * a y ≤ R * ∑ x, a x ^ 2 := by
  have h1 : ∑ x, ∑ y, H x y * a x * a y ≤ ∑ x, ∑ y, H x y * ((a x ^ 2 + a y ^ 2) / 2) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a x - a y)]) (hn x y)
  have h2 : ∑ x, ∑ y, H x y * a y ^ 2 = ∑ x, ∑ y, H x y * a x ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hs]
  have h3 : ∑ x, ∑ y, H x y * ((a x ^ 2 + a y ^ 2) / 2) = ∑ x, (∑ y, H x y) * a x ^ 2 := by
    have : ∑ x, ∑ y, H x y * ((a x ^ 2 + a y ^ 2) / 2) =
        (∑ x, ∑ y, H x y * a x ^ 2) / 2 + (∑ x, ∑ y, H x y * a y ^ 2) / 2 := by
      simp only [sum_div, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [this, h2, add_halves]
    exact sum_congr rfl fun x _ => (sum_mul _ _ _).symm
  refine h1.trans (h3.trans_le ?_)
  rw [mul_sum]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hR x) (sq_nonneg _)

theorem bilin_blocks (B : EuclidCoords ι d →L[ℝ] EuclidCoords ι d →L[ℝ] ℝ)
    (h k : EuclidCoords ι d) :
    B h k = ∑ x, ∑ y, B (insL x (siteL x h)) (insL y (siteL y k)) := by
  conv_lhs => rw [← sum_insL_siteL h, ← sum_insL_siteL k]
  simp only [map_sum, _root_.sum_apply]
  exact sum_comm

/-- A block envelope with bounded row sums bounds the quadratic form. -/
theorem abs_quad_le (B : EuclidCoords ι d →L[ℝ] EuclidCoords ι d →L[ℝ] ℝ)
    (H : ι → ι → ℝ) (hb : BlockBound B H) (hn : ∀ x y, 0 ≤ H x y)
    (hs : ∀ x y, H x y = H y x) {R : ℝ} (hR : ∀ x, ∑ y, H x y ≤ R) (h : EuclidCoords ι d) :
    |B h h| ≤ R * ∑ x, ‖siteL x h‖ ^ 2 := by
  refine le_trans ?_ (schur_bound H hn hs hR fun x => ‖siteL x h‖)
  rw [bilin_blocks B h h]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => hb x y _ _)

/-- Convexity and the upper bound from a block envelope. -/
theorem potential_of_envelope (W : EuclidCoords ι d → ℝ) (hW : Bg.HasPolynomialJets W)
    {γ : ℝ} (hγ : 0 < γ) (H : ι → ι → ℝ)
    (hb : ∀ z, BlockBound (fderiv ℝ (fderiv ℝ W) z) H)
    (hlow : ∀ z h, γ * ∑ x, ‖siteL x h‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ W) z h h) :
    EuclidPotential W γ := by
  have h2 : ContDiff ℝ 2 W := hW.1.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  refine ⟨hγ, hW, fun z v => ?_, ∑ x, ∑ y, |H x y|, fun z a c => ?_⟩
  · rw [sum_sq_coords]
    refine (hlow z v).trans_eq ?_
    have e : ∀ x y, fderiv ℝ (fderiv ℝ W) z (insL x (siteL x v)) (insL y (siteL y v)) =
        ∑ k, ∑ l, v (x, k) * euclidHess W z (x, k) (y, l) * v (y, l) :=
      fun x y => (block_sum_eq h2 z x y _ _).symm
    rw [bilin_blocks _ v v]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only [e]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
  · rw [euclidHess_eq_fderiv2 h2, ← insL_single c.1 c.2, ← insL_single a.1 a.2]
    refine (hb z c.1 a.1 _ _).trans ?_
    simp only [PiLp.norm_single, norm_one, mul_one]
    refine (le_abs_self _).trans ?_
    exact (single_le_sum (f := fun y => |H c.1 y|) (fun _ _ => abs_nonneg _)
      (mem_univ a.1)).trans
      (single_le_sum (f := fun x => ∑ y, |H x y|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ c.1))

end SigmaModel.ConditionalConvexity
