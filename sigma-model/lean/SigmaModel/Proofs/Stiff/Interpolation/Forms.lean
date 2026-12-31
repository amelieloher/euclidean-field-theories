module

public import SigmaModel.Proofs.Stiff.Interpolation.Chart
public import SigmaModel.Proofs.Stiff.Interpolation.Lines
public import SigmaModel.Proofs.Stiff.Interpolation.PolyJets
public import SigmaModel.Defs.Compact.Energy

/-!
# ConditionalInterpolation: forms in the site variables
The precision quadratic form in frame coordinates, sums of single-site functions, and the
translation between Hessian entries and second derivatives, P2:L2467–2471 and L2538–2542.
-/

public section

namespace SigmaModel.ConditionalInterpolation

open SigmaModel.Compact
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-! ### Coordinates -/

omit [DecidableEq ι] in
theorem sum_sq_site (h : EuclidCoords ι d) : ∑ x, ‖euclidSite h x‖ ^ 2 = ∑ c, h c ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

omit [Fintype ι] in
theorem ins_single (x : ι) (k : Fin d) :
    ins x (EuclideanSpace.single k (1 : ℝ)) = Pi.single (x, k) (1 : ℝ) := by
  funext c
  rw [ins_apply, Pi.single_apply]
  obtain ⟨y, l⟩ := c
  by_cases hy : y = x
  · subst hy
    simp [PiLp.single_apply]
  · simp [hy]

omit [Fintype ι] in
theorem ins_eq_sum (x : ι) (v : Amb d) :
    ins x v = ∑ k, v k • Pi.single (x, k) (1 : ℝ) := by
  have hv : v = ∑ k, v k • EuclideanSpace.single k (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v]
    simp
  conv_lhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, ins_single]

/-! ### Hessian entries -/

theorem euclidHess_eq {W : EuclidCoords ι d → ℝ} (hW : ContDiff ℝ 2 W)
    (z : EuclidCoords ι d) (a c : EuclidCoord ι d) :
    euclidHess W z a c =
      fderiv ℝ (fderiv ℝ W) z (Pi.single c 1) (Pi.single a 1) := by
  have h : DifferentiableAt ℝ (fderiv ℝ W) z :=
    (hW.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) z
  change fderiv ℝ (fun y => fderiv ℝ W y (Pi.single a 1)) z (Pi.single c 1) = _
  rw [fderiv_clm_apply h (differentiableAt_const _)]
  simp

theorem hess_block {W : EuclidCoords ι d → ℝ} (hW : ContDiff ℝ 2 W)
    (z : EuclidCoords ι d) (x y : ι) (v w : Amb d) :
    ∑ k, ∑ l, v k * euclidHess W z (x,k) (y,l) * w l =
      fderiv ℝ (fderiv ℝ W) z (ins y w) (ins x v) := by
  rw [ins_eq_sum x v, ins_eq_sum y w]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    euclidHess_eq hW, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem hess_form {W : EuclidCoords ι d → ℝ} (hW : ContDiff ℝ 2 W)
    (z v : EuclidCoords ι d) :
    ∑ a, ∑ c, v a * euclidHess W z a c * v c = fderiv ℝ (fderiv ℝ W) z v v := by
  have hv : v = ∑ a, v a • Pi.single a (1 : ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    exact Finset.sum_congr rfl fun a _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    euclidHess_eq hW, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring

/-- A bound for the derivative on one site bounds that block of the gradient. -/
theorem grad_site_le {W : EuclidCoords ι d → ℝ} {z : EuclidCoords ι d} {x : ι} {D : ℝ}
    (hD : 0 ≤ D) (h : ∀ v : Amb d, |fderiv ℝ W z (ins x v)| ≤ D * ‖v‖) :
    ‖euclidSite (euclidGrad W z) x‖ ≤ D := by
  set G := euclidSite (euclidGrad W z) x with hG
  have h1 : ‖G‖ ^ 2 = fderiv ℝ W z (ins x G) := by
    rw [ins_eq_sum x G, map_sum, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, sq]
    rfl
  have h2 : ‖G‖ ^ 2 ≤ D * ‖G‖ := h1 ▸ (le_abs_self _).trans (h G)
  rcases eq_or_lt_of_le (norm_nonneg G) with h0 | h0
  · rw [← h0]; exact hD
  · exact le_of_mul_le_mul_right (by rwa [sq] at h2) h0

/-! ### The quadratic form -/

/-- The linear map reading the spin displacement at one site. -/
@[expose] noncomputable def frameL (e : ι → Amb d →ₗᵢ[ℝ] Amb (d+1)) (x : ι) :
    EuclidCoords ι d →L[ℝ] Amb (d+1) :=
  (e x).toContinuousLinearMap.comp (siteL x)

omit [Fintype ι] [DecidableEq ι] in
theorem frameL_apply (e : ι → Amb d →ₗᵢ[ℝ] Amb (d+1)) (x : ι) (z : EuclidCoords ι d) :
    frameL e x z = e x (euclidSite z x) := rfl

/-- The bilinear form of the precision matrix in frame coordinates. -/
@[expose] noncomputable def precForm (A : Matrix ι ι ℝ) (e : ι → Amb d →ₗᵢ[ℝ] Amb (d+1)) :
    EuclidCoords ι d →L[ℝ] EuclidCoords ι d →L[ℝ] ℝ :=
  ∑ x, ∑ y, ∑ a, A x y •
    ((PiLp.proj 2 (fun _ : Fin (d+1) => ℝ) a).comp (frameL e x)).smulRight
      ((PiLp.proj 2 (fun _ : Fin (d+1) => ℝ) a).comp (frameL e y))

omit [DecidableEq ι] in
theorem precForm_apply (A : Matrix ι ι ℝ) (e : ι → Amb d →ₗᵢ[ℝ] Amb (d+1))
    (h k : EuclidCoords ι d) :
    precForm A e h k =
      ∑ x, ∑ y, A x y * ⟪e x (euclidSite h x), e y (euclidSite k y)⟫ := by
  unfold precForm
  simp only [sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change A x y * (e x (euclidSite h x) a * e y (euclidSite k y) a) = _
  rw [RCLike.inner_apply]
  simp [mul_comm]

omit [DecidableEq ι] in
theorem precForm_symm {A : Matrix ι ι ℝ} (hA : A.transpose = A)
    (e : ι → Amb d →ₗᵢ[ℝ] Amb (d+1)) (h k : EuclidCoords ι d) :
    precForm A e h k = precForm A e k h := by
  rw [precForm_apply, precForm_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have : A y x = A x y := by
    conv_rhs => rw [← hA]
    rfl
  rw [this, real_inner_comm]

theorem precForm_ins (A : Matrix ι ι ℝ) (e : ι → Amb d →ₗᵢ[ℝ] Amb (d+1))
    (x y : ι) (v w : Amb d) :
    precForm A e (ins x v) (ins y w) = A x y * ⟪e x v, e y w⟫ := by
  have hs : ∀ (a b : ι) (u : Amb d), euclidSite (ins b u) a = if a = b then u else 0 :=
    fun a b u => siteL_ins b a u
  rw [precForm_apply, Finset.sum_eq_single x, Finset.sum_eq_single y]
  · rw [hs, hs, ite_eq_left rfl, ite_eq_left rfl]
  · intro b _ hb
    rw [hs b y, ite_eq_right hb, map_zero, inner_zero_right, mul_zero]
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [hs a x, ite_eq_right ha, map_zero, inner_zero_left, mul_zero]
  · simp

theorem precForm_ins_le (A : Matrix ι ι ℝ) (e : ι → Amb d →ₗᵢ[ℝ] Amb (d+1))
    (x y : ι) (v w : Amb d) :
    |precForm A e (ins x v) (ins y w)| ≤ |A x y| * ‖v‖ * ‖w‖ := by
  rw [precForm_ins, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans_eq ?_) (abs_nonneg _)
  rw [(e x).norm_map, (e y).norm_map]

theorem precForm_left_le (A : Matrix ι ι ℝ) (e : ι → Amb d →ₗᵢ[ℝ] Amb (d+1))
    (x : ι) (v : Amb d) (z : EuclidCoords ι d) :
    |precForm A e (ins x v) z| ≤ (∑ y, |A x y| * ‖euclidSite z y‖) * ‖v‖ := by
  have hz : precForm A e (ins x v) z =
      ∑ y, precForm A e (ins x v) (ins y (euclidSite z y)) := by
    rw [← map_sum, sum_ins]
  rw [hz, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  refine (precForm_ins_le A e x y v _).trans_eq ?_
  ring

omit [DecidableEq ι] in
theorem precForm_lower {A : Matrix ι ι ℝ} {lam : ℝ}
    (hA : ∀ f : ι → ℝ, lam * ∑ x, f x ^ 2 ≤ quadratic A f)
    (e : ι → Amb d →ₗᵢ[ℝ] Amb (d+1)) (h : EuclidCoords ι d) :
    lam * ∑ x, ‖euclidSite h x‖ ^ 2 ≤ precForm A e h h := by
  have h1 : precForm A e h h =
      ∑ a, quadratic A (fun x => e x (euclidSite h x) a) := by
    rw [precForm_apply]
    unfold quadratic
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [RCLike.inner_apply]
    simp only [conj_trivial]
    ring
  have h2 : ∑ x, ‖euclidSite h x‖ ^ 2 = ∑ a, ∑ x, e x (euclidSite h x) a ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← (e x).norm_map, EuclideanSpace.real_norm_sq_eq]
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => hA _

/-! ### Derivatives of a form and of a sum of site functions -/

section Deriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem half_form_fderiv {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : ∀ h k, B h k = B k h) :
    fderiv ℝ (fun z => B z z / 2) = fun z => B z := by
  funext z
  have h := (B.hasFDerivAt.clm_apply (hasFDerivAt_id z)).mul_const (2⁻¹ : ℝ)
  have e : (fun z => B z z / 2) = fun y => B y (id y) * 2⁻¹ := by
    funext y
    rw [div_eq_mul_inv, id]
  rw [e, h.fderiv]
  ext k
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply, smul_eq_mul, id]
  rw [hB k z]
  ring

theorem half_form_smooth (B : E →L[ℝ] E →L[ℝ] ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => B z z / 2) :=
  (B.contDiff.clm_apply contDiff_id).div_const 2

theorem half_form_polyJets (B : E →L[ℝ] E →L[ℝ] ℝ) : PolyJets (fun z => B z z / 2) := by
  have h : PolyJets (fun z => (1/2 : ℝ) * B z z) :=
    polyJets_const_mul (polyJets_bilinear (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ))
      (polyJets_clm B) (polyJets_clm (ContinuousLinearMap.id ℝ E))) _
  have e : (fun z => B z z / 2) = fun z => (1/2 : ℝ) * B z z := by
    funext z
    ring
  rw [e]
  exact h

end Deriv

omit [DecidableEq ι] in
private theorem site_term_smooth {s : Amb d → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) s) (x : ι) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclidCoords ι d => s (siteL x z)) :=
  hs.comp (siteL x).contDiff

omit [DecidableEq ι] in
theorem siteSum_smooth {s : ι → Amb d → ℝ} (hs : ∀ x, ContDiff ℝ (⊤ : ℕ∞) (s x)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclidCoords ι d => ∑ x, s x (siteL x z)) :=
  ContDiff.sum fun x _ => site_term_smooth (hs x) x

omit [DecidableEq ι] in
theorem siteSum_fderiv {s : ι → Amb d → ℝ} (hs : ∀ x, ContDiff ℝ (⊤ : ℕ∞) (s x))
    (z h : EuclidCoords ι d) :
    fderiv ℝ (fun z => ∑ x, s x (siteL x z)) z h =
      ∑ x, fderiv ℝ (s x) (euclidSite z x) (euclidSite h x) := by
  rw [fderiv_fun_sum fun x _ => (site_term_smooth (hs x) x).differentiable (by simp) z,
    sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [first_comp ((hs x).differentiable (by simp) _) (siteL x).differentiableAt,
    (siteL x).fderiv]
  rfl

omit [DecidableEq ι] in
theorem siteSum_fderiv_two {s : ι → Amb d → ℝ} (hs : ∀ x, ContDiff ℝ (⊤ : ℕ∞) (s x))
    (z h k : EuclidCoords ι d) :
    fderiv ℝ (fderiv ℝ (fun z => ∑ x, s x (siteL x z))) z h k =
      ∑ x, fderiv ℝ (fderiv ℝ (s x)) (euclidSite z x) (euclidSite h x) (euclidSite k x) := by
  have h2 : ∀ x, ContDiff ℝ 2 (s x) :=
    fun x => (hs x).of_le (WithTop.coe_le_coe.mpr le_top)
  have hterm : ∀ x, ContDiff ℝ 2 (fun z : EuclidCoords ι d => s x (siteL x z)) :=
    fun x => (h2 x).comp (siteL x).contDiff
  have h1 : fderiv ℝ (fun z => ∑ x, s x (siteL x z)) =
      fun z => ∑ x, fderiv ℝ (fun z => s x (siteL x z)) z := by
    funext w
    exact fderiv_fun_sum fun x _ => (hterm x).differentiable (by simp) w
  rw [h1, fderiv_fun_sum fun x _ =>
    ((hterm x).fderiv_right (m := 1) (by norm_num)).differentiable (by simp) z]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [second_comp (h2 x).contDiffAt (siteL x).contDiff]
  have hl : fderiv ℝ (siteL (ι := ι) (d := d) x) = fun _ => siteL x :=
    funext fun _ => (siteL x).fderiv
  rw [hl]
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, map_zero, add_zero]
  rfl

end SigmaModel.ConditionalInterpolation
