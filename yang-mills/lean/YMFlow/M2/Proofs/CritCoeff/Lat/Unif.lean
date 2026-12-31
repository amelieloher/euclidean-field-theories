module

public import YMFlow.M2.Proofs.CritCoeff.Lat.SolLoc
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical02
public import YMFlow.Lib.Critical.Critical03
import YMFlow.Lib.Critical.Critical05
public import YMFlow.Lib.Critical.Critical06
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.Resolvent.Resolvent02
public import YMFlow.Lib.Resolvent.Resolvent04
import YMFlow.Lib.Resolvent.Resolvent05
public import YMFlow.Lib.Resolvent.Resolvent06

/-!
# Bounds of the derivatives of the critical field which do not depend on the lattice

The critical field `sol` solves the ordinary differential equation `D sol = -(∂₁g)⁻¹∂₂g`; hence all its derivatives are
bounded by numbers which depend only on the constants (`bd_sol`). The same holds for the second derivative along it as an
operator on the bounded complex sequences (`bd_op`), for its resolvents and for its logarithm.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter

namespace YMFlow.M2.Proofs.CritCoeff

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : Lib.Critical.SUFacts N c₁} {D : Lib.Critical.JetC K h}

/-! ## The operator on complex sequences -/

section Theta

variable (L : Lib.Critical.Lat R Rc) (N)

omit [DecidableEq R] in
theorem coordJ_bound (φ : ℂ →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1) (y : Lib.Resolvent.CE (L.FL N)) (e : L.Fr) :
    ‖∑ α, φ (y ((L.flE N).symm (e, α))) • Lib.Critical.bas (Lie N) α‖ ≤ Fintype.card (Lib.Critical.BIdx (Lie N)) * ‖y‖ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun α _ => (?_ : _ ≤ ‖y‖)).trans (le_of_eq ?_))
  · rw [norm_smul, (Lib.Critical.bas (Lie N)).norm_eq_one, mul_one]
    refine (φ.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hφ).trans ?_)
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero y _
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The field with the coordinates `φ(y)`. -/
def coordJ (φ : ℂ →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1) : Lib.Resolvent.CE (L.FL N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N) :=
  LinearMap.mkContinuous
    { toFun := fun y => Lib.Resolvent.lpOf fun e => ∑ α, φ (y ((L.flE N).symm (e, α))) • Lib.Critical.bas (Lie N) α
      map_add' := fun y y' => by
        rw [Lib.Resolvent.lpOf_add (Lib.Resolvent.memℓp_of_bound (coordJ_bound N L φ hφ y)) (Lib.Resolvent.memℓp_of_bound (coordJ_bound N L φ hφ y'))]
        congr 1; funext e
        rw [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [lp.coeFn_add, Pi.add_apply, map_add, add_smul]
      map_smul' := fun a y => by
        rw [RingHom.id_apply, Lib.Resolvent.lpOf_smul (Lib.Resolvent.memℓp_of_bound (coordJ_bound N L φ hφ y))]
        congr 1; funext e
        rw [Pi.smul_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [lp.coeFn_smul, Pi.smul_apply, map_smul, smul_eq_mul, mul_smul] }
    (Fintype.card (Lib.Critical.BIdx (Lie N))) fun y => Lib.Resolvent.norm_lpOf_le (by positivity) (coordJ_bound N L φ hφ y)

omit [DecidableEq R] in
theorem coordJ_apply (φ : ℂ →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1) (y : Lib.Resolvent.CE (L.FL N)) (e : L.Fr) :
    coordJ N L φ hφ y e = ∑ α, φ (y ((L.flE N).symm (e, α))) • Lib.Critical.bas (Lie N) α :=
  Lib.Resolvent.lpOf_apply (Lib.Resolvent.memℓp_of_bound (coordJ_bound N L φ hφ y)) e

omit [DecidableEq R] in
theorem norm_coordJ_le (φ : ℂ →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1) : ‖coordJ N L φ hφ‖ ≤ Fintype.card (Lib.Critical.BIdx (Lie N)) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

theorem norm_re_le : ‖Complex.reCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by rw [one_mul]; exact Complex.abs_re_le_norm z
theorem norm_im_le : ‖Complex.imCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by rw [one_mul]; exact Complex.abs_im_le_norm z

/-- One coordinate of `T` applied to the field with the coordinates `φ(y)`. -/
def thR (φ : ℂ →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1) (T : Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N)) (y : Lib.Resolvent.CE (L.FL N)) (p : L.FL N) : ℝ :=
  inner ℝ (T (coordJ N L φ hφ y) (L.fl p).1) (Lib.Critical.bas (Lie N) (L.fl p).2)

omit [DecidableEq R] in
theorem abs_thR_le (φ : ℂ →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1) (T : Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N)) (y : Lib.Resolvent.CE (L.FL N))
    (p : L.FL N) : |thR N L φ hφ T y p| ≤ Fintype.card (Lib.Critical.BIdx (Lie N)) * ‖T‖ * ‖y‖ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [(Lib.Critical.bas (Lie N)).norm_eq_one, mul_one]
  refine (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _).trans ((T.le_opNorm _).trans ?_)
  have h1 := (coordJ N L φ hφ).le_of_opNorm_le (norm_coordJ_le N L φ hφ) y
  calc ‖T‖ * ‖coordJ N L φ hφ y‖ ≤ ‖T‖ * (Fintype.card (Lib.Critical.BIdx (Lie N)) * ‖y‖) :=
        mul_le_mul_of_nonneg_left h1 (ContinuousLinearMap.opNorm_nonneg T)
    _ = _ := by ring

/-- The values of the complex extension of `T`. -/
def thV (T : Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N)) (y : Lib.Resolvent.CE (L.FL N)) (p : L.FL N) : ℂ :=
  ⟨thR N L Complex.reCLM norm_re_le T y p, thR N L Complex.imCLM norm_im_le T y p⟩

omit [DecidableEq R] in
theorem norm_thV_le (T : Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N)) (y : Lib.Resolvent.CE (L.FL N)) (p : L.FL N) :
    ‖thV N L T y p‖ ≤ 2 * Fintype.card (Lib.Critical.BIdx (Lie N)) * ‖T‖ * ‖y‖ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := abs_thR_le N L Complex.reCLM norm_re_le T y p
  have h2 := abs_thR_le N L Complex.imCLM norm_im_le T y p
  simp only [thV]
  linarith

omit [DecidableEq R] in
theorem thR_add (φ : ℂ →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1) (T : Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N)) (y y' : Lib.Resolvent.CE (L.FL N)) (p : L.FL N) :
    thR N L φ hφ T (y + y') p = thR N L φ hφ T y p + thR N L φ hφ T y' p := by
  unfold thR; rw [map_add, map_add, lp.coeFn_add, Pi.add_apply, inner_add_left]

omit [DecidableEq R] in
theorem thR_smul (φ : ℂ →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1) (T : Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N)) (a : ℝ) (y : Lib.Resolvent.CE (L.FL N))
    (p : L.FL N) : thR N L φ hφ T (a • y) p = a * thR N L φ hφ T y p := by
  unfold thR; rw [map_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, real_inner_smul_left]

omit [DecidableEq R] in
theorem thR_I_re (T : Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N)) (y : Lib.Resolvent.CE (L.FL N)) (p : L.FL N) :
    thR N L Complex.reCLM norm_re_le T (Complex.I • y) p = -thR N L Complex.imCLM norm_im_le T y p ∧
    thR N L Complex.imCLM norm_im_le T (Complex.I • y) p = thR N L Complex.reCLM norm_re_le T y p := by
  have e1 : coordJ N L Complex.reCLM norm_re_le (Complex.I • y) = -coordJ N L Complex.imCLM norm_im_le y := by
    ext1; funext e
    rw [lp.coeFn_neg, Pi.neg_apply, coordJ_apply, coordJ_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [lp.coeFn_smul, Pi.smul_apply]
    simp
  have e2 : coordJ N L Complex.imCLM norm_im_le (Complex.I • y) = coordJ N L Complex.reCLM norm_re_le y := by
    ext1; funext e
    rw [coordJ_apply, coordJ_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [lp.coeFn_smul, Pi.smul_apply]
    simp
  unfold thR
  rw [e1, e2, map_neg, lp.coeFn_neg, Pi.neg_apply, inner_neg_left]
  exact ⟨rfl, rfl⟩

/-- The complex extension of `T` in coordinates. -/
def thL (T : Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N)) : Lib.Resolvent.AK (L.FL N) :=
  LinearMap.mkContinuous
    { toFun := fun y => Lib.Resolvent.lpOf (thV N L T y)
      map_add' := fun y y' => by
        rw [Lib.Resolvent.lpOf_add (Lib.Resolvent.memℓp_of_bound (norm_thV_le N L T y)) (Lib.Resolvent.memℓp_of_bound (norm_thV_le N L T y'))]
        congr 1; funext p
        apply Complex.ext
        · exact thR_add N L _ _ T y y' p
        · exact thR_add N L _ _ T y y' p
      map_smul' := fun a y => by
        apply lp.ext; funext p
        have e0 : (RingHom.id ℂ a • Lib.Resolvent.lpOf (thV N L T y) : Lib.Resolvent.CE (L.FL N)) p = a * (Lib.Resolvent.lpOf (thV N L T y) : Lib.Resolvent.CE (L.FL N)) p := rfl
        rw [e0, Lib.Resolvent.lpOf_apply (Lib.Resolvent.memℓp_of_bound (norm_thV_le N L T _)), Lib.Resolvent.lpOf_apply (Lib.Resolvent.memℓp_of_bound (norm_thV_le N L T y))]
        have e1 : a • y = a.re • y + a.im • (Complex.I • y) := by
          apply lp.ext; funext q
          change a * y q = a.re • y q + a.im • (Complex.I * y q)
          rw [Complex.real_smul, Complex.real_smul]
          linear_combination (y q) * (Complex.re_add_im a).symm
        obtain ⟨i1, i2⟩ := thR_I_re N L T y p
        rw [e1]
        apply Complex.ext
        · change thR N L Complex.reCLM norm_re_le T (a.re • y + a.im • (Complex.I • y)) p = _
          rw [thR_add, thR_smul, thR_smul, i1, Complex.mul_re]
          simp only [thV]; ring
        · change thR N L Complex.imCLM norm_im_le T (a.re • y + a.im • (Complex.I • y)) p = _
          rw [thR_add, thR_smul, thR_smul, i2, Complex.mul_im]
          simp only [thV] }
    (2 * Fintype.card (Lib.Critical.BIdx (Lie N)) * ‖T‖) fun y => Lib.Resolvent.norm_lpOf_le (by positivity) (norm_thV_le N L T y)

omit [DecidableEq R] in
theorem thL_apply (T : Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N)) (y : Lib.Resolvent.CE (L.FL N)) (p : L.FL N) :
    thL N L T y p = thV N L T y p := Lib.Resolvent.lpOf_apply (Lib.Resolvent.memℓp_of_bound (norm_thV_le N L T y)) p

omit [DecidableEq R] in
theorem norm_thL_le (T : Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N)) : ‖thL N L T‖ ≤ 2 * Fintype.card (Lib.Critical.BIdx (Lie N)) * ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- The bounded operators on the fields (a short cut for the instances). -/
instance instNormEE : NormedAddCommGroup (Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N)) := ContinuousLinearMap.toNormedAddCommGroup
instance instSpaceEE : NormedSpace ℝ (Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N)) := ContinuousLinearMap.toNormedSpace

/-- `thL` as a bounded real linear map. -/
def thM : (Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N)) →L[ℝ] Lib.Resolvent.AK (L.FL N) :=
  LinearMap.mkContinuous
    { toFun := thL N L
      map_add' := fun T T' => by
        ext1 y; apply lp.ext; funext p
        change thL N L (T + T') y p = thL N L T y p + thL N L T' y p
        rw [thL_apply, thL_apply, thL_apply]
        apply Complex.ext <;>
        · change inner ℝ ((T _ + T' _ : Lib.Critical.FE L.Fr (Lie N)) _) _ = _
          rw [lp.coeFn_add, Pi.add_apply, inner_add_left]; rfl
      map_smul' := fun a T => by
        ext1 y; apply lp.ext; funext p
        change thL N L (a • T) y p = (a • thL N L T y : Lib.Resolvent.CE (L.FL N)) p
        rw [lp.coeFn_smul, Pi.smul_apply, thL_apply, thL_apply]
        apply Complex.ext
        · change inner ℝ ((a • T _ : Lib.Critical.FE L.Fr (Lie N)) _) _ = _
          rw [lp.coeFn_smul, Pi.smul_apply, real_inner_smul_left, Complex.smul_re]; rfl
        · change inner ℝ ((a • T _ : Lib.Critical.FE L.Fr (Lie N)) _) _ = _
          rw [lp.coeFn_smul, Pi.smul_apply, real_inner_smul_left, Complex.smul_im]; rfl }
    (2 * Fintype.card (Lib.Critical.BIdx (Lie N))) fun T => norm_thL_le N L T

omit [DecidableEq R] in
theorem norm_thM_le : ‖thM N L‖ ≤ 2 * Fintype.card (Lib.Critical.BIdx (Lie N)) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

end Theta

/-! ## Implicit functions -/

section Implicit

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Composition with a fixed map from the right. -/
theorem bd_precomp {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {P F : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F] {M : ℕ → ℝ} {A : P → Y →L[ℝ] F} {s : Set P} (h : Lib.Resolvent.BD M A s)
    (hs : IsOpen s) (J : E₁ →L[ℝ] Y) (hJ : ‖J‖ ≤ 1) : Lib.Resolvent.BD (fun k => 1 * M k) (fun x => (A x).comp J) s :=
  h.clm_comp hs ((ContinuousLinearMap.compL ℝ E₁ Y F).flip J) (by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
    rw [one_mul, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hJ))

theorem bd_dx {g : E × Y → E} {M : ℕ → ℝ} {s : Set (E × Y)} (hg : Lib.Resolvent.BD M g s) (hs : IsOpen s) :
    Lib.Resolvent.BD (fun k => 1 * M (k + 1)) (Lib.Critical.dx g) s :=
  bd_precomp (hg.fderiv hs) hs _ (ContinuousLinearMap.norm_inl_le_one ℝ E Y)

/-- The bounds of an implicit function. -/
def cImp (M : ℕ → ℝ) (ρ κ M0 : ℝ) : ℕ → ℝ :=
  Lib.Resolvent.cO (fun k => 1 * Lib.Resolvent.cB 1 (Lib.Resolvent.cI κ ρ fun k => 1 * M (k + 1)) (fun k => 1 * M (k + 1)) k) ρ M0

/-- **The derivatives of an implicit function** are bounded in terms of those of the equation and of the inverse. -/
theorem bd_implicit [CompleteSpace E] {g : E × Y → E} {M : ℕ → ℝ} {ρ κ M0 : ℝ} (hg : Lib.Resolvent.BD M g (Metric.ball 0 ρ))
    (h1 : ∀ w ∈ Metric.ball (0 : E × Y) ρ, (Lib.Critical.dx g w).inverse.comp (Lib.Critical.dx g w) = ContinuousLinearMap.id ℝ E ∧
      (Lib.Critical.dx g w).comp (Lib.Critical.dx g w).inverse = ContinuousLinearMap.id ℝ E ∧ ‖(Lib.Critical.dx g w).inverse‖ ≤ κ)
    {f : Y → E} {s : Set Y} (hs : IsOpen s) (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f s)
    (hst : ∀ y ∈ s, (f y, y) ∈ Metric.ball (0 : E × Y) ρ) (h0 : ∀ y ∈ s, ‖f y‖ ≤ M0) (hz : ∀ y ∈ s, g (f y, y) = 0) :
    Lib.Resolvent.BD (cImp M ρ κ M0) f s := by
  have ho : IsOpen (Metric.ball (0 : E × Y) ρ) := Metric.isOpen_ball
  have hR : ∀ w ∈ Metric.ball (0 : E × Y) ρ, ‖w‖ ≤ ρ := fun w hw => (mem_ball_zero_iff.1 hw).le
  have b1 := Lib.Resolvent.bd_inv (𝔄 := E →L[ℝ] E) (u := fun w => (Lib.Critical.dx g w).inverse) ho hR (bd_dx hg ho) (fun w hw => (h1 w hw).1)
    (fun w hw => (h1 w hw).2.1) fun w hw => (h1 w hw).2.2
  have b2 := bd_precomp (hg.fderiv ho) ho (ContinuousLinearMap.inr ℝ E Y) (ContinuousLinearMap.norm_inr_le_one ℝ E Y)
  have b3 := Lib.Resolvent.bd_bilin (ContinuousLinearMap.compL ℝ Y E E) (ContinuousLinearMap.norm_compL_le ℝ Y E E) ho b1 b2
  have b4 := b3.clm_comp ho (-ContinuousLinearMap.id ℝ (Y →L[ℝ] E)) (c := 1)
    (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le)
  refine Lib.Resolvent.bd_ode hs ho b4 (fun y hy => (norm_snd_le (f y, y)).trans (hR _ (hst y hy))) hst h0 fun y hy => ?_
  have hfd := ((hf.contDiffAt (hs.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hgd := ((hg.contDiffAt ho (hst y hy) 1).differentiableAt (by simp)).hasFDerivAt
  have hc : HasFDerivAt (fun y => g (f y, y)) ((fderiv ℝ g (f y, y)).comp
      ((fderiv ℝ f y).prod (ContinuousLinearMap.id ℝ Y))) y :=
    HasFDerivAt.comp (g := g) (f := fun y => (f y, y)) y hgd (hfd.prodMk (hasFDerivAt_id y))
  have hc0 : HasFDerivAt (fun y => g (f y, y)) (0 : Y →L[ℝ] E) y :=
    (hasFDerivAt_const (0 : E) y).congr_of_eventuallyEq (by filter_upwards [hs.mem_nhds hy] with x hx using hz x hx)
  have e1 := hc.unique hc0
  have e2 : (Lib.Critical.dx g (f y, y)).comp (fderiv ℝ f y) = -(fderiv ℝ g (f y, y)).comp (ContinuousLinearMap.inr ℝ E Y) := by
    ext1 v
    have e3 := DFunLike.congr_fun e1 v
    have e4 : ((fderiv ℝ f y v, v) : E × Y) = (fderiv ℝ f y v, 0) + (0, v) := by simp
    change fderiv ℝ g (f y, y) (fderiv ℝ f y v, v) = 0 at e3
    rw [e4, map_add] at e3
    exact eq_neg_of_add_eq_zero_left e3
  have e5 : fderiv ℝ f y = -((Lib.Critical.dx g (f y, y)).inverse.comp ((fderiv ℝ g (f y, y)).comp (ContinuousLinearMap.inr ℝ E Y))) := by
    rw [← ContinuousLinearMap.comp_neg, ← e2, ← ContinuousLinearMap.comp_assoc, (h1 _ (hst y hy)).1,
      ContinuousLinearMap.id_comp]
  rw [e5] at hfd
  exact hfd

end Implicit

/-! ## The critical field and the operators along it -/

/-- The bounds of the derivatives of the critical field. -/
def cS (K : Construction N ε) (W : LocalTerms N c Cj) (D : Lib.Critical.JetC K h) (G r ρB : ℝ) : ℕ → ℝ :=
  cImp (Lib.Critical.gM K W D) (2 * r + ρB) (2 * G) (r / 2)

/-- The bounds of the derivatives of the operator of the second derivative. -/
def cOp (K : Construction N ε) (W : LocalTerms N c Cj) (D : Lib.Critical.JetC K h) (G r ρB : ℝ) (k : ℕ) : ℝ :=
  2 * Fintype.card (Lib.Critical.BIdx (Lie N)) * Lib.Resolvent.cC (fun k => 1 * Lib.Critical.gM K W D (k + 1)) (fun k => max 0 (max (cS K W D G r ρB k) (max ρB 1))) k

namespace Pack

variable {L : Lib.Critical.Lat R Rc} {Sd : ℝ → ℝ} {G cM r ρB : ℝ} {Γ : Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N)}
  {Ψ : Field Rc (SU N) → Field R (SU N) → Field R (SU N) → ℝ}

theorem bd_grad (L : Lib.Critical.Lat R Rc) : Lib.Resolvent.BD (Lib.Critical.gM K W D) (Lib.Critical.latFam K W D.KJ D.CQ L).grad (Metric.ball 0 D.ρ) := by
  have hT := Lib.Critical.latFam_good K W D L
  exact ⟨hT.grad_smooth.1, fun k z hz => hT.grad_bound (Lib.Critical.decM_nonneg K W D.KJ_nonneg D.CQ_nonneg)
    (fun k e => (Lib.Critical.latFam_sum W D.KJ_nonneg D.CQ_nonneg L k e).2) z hz k⟩

theorem bd_sol (P : Pack K W D L Sd G cM r ρB Γ Ψ) : Lib.Resolvent.BD (cS K W D G r ρB) P.sol (Metric.ball 0 ρB) := by
  have hsub : ∀ w ∈ Metric.ball (0 : Lib.Critical.FE L.Fr (Lie N) × lp (fun _ : Link Rc => Lie N) ∞) (2 * r + ρB),
      w ∈ Metric.ball (0 : Lib.Critical.FE L.Fr (Lie N) × lp (fun _ : Link Rc => Lie N) ∞) D.ρ := fun w hw =>
    Metric.ball_subset_ball P.hr.lt.le hw
  have hn : ‖(L.emb N : _ →L[ℝ] L.ZP N)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul, Lib.Critical.norm_emb]
  have hg : Lib.Resolvent.BD (Lib.Critical.gM K W D) (Lib.Critical.gAB K W D L) (Metric.ball 0 (2 * r + ρB)) :=
    (bd_grad L).comp_clm Metric.isOpen_ball (L.emb N) hn fun w hw => Lib.Critical.emb_mem (hsub w hw)
  refine bd_implicit hg (fun w hw => ?_) Metric.isOpen_ball P.sol_smooth (fun B hB => ?_)
    (fun B hB => (P.sol_spec (mem_ball_zero_iff.1 hB)).1) fun B hB => (P.sol_spec (mem_ball_zero_iff.1 hB)).2
  · rw [Lib.Critical.dx_gAB (hsub w hw)]
    exact (P.exists_inv (by rw [Lib.Critical.norm_emb]; exact (mem_ball_zero_iff.1 hw).le)).2
  · have hB' := mem_ball_zero_iff.1 hB
    have hr := P.hr.r_pos
    rw [mem_ball_zero_iff, Prod.norm_mk]
    exact max_lt ((P.sol_spec hB').1.trans_lt (by linarith [P.hr.ρB_pos])) (by linarith)

theorem bd_zs (P : Pack K W D L Sd G cM r ρB Γ Ψ) :
    Lib.Resolvent.BD (fun k => max 0 (max (cS K W D G r ρB k) (max ρB 1))) P.zs (Metric.ball 0 ρB) := by
  have h1 := (Lib.Resolvent.bd_const (E := lp (fun _ : Link Rc => Lie N) ∞) (0 : Lib.Critical.FE L.Fr (Lie N)) (Metric.ball 0 ρB)).weaken
    (M' := fun _ => 0) fun _ => norm_zero.le
  have h2 := Lib.Resolvent.bd_clm (ContinuousLinearMap.id ℝ (lp (fun _ : Link Rc => Lie N) ∞)) ContinuousLinearMap.norm_id_le
    (s := Metric.ball 0 ρB) (R := ρB) fun x hx => (mem_ball_zero_iff.1 hx).le
  exact h1.prodMk (P.bd_sol.prodMk h2 Metric.isOpen_ball) Metric.isOpen_ball

theorem opR_eq (P : Pack K W D L Sd G cM r ρB Γ Ψ) {B : lp (fun _ : Link Rc => Lie N) ∞} (hB : ‖B‖ < ρB) :
    Lib.Resolvent.opR (P.Hker (P.zs B)) = thM N L (Lib.Critical.dx (Lib.Critical.latFam K W D.KJ D.CQ L).grad (P.zs B)) := by
  have hz := P.zs_mem hB
  have hrep := (Lib.Critical.latFam_good K W D L).rep_hk (Lib.Critical.latFam_decay K W D L) hz
  have hRS := (P.hdata hB).rs
  set T := Lib.Critical.dx (Lib.Critical.latFam K W D.KJ D.CQ L).grad (P.zs B)
  have key : ∀ (φ : ℂ →L[ℝ] ℝ) (hφ : ‖φ‖ ≤ 1) (y : Lib.Resolvent.CE (L.FL N)) (p : L.FL N),
      ∑' q, P.Hker (P.zs B) p q * φ (y q) = thR N L φ hφ T y p := by
    intro φ hφ y p
    have hs : Summable fun q => P.Hker (P.zs B) p q * φ (y q) := by
      refine Summable.of_norm_bounded (hRS.summable_apply y p) fun q => ?_
      rw [norm_mul, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left ((φ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hφ)) (norm_nonneg _)
    have hs' : Summable fun q : L.Fr × Lib.Critical.BIdx (Lie N) =>
        P.Hker (P.zs B) p ((L.flE N).symm q) * φ (y ((L.flE N).symm q)) := (L.flE N).symm.summable_iff.2 hs
    rw [← (L.flE N).symm.tsum_eq]
    refine (hs'.tsum_prod' fun _ => Summable.of_finite).trans ?_
    have hT1 := (hrep.summable_apply' (coordJ N L φ hφ y) (L.fl p).1).hasSum
    rw [← hrep.apply] at hT1
    have hT2 := hT1.mapL (innerSL ℝ (Lib.Critical.bas (Lie N) (L.fl p).2))
    have e1 : thR N L φ hφ T y p = innerSL ℝ (Lib.Critical.bas (Lie N) (L.fl p).2) (T (coordJ N L φ hφ y) (L.fl p).1) := by
      rw [innerSL_apply_apply, real_inner_comm]; rfl
    rw [e1, ← hT2.tsum_eq]
    refine tsum_congr fun e => ?_
    rw [tsum_fintype, coordJ_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm, innerSL_apply_apply, real_inner_comm]
    congr 1
    exact P.Hker_symm hz p _
  ext1 y; apply lp.ext; funext p
  have e1 : Lib.Resolvent.opR (P.Hker (P.zs B)) y p = ∑' q, (P.Hker (P.zs B) p q : ℂ) * y q := Lib.Resolvent.opK_apply hRS y p
  have e2 : thM N L T y p = thV N L T y p := thL_apply N L T y p
  have hs := (hRS.summable_apply y p).of_norm
  rw [e1, e2]
  apply Complex.ext
  · rw [Complex.re_tsum hs]
    refine (tsum_congr fun q => ?_).trans (key Complex.reCLM norm_re_le y p)
    rw [Complex.re_ofReal_mul]; rfl
  · rw [Complex.im_tsum hs]
    refine (tsum_congr fun q => ?_).trans (key Complex.imCLM norm_im_le y p)
    rw [Complex.im_ofReal_mul]; rfl

/-- **The operator of the second derivative along the critical field**, with bounds which do not depend on the lattice. -/
theorem bd_opR (P : Pack K W D L Sd G cM r ρB Γ Ψ) :
    Lib.Resolvent.BD (cOp K W D G r ρB) (fun B => Lib.Resolvent.opR (P.Hker (P.zs B))) (Metric.ball 0 ρB) := by
  have h1 := Lib.Resolvent.bd_comp Metric.isOpen_ball Metric.isOpen_ball (bd_dx (bd_grad (W := W) (D := D) L) Metric.isOpen_ball) P.bd_zs
    fun B hB => P.zs_mem (mem_ball_zero_iff.1 hB)
  exact (h1.clm_comp Metric.isOpen_ball (thM N L) (norm_thM_le N L)).congr Metric.isOpen_ball
    fun B hB => P.opR_eq (mem_ball_zero_iff.1 hB)

end Pack

end YMFlow.M2.Proofs.CritCoeff
