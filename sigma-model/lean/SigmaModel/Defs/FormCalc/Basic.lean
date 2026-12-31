module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import SigmaModel.Defs.Forms

/-!
# b.form-complex, x.s1415.speeds: forms of every degree (paper, L228–L241, L5735)

`ι` is a finite set of sites, `ν` a law on `Config ι n`, `𝕜` is `ℝ` or `ℂ`. A smooth form of degree
`p` is the restriction to the product of spheres of a smooth ambient form on `ι → ℝⁿ`. Its
components are its values on the tangent vectors `Π_{q_x} e_i`; the label of a component is the
site `x`. So `d` is the ambient `d` on tangent vectors, and there is no chart and no curvature term.

* `Smooth.ext w a` is `d_w a`, `d_w = ∑_x w_x d_x`, for site speeds `w` (L5735). Unit speeds give
  `d`.
* `FormSp 𝕜 ν p` is the Hilbert space of square integrable `p`-forms, with the norm
  `‖V‖² = ∫ (1/p!) ∑_I |V_I|² dν` (L230). The factor is in `arr`, `component` removes it.
* `Smooth.d w a` is the same form as an ambient one, and `d_w d_w = 0` is `Smooth.ext_d`.
* `extGraph 𝕜 ν w p` is the graph of the closure of `d_w` from smooth forms, from degree `p` to
  `p + 1`. It is a closed subspace, to which the statements in `Bg.HilbertResidual` and
  `Bg.Spectrum` apply.
-/

@[expose] public section

open MeasureTheory ContinuousAlternatingMap
open scoped ContDiff InnerProductSpace

namespace SigmaModel.FormCalc

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Index of a component of a `p`-form: `p` pairs of a site and a coordinate. -/
abbrev Idx (ι : Type*) (n p : ℕ) : Type _ := Fin p → ι × Fin n

open Classical in
/-- The vector `Π_{u_x} e_i` in the coordinate at `x`, for an ambient point `u`. -/
noncomputable def ambFrame {ι : Type*} (u : ι → Amb n) (a : ι × Fin n) : ι → Amb n :=
  Pi.single a.1 (tang (u a.1) (basisVec a.2))

/-- The tangent vector `Π_{q_x} e_i` in the spin at `x`. For fixed `x` they are a Parseval frame. -/
noncomputable def frame {ι : Type*} (q : Config ι n) (a : ι × Fin n) : ι → Amb n :=
  ambFrame (ambient q) a

/-- A smooth ambient form of degree `p`. -/
structure Smooth (𝕜 : Type*) [RCLike 𝕜] (ι : Type*) [Fintype ι] (n p : ℕ) where
  /-- the alternating form at each ambient point -/
  toFun : (ι → Amb n) → (ι → Amb n) [⋀^Fin p]→L[ℝ] 𝕜
  /-- smoothness -/
  smooth : ContDiff ℝ ∞ toFun

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The component `I` as a smooth function on the ambient space. -/
noncomputable def Smooth.coeff {𝕜 : Type*} [RCLike 𝕜] {p : ℕ} (a : Smooth 𝕜 ι n p) (I : Idx ι n p)
    (u : ι → Amb n) : 𝕜 :=
  a.toFun u fun k => ambFrame u (I k)

/-- Components on the product of spheres. -/
noncomputable def Smooth.val {𝕜 : Type*} [RCLike 𝕜] {p : ℕ} (a : Smooth 𝕜 ι n p) (q : Config ι n)
    (I : Idx ι n p) : 𝕜 :=
  a.coeff I (ambient q)

/-- Components of `d_w a`, `d_w = ∑_x w_x d_x`: alternating sum over the slot of the derivative. -/
noncomputable def Smooth.ext {𝕜 : Type*} [RCLike 𝕜] {p : ℕ} (w : ι → ℝ) (a : Smooth 𝕜 ι n p)
    (q : Config ι n) (J : Idx ι n (p + 1)) : 𝕜 :=
  ∑ k : Fin (p + 1), (-1 : 𝕜) ^ (k : ℕ) * (w (J k).1 : 𝕜) *
    fderiv ℝ a.toFun (ambient q) (frame q (J k)) fun l => frame q (J (k.succAbove l))

/-- Components of `δ_w a` for the density `e^{-U}`, the adjoint of `d_w` (L229, L5735):
`∑_b w_b (-∂_b + ∂_b U) a_{bI}` over the tangent vectors `b`. -/
noncomputable def Smooth.codiff {𝕜 : Type*} [RCLike 𝕜] {p : ℕ} (U : (ι → Amb n) → ℝ) (w : ι → ℝ)
    (a : Smooth 𝕜 ι n (p + 1)) (q : Config ι n) (I : Idx ι n p) : 𝕜 :=
  ∑ b : ι × Fin n, (w b.1 : 𝕜) *
    (((fderiv ℝ U (ambient q) (frame q b) : ℝ) : 𝕜) * a.val q (Fin.cons b I) -
      fderiv ℝ (a.coeff (Fin.cons b I)) (ambient q) (frame q b))

/-- Arrays of components, with the Euclidean norm. -/
abbrev Arr (ι : Type*) [Fintype ι] (n p : ℕ) : Type _ := EuclideanSpace 𝕜 (Idx ι n p)

variable {𝕜}

/-- The array of a form with components `V`. The factor gives `‖arr V‖² = (1/p!) ∑_I |V_I|²`. -/
noncomputable def arr {p : ℕ} (V : Idx ι n p → 𝕜) : Arr 𝕜 ι n p :=
  WithLp.toLp 2 fun I => (((Real.sqrt p.factorial)⁻¹ : ℝ) : 𝕜) * V I

/-- The components of a form from its array, the inverse of `arr`. -/
noncomputable def component {p : ℕ} (v : Arr 𝕜 ι n p) (I : Idx ι n p) : 𝕜 :=
  ((Real.sqrt p.factorial : ℝ) : 𝕜) * v I

variable (𝕜)

open Classical in
/-- Alternating arrays which are tangential in every index, at the configuration `q`. -/
def fibre (q : Config ι n) (p : ℕ) : Submodule 𝕜 (Arr 𝕜 ι n p) where
  carrier := {v | (∀ (I : Idx ι n p) (k l : Fin p), k ≠ l → v (I ∘ Equiv.swap k l) = -v I) ∧
    ∀ (I : Idx ι n p) (k : Fin p) (x : ι),
      ∑ i, (((q x : Amb n) i : ℝ) : 𝕜) * v (Function.update I k (x, i)) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro v v' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨fun I k l h => ?_, fun I k x => ?_⟩
    · simp only [PiLp.add_apply, h1 I k l h, h1' I k l h]; ring
    · simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib, h2 I k x, h2' I k x, add_zero]
  smul_mem' := by
    rintro c v ⟨h1, h2⟩
    refine ⟨fun I k l h => ?_, fun I k x => ?_⟩
    · simp only [PiLp.smul_apply, h1 I k l h, smul_eq_mul]; ring
    · have h := h2 I k x
      simp only [PiLp.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, h, mul_zero]

/-- Square integrable forms of degree `p`, as a subspace of the square integrable arrays. -/
def formSpace (ν : Measure (Config ι n)) (p : ℕ) : Submodule 𝕜 (Lp (Arr 𝕜 ι n p) 2 ν) where
  carrier := {V | ∀ᵐ q ∂ν, V q ∈ fibre 𝕜 q p}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero (Arr 𝕜 ι n p) 2 ν] with q hq
    rw [hq]; exact Submodule.zero_mem _
  add_mem' := by
    intro V V' h h'
    filter_upwards [h, h', Lp.coeFn_add V V'] with q hq hq' ha
    rw [ha]; exact Submodule.add_mem _ hq hq'
  smul_mem' := by
    intro c V h
    filter_upwards [h, Lp.coeFn_smul c V] with q hq ha
    rw [ha]; exact Submodule.smul_mem _ c hq

/-- The Hilbert space of square integrable `p`-forms. -/
abbrev FormSp (ν : Measure (Config ι n)) (p : ℕ) : Type _ := ↥(formSpace 𝕜 ν p)

theorem isClosed_fibre (q : Config ι n) (p : ℕ) : IsClosed (fibre 𝕜 q p : Set (Arr 𝕜 ι n p)) :=
  (fibre 𝕜 q p).closed_of_finiteDimensional

theorem isClosed_formSpace (ν : Measure (Config ι n)) (p : ℕ) :
    IsClosed (formSpace 𝕜 ν p : Set (Lp (Arr 𝕜 ι n p) 2 ν)) := by
  refine IsSeqClosed.isClosed fun u V hu hV => ?_
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hV).exists_seq_tendsto_ae
  have h : ∀ᵐ q ∂ν, ∀ k, u k q ∈ fibre 𝕜 q p := ae_all_iff.2 hu
  change ∀ᵐ q ∂ν, V q ∈ fibre 𝕜 q p
  filter_upwards [h, hφ] with q hq hl
  exact (isClosed_fibre 𝕜 q p).mem_of_tendsto hl (.of_forall fun k => hq _)

instance (ν : Measure (Config ι n)) (p : ℕ) : CompleteSpace (FormSp 𝕜 ν p) :=
  (isClosed_formSpace 𝕜 ν p).completeSpace_coe

/-- The closed linear relation generated by the smooth exterior derivative `d_w` in the law `ν`,
from `p`-forms to `(p + 1)`-forms. On smooth exponential laws it is the graph of an operator
(`Bg.ExtGraphClosed.Stmt`). -/
noncomputable def extGraph (ν : Measure (Config ι n)) (w : ι → ℝ) (p : ℕ) :
    Submodule 𝕜 (WithLp 2 (FormSp 𝕜 ν p × FormSp 𝕜 ν (p + 1))) :=
  (Submodule.span 𝕜 {P | ∃ a : Smooth 𝕜 ι n p,
    (P.fst : Config ι n → Arr 𝕜 ι n p) =ᵐ[ν] (fun q => arr (a.val q)) ∧
    (P.snd : Config ι n → Arr 𝕜 ι n (p + 1)) =ᵐ[ν] fun q => arr (a.ext w q)}).topologicalClosure

instance (ν : Measure (Config ι n)) (w : ι → ℝ) (p : ℕ) : CompleteSpace (extGraph 𝕜 ν w p) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

variable {𝕜} {p : ℕ}

/-- The diagonal map of the site speeds on tangent vectors. -/
noncomputable def speedMap (w : ι → ℝ) : (ι → Amb n) →L[ℝ] (ι → Amb n) :=
  ContinuousLinearMap.pi fun x => w x • ContinuousLinearMap.proj x

/-- `d_w a` as a smooth ambient form: Mathlib's exterior derivative, with the derivative rescaled by
the speeds. -/
noncomputable def Smooth.d (w : ι → ℝ) (a : Smooth 𝕜 ι n p) : Smooth 𝕜 ι n (p + 1) where
  toFun q := alternatizeUncurryFin ((fderiv ℝ a.toFun q).comp (speedMap w))
  smooth := by
    have h : ContDiff ℝ ∞ (fderiv ℝ a.toFun) := a.smooth.fderiv_right (by simp)
    exact (alternatizeUncurryFinCLM ℝ (ι → Amb n) 𝕜).contDiff.comp (h.clm_comp contDiff_const)

omit [Fintype ι] in
theorem speedMap_frame (w : ι → ℝ) (q : Config ι n) (a : ι × Fin n) :
    speedMap w (frame q a) = w a.1 • frame q a := by
  classical
  funext x
  by_cases h : x = a.1
  · subst h; simp [speedMap]
  · simp [speedMap, frame, ambFrame, Pi.single_eq_of_ne h]

theorem Smooth.val_d (w : ι → ℝ) (a : Smooth 𝕜 ι n p) : (a.d w).val = a.ext w := by
  funext q J
  simp only [Smooth.val, Smooth.coeff, Smooth.ext, Smooth.d, alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ • (fderiv ℝ a.toFun (ambient q) (speedMap w (frame q (J k)))) _ = _
  rw [speedMap_frame, map_smul]
  simp only [ContinuousAlternatingMap.smul_apply, zsmul_eq_mul, RCLike.real_smul_eq_coe_mul,
    mul_assoc, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

omit [Fintype ι] in
private theorem fderiv_clm_fderiv {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (K : (E →L[ℝ] F) →L[ℝ] G) {f : E → F} (hf : ContDiff ℝ ∞ f) (q : E) :
    fderiv ℝ (fun y => K (fderiv ℝ f y)) q = K.comp (fderiv ℝ (fderiv ℝ f) q) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact (K.hasFDerivAt.comp q (h.differentiable (by simp) q).hasFDerivAt).fderiv

theorem Smooth.ext_d (w : ι → ℝ) (a : Smooth 𝕜 ι n p) : (a.d w).ext w = 0 := by
  have key : ((a.d w).d w).toFun = 0 := by
    funext q
    have hs : IsSymmSndFDerivAt ℝ a.toFun q := a.smooth.contDiffAt.isSymmSndFDerivAt (by simp)
    let C := (ContinuousLinearMap.compL ℝ (ι → Amb n) (ι → Amb n)
      ((ι → Amb n) [⋀^Fin p]→L[ℝ] 𝕜)).flip (speedMap w)
    let K := (alternatizeUncurryFinCLM ℝ (ι → Amb n) 𝕜 (n := p)).comp C
    have hc := fderiv_clm_fderiv K a.smooth q
    have h1 : ((a.d w).d w).toFun q = alternatizeUncurryFin
      ((fderiv ℝ (fun y => K (fderiv ℝ a.toFun y)) q).comp (speedMap w)) := rfl
    rw [h1, hc]
    exact alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
      (f := (C.comp (fderiv ℝ (fderiv ℝ a.toFun) q)).comp (speedMap w))
      (fun u v => hs (speedMap w u) (speedMap w v))
  rw [← Smooth.val_d]
  funext q J
  simp [Smooth.val, Smooth.coeff, key]

end SigmaModel.FormCalc
