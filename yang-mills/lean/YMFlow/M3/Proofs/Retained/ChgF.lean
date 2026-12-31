module

public import YMFlow.M3.Proofs.Retained.CritV
public import YMFlow.M3.Proofs.Retained.TorF

/-!
# x.retained, stage D4: a critical family in another chart

`φ` has the critical family `c` (Laplace's method in the chart `exp(y)`), and `Ψ(a,B) = φ(g(a),h(B))` near `0`. Then
`u = k ∘ c ∘ h` (`k` the inverse of `g`) is a critical family of `Ψ` (`Chg.fam`), the critical values agree (`Chg.val`), and the second
derivatives in the free directions satisfy `det Ψ'' = (det Dg)² det φ''` (`Chg.det`). With the Jacobian identity of the density this
gives the one-loop function in the new chart (`Chg.one`).
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology Matrix
open YMFlow.Lib.Laplace

namespace YMFlow.M3.Proofs.Retained

open Cr

section Abs

variable {E E' P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup P]
  [NormedSpace ℝ P]

/-- The data of a change of chart. -/
structure Chg (φ : E' × P → ℝ) (c : P → E') (Ψ : E × P → ℝ) (g : E → E') (k : E' → E) (h : P → P) : Prop where
  hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ
  hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c
  crit : ∀ᶠ B in 𝓝 (h 0), pd1 φ (c B, B) = 0
  hg : ContDiffAt ℝ (5 : ℕ) g 0
  hk : ContDiffAt ℝ (5 : ℕ) k (c (h 0))
  hh : ContDiffAt ℝ (5 : ℕ) h 0
  k0 : k (c (h 0)) = 0
  gk : ∀ᶠ y in 𝓝 (c (h 0)), g (k y) = y
  eq : Ψ =ᶠ[𝓝 0] fun x => φ (g x.1, h x.2)

/-- The critical family in the new chart. -/
def chU (c : P → E') (k : E' → E) (h : P → P) (B : P) : E := k (c (h B))

/-- A second derivative along a slice. -/
theorem slice2 {F : E × P → ℝ} {a : E} {q : P} (hF : ContDiffAt ℝ (2 : ℕ) F (a, q)) (v w : E) :
    D2 (fun a => F (a, q)) a v w = D2 F (a, q) (v, 0) (w, 0) := by
  have hw : ∀ a : E, HasFDerivAt (fun a : E => (a, q)) (ContinuousLinearMap.inl ℝ E P) a := fun a => hasFDerivAt_prodMk_left a q
  have hs : ContDiffAt ℝ (2 : ℕ) (fun a : E => (a, q)) a := contDiffAt_id.prodMk contDiffAt_const
  have e2 : D2 (fun a : E => (a, q)) a v w = 0 := by
    have : fderiv ℝ (fun a : E => (a, q)) = fun _ => ContinuousLinearMap.inl ℝ E P := funext fun a => (hw a).fderiv
    unfold D2; rw [this, (hasFDerivAt_const _ _).fderiv]; rfl
  have q := comp2 (G := F) (w := fun a : E => (a, q)) (x := a) hF hs v w
  rw [q, e2, map_zero, add_zero, (hw a).fderiv]
  rfl

theorem slice1 {F : E × P → ℝ} {a : E} {q : P} (hF : DifferentiableAt ℝ F (a, q)) : fderiv ℝ (fun a => F (a, q)) a = pd1 F (a, q) :=
  (HasFDerivAt.comp (g := F) (f := fun a : E => (a, q)) a hF.hasFDerivAt (hasFDerivAt_prodMk_left a q)).fderiv

variable {φ : E' × P → ℝ} {c : P → E'} {Ψ : E × P → ℝ} {g : E → E'} {k : E' → E} {h : P → P} (C : Chg φ c Ψ g k h)

include C

theorem Chg.u0 : chU c k h 0 = 0 := C.k0

theorem Chg.smU : ContDiffAt ℝ (5 : ℕ) (chU c k h) 0 :=
  ContDiffAt.comp (g := k) (f := fun B => c (h B)) 0 C.hk (ContDiffAt.comp (g := c) (f := h) 0 (contDiff_infty.1 C.hc 5).contDiffAt C.hh)

theorem Chg.lim : Tendsto (fun B => c (h B)) (𝓝 0) (𝓝 (c (h 0))) :=
  (C.hc.continuous.continuousAt (x := h 0)).tendsto.comp C.hh.continuousAt.tendsto

theorem Chg.limU : Tendsto (fun B => (chU c k h B, B)) (𝓝 0) (𝓝 (0 : E × P)) := by
  have h1 := C.smU.continuousAt.tendsto
  rw [C.u0] at h1
  exact h1.prodMk_nhds tendsto_id

theorem Chg.gu : ∀ᶠ B in 𝓝 (0 : P), g (chU c k h B) = c (h B) := C.lim.eventually C.gk

theorem Chg.smΨ : ContDiffAt ℝ (5 : ℕ) Ψ 0 := by
  have h1 : ContDiffAt ℝ (5 : ℕ) (fun x : E × P => (g x.1, h x.2)) 0 :=
    (ContDiffAt.comp (g := g) (f := Prod.fst) (0 : E × P) C.hg contDiffAt_fst).prodMk
      (ContDiffAt.comp (g := h) (f := Prod.snd) (0 : E × P) C.hh contDiffAt_snd)
  exact (ContDiffAt.comp (g := φ) (0 : E × P) (contDiff_infty.1 C.hφ 5).contDiffAt h1).congr_of_eventuallyEq C.eq

/-- Near `0` the slices of `Ψ` at the critical family are slices of `φ`. -/
theorem Chg.slice : ∀ᶠ B in 𝓝 (0 : P), (fun a => Ψ (a, B)) =ᶠ[𝓝 (chU c k h B)] fun a => φ (g a, h B) := by
  filter_upwards [C.limU.eventually C.eq.eventually_nhds] with B hB
  exact (Continuous.prodMk_left B).continuousAt.eventually hB

theorem Chg.smg : ∀ᶠ B in 𝓝 (0 : P), ContDiffAt ℝ (2 : ℕ) g (chU c k h B) := by
  have h1 := C.smU.continuousAt.tendsto
  rw [C.u0] at h1
  exact h1.eventually ((sm_le C.hg (by norm_num : 2 ≤ 5)).eventually (by simp))

theorem Chg.smΨ' : ∀ᶠ B in 𝓝 (0 : P), ContDiffAt ℝ (2 : ℕ) Ψ (chU c k h B, B) :=
  C.limU.eventually ((sm_le C.smΨ (by norm_num : 2 ≤ 5)).eventually (by simp))

theorem Chg.critΨ : ∀ᶠ B in 𝓝 (0 : P), pd1 Ψ (chU c k h B, B) = 0 := by
  filter_upwards [C.slice, C.smg, C.smΨ', C.gu, C.hh.continuousAt.eventually C.crit] with B h1 h2 h3 h4 h5
  rw [← slice1 (h3.differentiableAt (by simp)), h1.fderiv_eq]
  have hd : DifferentiableAt ℝ φ (g (chU c k h B), h B) := C.hφ.contDiffAt.differentiableAt (by simp)
  have q := (HasFDerivAt.comp (g := fun y => φ (y, h B)) (f := g) (chU c k h B)
    (HasFDerivAt.comp (g := φ) (f := fun y : E' => (y, h B)) _ hd.hasFDerivAt (hasFDerivAt_prodMk_left _ (h B)))
    (h2.differentiableAt (by simp)).hasFDerivAt).fderiv
  have e : fderiv ℝ (fun a => φ (g a, h B)) (chU c k h B) = (pd1 φ (g (chU c k h B), h B)).comp (fderiv ℝ g (chU c k h B)) := q
  rw [e, h4, h5, ContinuousLinearMap.zero_comp]

/-- **The critical family of `Ψ`.** -/
theorem Chg.fam : Fam Ψ (chU c k h) (ContinuousLinearMap.inl ℝ E P) (ContinuousLinearMap.inr ℝ E P) where
  hΨ := by
    have e : ContinuousLinearMap.inl ℝ E P (chU c k h 0) + ContinuousLinearMap.inr ℝ E P 0 = 0 := by rw [C.u0]; simp
    rw [e]; exact C.smΨ
  hu := sm_le C.smU (by norm_num)
  hc := by
    filter_upwards [C.critΨ] with B hB e
    have e1 : ContinuousLinearMap.inl ℝ E P (chU c k h B) + ContinuousLinearMap.inr ℝ E P B = (chU c k h B, B) := by simp
    rw [e1]
    exact DFunLike.congr_fun hB e

/-- **The critical values agree.** -/
theorem Chg.val : ∀ᶠ B in 𝓝 (0 : P), Ψ (chU c k h B, B) = φ (c (h B), h B) := by
  filter_upwards [C.limU.eventually C.eq, C.gu] with B h1 h2
  rw [h1]; simp only [h2]

/-- The second derivative in the free directions. -/
theorem Chg.hess : ∀ᶠ B in 𝓝 (0 : P), ∀ v w : E, D2 Ψ (chU c k h B, B) (v, 0) (w, 0) =
    D2 φ (c (h B), h B) (fderiv ℝ g (chU c k h B) v, 0) (fderiv ℝ g (chU c k h B) w, 0) := by
  filter_upwards [C.slice, C.smg, C.smΨ', C.gu, C.hh.continuousAt.eventually C.crit] with B h1 h2 h3 h4 h5 v w
  have hφ2 : ∀ x, ContDiffAt ℝ (2 : ℕ) φ x := fun x => (contDiff_infty.1 C.hφ 2).contDiffAt
  have hs : ContDiffAt ℝ (2 : ℕ) (fun y => φ (y, h B)) (g (chU c k h B)) :=
    ContDiffAt.comp (g := φ) (f := fun y : E' => (y, h B)) _ (hφ2 _) (contDiffAt_id.prodMk contDiffAt_const)
  have q := comp2 (G := fun y => φ (y, h B)) (w := g) (x := chU c k h B) hs h2 v w
  rw [← slice2 h3, D2_congr h1, q, slice1 ((hφ2 _).differentiableAt (by simp)), h4, h5, slice2 (hφ2 _)]
  simp

end Abs

section Det

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The matrix of the second derivative in the free directions. -/
def frM (F : EuclideanSpace ℝ ι × P → ℝ) (x : EuclideanSpace ℝ ι × P) : Matrix ι ι ℝ := fun i j =>
  D2 F x (EuclideanSpace.single i 1, 0) (EuclideanSpace.single j 1, 0)

omit [DecidableEq ι] in
theorem D2_pd2 {F : EuclideanSpace ℝ ι × P → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (x : EuclideanSpace ℝ ι × P)
    (v w : EuclideanSpace ℝ ι) : pd2 F x v w = D2 F x (v, 0) (w, 0) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x := sm_df (n := 0) (sm_fd (contDiff_infty.1 hF 2).contDiffAt)
  have h := (hd.hasFDerivAt.clm_comp (hasFDerivAt_const (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ ι) P) x)).fderiv
  have h' : fderiv ℝ (pd1 F) x = _ := h
  unfold pd2
  rw [h']
  simp [D2]

theorem frM_hesM {F : EuclideanSpace ℝ ι × P → ℝ} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (c : P → EuclideanSpace ℝ ι) (B : P) :
    frM F (c B, B) = hesM F c B := Matrix.ext fun _ _ => (D2_pd2 hF _ _ _).symm

/-- The matrix of a linear map in the standard basis. -/
def stM (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) : Matrix ι ι ℝ := fun i j => T (EuclideanSpace.single j 1) i

theorem stM_det (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) : (stM T).det = T.det := by
  have e : stM T = LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis (EuclideanSpace.basisFun ι ℝ).toBasis T.toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp [stM]
  rw [e, LinearMap.det_toMatrix]

theorem sum_single (x : EuclideanSpace ℝ ι) : ∑ i, x i • EuclideanSpace.single i (1 : ℝ) = x := by
  ext j; simp [Pi.single_apply]

/-- The congruence of the quadratic forms. -/
theorem frM_congr {F : EuclideanSpace ℝ ι × P → ℝ} {x : EuclideanSpace ℝ ι × P} (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (i j : ι) :
    D2 F x (T (EuclideanSpace.single i 1), 0) (T (EuclideanSpace.single j 1), 0) = ((stM T)ᵀ * frM F x * stM T) i j := by
  have e : ∀ v : EuclideanSpace ℝ ι, (v, (0 : P)) = ∑ i, v i • (EuclideanSpace.single i (1 : ℝ), (0 : P)) := fun v => by
    have h := congrArg (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ ι) P) (sum_single v)
    rw [map_sum] at h
    simpa using h.symm
  rw [e (T _), e (T (EuclideanSpace.single j 1)), D2]
  simp only [map_sum, map_smul, _root_.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, stM, frM, D2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

variable {φ : EuclideanSpace ℝ ι × P → ℝ} {c : P → EuclideanSpace ℝ ι} {Ψ : EuclideanSpace ℝ ι × P → ℝ}
  {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {h : P → P} (C : Chg φ c Ψ g k h)

include C

/-- **The determinants.** -/
theorem Chg.det : ∀ᶠ B in 𝓝 (0 : P), (frM Ψ (chU c k h B, B)).det = (fderiv ℝ g (chU c k h B)).det ^ 2 * (hesM φ c (h B)).det := by
  filter_upwards [C.hess] with B hB
  have e : frM Ψ (chU c k h B, B) = (stM (fderiv ℝ g (chU c k h B)))ᵀ * hesM φ c (h B) * stM (fderiv ℝ g (chU c k h B)) := by
    rw [← frM_hesM C.hφ]
    ext i j
    rw [← frM_congr]
    exact hB _ _
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, stM_det]; ring

omit [DecidableEq ι] in
/-- The derivative of the chart is invertible at the family. -/
theorem Chg.dg : ∀ᶠ B in 𝓝 (0 : P), (fderiv ℝ g (chU c k h B)).det ≠ 0 := by
  have h1 : ∀ᶠ y in 𝓝 (c (h 0)), ContDiffAt ℝ (5 : ℕ) k y := C.hk.eventually (by simp)
  filter_upwards [C.smg, C.lim.eventually C.gk.eventually_nhds, C.lim.eventually h1] with B h2 h3 h4 h5
  have q := (HasFDerivAt.comp (g := g) (f := k) (c (h B)) (h2.differentiableAt (by simp)).hasFDerivAt
    (h4.differentiableAt (by simp)).hasFDerivAt).fderiv
  have e : fderiv ℝ (fun y => g (k y)) (c (h B)) = ContinuousLinearMap.id ℝ _ := by
    rw [Filter.EventuallyEq.fderiv_eq (f₁ := fun y => g (k y)) (f := fun y => y) h3]; exact fderiv_fun_id
  have q' : fderiv ℝ (fun y => g (k y)) (c (h B)) = (fderiv ℝ g (chU c k h B)).comp (fderiv ℝ k (c (h B))) := q
  have d : ((fderiv ℝ g (chU c k h B)).comp (fderiv ℝ k (c (h B)))).det = 1 := by rw [← q', e]; exact LinearMap.det_id
  have d' : ((fderiv ℝ g (chU c k h B)).comp (fderiv ℝ k (c (h B)))).det = (fderiv ℝ g (chU c k h B)).det * (fderiv ℝ k (c (h B))).det :=
    LinearMap.det_comp _ _
  rw [d', h5, zero_mul] at d
  exact zero_ne_one d

/-- **The one-loop function in the new chart**, from the Jacobian identity of the density. -/
theorem Chg.one {A : EuclideanSpace ℝ ι → ℝ} {m : EuclideanSpace ℝ ι → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hA : ∀ᶠ a in 𝓝 (0 : EuclideanSpace ℝ ι), A (g a) * |(fderiv ℝ g a).det| = κ * Real.exp (-m a))
    (hp : ∀ᶠ B in 𝓝 (h 0), 0 < (hesM φ c B).det) :
    ∀ᶠ B in 𝓝 (0 : P), -Real.log (A (c (h B))) + Real.log (hesM φ c (h B)).det / 2 =
      m (chU c k h B) + Real.log (frM Ψ (chU c k h B, B)).det / 2 - Real.log κ := by
  have h1 := C.smU.continuousAt.tendsto
  rw [C.u0] at h1
  filter_upwards [C.det, C.dg, C.gu, h1.eventually hA, C.hh.continuousAt.eventually hp] with B h2 h3 h4 h5 h6
  have hd : 0 < |(fderiv ℝ g (chU c k h B)).det| := abs_pos.2 h3
  have hA' : 0 < A (c (h B)) := by
    rw [h4] at h5
    exact pos_of_mul_pos_left (by rw [h5]; positivity) hd.le
  have e := congrArg Real.log h5
  rw [h4, Real.log_mul hA'.ne' hd.ne', Real.log_mul hκ.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_abs] at e
  rw [h2, Real.log_mul (pow_ne_zero 2 h3) h6.ne', Real.log_pow]
  push_cast
  linarith

end Det

end YMFlow.M3.Proofs.Retained
