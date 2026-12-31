module

public import YMFlow.M3.Proofs.VacuumGraphs.GamD
public import YMFlow.M3.Proofs.VacuumGraphs.Coords
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import YMFlow.Lib.Laplace.RY1

/-!
# The local diffeomorphism `Ξ(φ, w) = Γ_{exp(-φ)}(j w)` (B:21-23)

The derivative of `(ψ, X) ↦ Γ_{exp(-ψ)}(X)` at `(0, X)` is `(φ, Y) ↦ 𝒟_U(X)φ + Y` (`fderiv_Gm_zero`); `DL U X` is the
linear map `φ ↦ 𝒟_U(X)φ`, whose matrix on the internal gauge labels is `dMat b U X` (`toMatrix_DL`). The map
`Ξ = Xi U b` from internal gauge coordinates and free coordinates to the fields has the derivative `[𝒟_U(0) | j]` at
`0` (`fderiv_Xi`), injective when `U` is one on the tree (TreeSq `tree_inj`), hence a local inverse `Λ`, smooth at
`0` (`exists_inv_Xi`, Mathlib's inverse function theorem): every field near `0` is `Γ_{exp(-φ)}(j w)`, the gauge
transform by an internal gauge transformation of a field which vanishes on the tree.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow.Lib.Haar (Og Bg isOpen_Bg logSU_expSU_of_Bg jMat crdE jfld)
open YMFlow.Lib.Laplace (IntLab crdE_jfld dMat garg gexp gfld zero_mem_Bg)

open YMFlow Filter Topology Set Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} {Lc : ℕ+} (U : Field (Torus L) (SU N))

/-- The pair map `(ψ, X) ↦ Γ_{exp(-ψ)}(X)`. -/
def Gm2 (p : (Pt (Torus L) → Lie N) × Field (Torus L) (Lie N)) : Field (Torus L) (Lie N) := Gm U p.1 p.2

theorem garg_mem_of_Bg {X : Field (Torus L) (Lie N)} (hX : ∀ e, X e ∈ Bg N) (e : Link (Torus L)) :
    garg U (gexp 0) X e ∈ Og N := by
  rw [garg_gexp_zero]; exact (hX e).2

theorem Gm_zero (X : Field (Torus L) (Lie N)) (hX : ∀ e, X e ∈ Bg N) : Gm U 0 X = X := by
  rw [Gm, gexp_zero]; exact gam_one U X fun e => logSU_expSU_of_Bg (hX e)

theorem eventually_Bg {X : Field (Torus L) (Lie N)} (hX : ∀ e, X e ∈ Bg N) :
    ∀ᶠ X' in 𝓝 X, ∀ e, X' e ∈ Bg N :=
  eventually_all.2 fun e => (continuous_apply e).continuousAt.preimage_mem_nhds (isOpen_Bg.mem_nhds (hX e))

/-- **The derivative of `(ψ, X) ↦ Γ_{exp(-ψ)}(X)` at `(0, X)`** is `(φ, Y) ↦ 𝒟_U(X)φ + Y`. -/
theorem fderiv_Gm_zero (X : Field (Torus L) (Lie N)) (hX : ∀ e, X e ∈ Bg N) (φ : Pt (Torus L) → Lie N)
    (Y : Field (Torus L) (Lie N)) : fderiv ℝ (Gm2 U) (0, X) (φ, Y) = gaugeDerivD U X φ + Y := by
  have hd : DifferentiableAt ℝ (Gm2 U) (0, X) :=
    (contDiffAt_Gm U 0 X (garg_mem_of_Bg U hX)).differentiableAt (by simp)
  set T := fderiv ℝ (Gm2 U) (0, X)
  have hT := hd.hasFDerivAt
  have e0 : (φ, Y) = (φ, (0 : Field (Torus L) (Lie N))) + (0, Y) := by simp
  rw [e0, map_add]
  congr 1
  · have hl : HasDerivAt (fun s : ℝ => (s • φ, X)) (φ, (0 : Field (Torus L) (Lie N))) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const φ |>.congr_deriv (one_smul ℝ φ)).prodMk (hasDerivAt_const _ _)
    have hc := hT.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    exact hc.unique (hasDerivAt_Gm U X (fun e => (hX e).2) φ)
  · have hl : HasFDerivAt (fun X' : Field (Torus L) (Lie N) => ((0 : Pt (Torus L) → Lie N), X'))
        (ContinuousLinearMap.inr ℝ (Pt (Torus L) → Lie N) (Field (Torus L) (Lie N))) X :=
      (ContinuousLinearMap.inr ℝ (Pt (Torus L) → Lie N) (Field (Torus L) (Lie N))).hasFDerivAt
    have hc := hT.comp X hl
    have hid : (fun X' => Gm2 U ((0 : Pt (Torus L) → Lie N), X')) =ᶠ[𝓝 X] fun X' => X' := by
      filter_upwards [eventually_Bg hX] with X' hX'
      exact Gm_zero U X' hX'
    have hc' := hc.congr_of_eventuallyEq hid.symm
    have := congrArg (fun T' : Field (Torus L) (Lie N) →L[ℝ] Field (Torus L) (Lie N) => T' Y)
      (hc'.unique (hasFDerivAt_id X))
    simpa using this

/-- `𝒟_U(X)` as a continuous linear map of the gauge functions. -/
def DL (X : Field (Torus L) (Lie N)) : (Pt (Torus L) → Lie N) →L[ℝ] Field (Torus L) (Lie N) :=
  (fderiv ℝ (Gm2 U) (0, X)).comp (ContinuousLinearMap.inl ℝ _ _)

theorem DL_apply (X : Field (Torus L) (Lie N)) (hX : ∀ e, X e ∈ Bg N) (φ : Pt (Torus L) → Lie N) :
    DL U X φ = gaugeDerivD U X φ := by
  rw [DL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, fderiv_Gm_zero U X hX, add_zero]

/-- The matrix of `𝒟_U(X)` on the internal gauge labels is `dMat`. -/
theorem toMatrix_DL (X : Field (Torus L) (Lie N)) (hX : ∀ e, X e ∈ Bg N) :
    LinearMap.toMatrix (Pi.basisFun ℝ _) fB ((DL U X).toLinearMap ∘ₗ gfld b L N) = dMat b U X := by
  ext i φ
  rw [toMatrix_comp_gfld, ContinuousLinearMap.coe_coe, DL_apply U X hX]
  unfold dMat gaugeDKer
  congr
  exact Subsingleton.elim _ _

/-- **`Ξ(φ, w) = Γ_{exp(-gfld φ)}(j w)`.** -/
def Xi (b : ℕ) (p : (IntLab b L N → ℝ) × (FreeLinkT b L N → ℝ)) : Field (Torus L) (Lie N) :=
  Gm2 U (gfld b L N p.1, jfld b L N p.2)

/-- The linear map `(φ, w) ↦ (gfld φ, j w)`. -/
def gjC (b : ℕ) (L : ℕ+) (N : ℕ) :
    (IntLab b L N → ℝ) × (FreeLinkT b L N → ℝ) →L[ℝ] (Pt (Torus L) → Lie N) × Field (Torus L) (Lie N) :=
  (LinearMap.toContinuousLinearMap (gfld b L N)).prodMap (LinearMap.toContinuousLinearMap (jfld b L N))

theorem Xi_eq (b : ℕ) : Xi U b = Gm2 U ∘ gjC b L N := by
  funext p; rfl

theorem zero_mem_Bg_field : ∀ e : Link (Torus L), (0 : Field (Torus L) (Lie N)) e ∈ Bg N := fun _ => zero_mem_Bg

theorem Xi_zero (b : ℕ) : Xi U b 0 = 0 := by
  have h1 : gfld b L N 0 = 0 := map_zero _
  have h2 : jfld b L N 0 = 0 := map_zero _
  simp only [Xi, Prod.fst_zero, Prod.snd_zero, h1, h2, Gm2]
  exact Gm_zero U 0 zero_mem_Bg_field

theorem contDiffAt_Xi (b : ℕ) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Xi U b) 0 := by
  rw [Xi_eq]
  have hg : gjC b L N 0 = (0, 0) := map_zero _
  refine ContDiffAt.comp (0 : (IntLab b L N → ℝ) × (FreeLinkT b L N → ℝ)) ?_ (gjC b L N).contDiff.contDiffAt
  rw [hg]
  exact contDiffAt_Gm U 0 0 (garg_mem_of_Bg U zero_mem_Bg_field)

theorem fderiv_Xi (b : ℕ) (p : (IntLab b L N → ℝ) × (FreeLinkT b L N → ℝ)) :
    fderiv ℝ (Xi U b) 0 p = DL U 0 (gfld b L N p.1) + jfld b L N p.2 := by
  have hd : DifferentiableAt ℝ (Gm2 U) (gjC b L N 0) := by
    rw [show gjC b L N 0 = (0, 0) from map_zero _]
    exact (contDiffAt_Gm U 0 0 (garg_mem_of_Bg U zero_mem_Bg_field)).differentiableAt (by simp)
  rw [Xi_eq, fderiv_comp _ hd (gjC b L N).differentiableAt, (gjC b L N).fderiv,
    ContinuousLinearMap.comp_apply, show gjC b L N 0 = (0, 0) from map_zero _]
  show fderiv ℝ (Gm2 U) (0, 0) (gfld b L N p.1, jfld b L N p.2) = _
  rw [fderiv_Gm_zero U 0 zero_mem_Bg_field, DL_apply U 0 zero_mem_Bg_field]

theorem crdE_DL_gfld (a : IntLab b L N → ℝ) : crdE (DL U 0 (gfld b L N a)) = dMat b U 0 *ᵥ a := by
  have h := LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℝ (IntLab b L N)) fB
    ((DL U 0).toLinearMap ∘ₗ gfld b L N) a
  have e1 : ((Pi.basisFun ℝ (IntLab b L N)).repr a : IntLab b L N → ℝ) = a := by ext i; simp
  rw [toMatrix_DL U 0 zero_mem_Bg_field, e1] at h
  rw [h]
  funext i
  rw [fB_repr]
  rfl

theorem fderiv_Xi_injective (h : (L : ℕ) = b * Lc) (hU : ∀ e, inTreeT b e → U e = 1) :
    Function.Injective (fderiv ℝ (Xi U b) 0) := by
  rw [injective_iff_map_eq_zero]
  intro p hp'
  rw [fderiv_Xi] at hp'
  have hv : fromCols (dMat b U 0) (jMat b L N) *ᵥ Sum.elim p.1 p.2 = 0 := by
    rw [fromCols_mulVec_sumElim, ← crdE_DL_gfld U, ← crdE_jfld, ← map_add, hp', map_zero]
  obtain ⟨h1, h2⟩ := tree_inj (Lc := Lc) h U hU p.1 p.2 hv
  exact Prod.ext h1 h2

theorem finrank_eq (h : (L : ℕ) = b * Lc) (hU : ∀ e, inTreeT b e → U e = 1) :
    Module.finrank ℝ ((IntLab b L N → ℝ) × (FreeLinkT b L N → ℝ)) =
      Module.finrank ℝ (Field (Torus L) (Lie N)) := by
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    LinearEquiv.finrank_eq (crdE (L := L) (N := N)), Module.finrank_fintype_fun_eq_card,
    card_flab (Lc := Lc) h U hU]

/-- **The local inverse of `Ξ`**, smooth at `0`. -/
theorem exists_inv_Xi (h : (L : ℕ) = b * Lc) (hU : ∀ e, inTreeT b e → U e = 1) :
    ∃ Λ : Field (Torus L) (Lie N) → (IntLab b L N → ℝ) × (FreeLinkT b L N → ℝ),
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Λ 0 ∧ Λ 0 = 0 ∧ ∀ᶠ X in 𝓝 0, Xi U b (Λ X) = X := by
  set f' := ((fderiv ℝ (Xi U b) 0 : _ →ₗ[ℝ] _).linearEquivOfInjective
    (fderiv_Xi_injective U h hU) (finrank_eq U h hU)).toContinuousLinearEquiv
  have hf' : HasFDerivAt (Xi U b) (f' : _ →L[ℝ] Field (Torus L) (Lie N)) 0 := by
    have : (f' : _ →L[ℝ] Field (Torus L) (Lie N)) = fderiv ℝ (Xi U b) 0 :=
      ContinuousLinearMap.ext fun p => rfl
    rw [this]
    exact ((contDiffAt_Xi U b).differentiableAt (by simp)).hasFDerivAt
  have hc := contDiffAt_Xi U b
  have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hc.hasStrictFDerivAt' hf' hn
  refine ⟨hc.localInverse hf' hn, ?_, ?_, ?_⟩
  · have := hc.to_localInverse hf' hn
    rwa [Xi_zero] at this
  · have := hc.localInverse_apply_image hf' hn
    rwa [Xi_zero] at this
  · have := hs.eventually_right_inverse
    rw [Xi_zero] at this
    exact this

end YMFlow.M3.Proofs.VacuumGraphs
