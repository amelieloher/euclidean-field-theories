module

public import YMFlow.M3.Proofs.VacuumGraphs.Xi
public import YMFlow.M3.Proofs.VacuumGraphs.DetAlg
public import YMFlow.Lib.Ward.Ward06
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import YMFlow.Lib.Haar.RZ1

/-!
# The algebra of the Jacobian of the tree gauge fixing (B:21-27)

If `Q` maps `𝒟_U(X₀)a` to `𝒟_U(X₁)(Ad_g a)` and `j ∘ Dw = 𝒟_U(X₁) Ad_g Ψ + Q ∘ L` (the chain rule of
`j w(t) = Γ_{g(t)}(L t)`), and `X₁` vanishes on the tree, then
`|det Q| |dt[𝒟_U(X₀) | L]| = |dt[𝒟_U(0) | j]| |det Dw|` (`jac_alg`): `Ad_g` on the internal gauge functions
(`Rlin`) has `|det| = 1` (an isometry at every point), and the tree rows of `𝒟_U(X)` do not depend on `X`
off the tree (`dt_tree`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow.Lib.Haar (Bg jMat jfld cE)
open YMFlow.Lib.Laplace (IntLab dMat dt gfld lMat lfld)

open YMFlow Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} {TT : Type}

/-- The internal points. -/
abbrev IntPt (b : ℕ) (L : ℕ+) : Type := {x : Pt (Torus L) // ¬ InCoarseT b x}

/-- The internal labels as pairs. -/
def iE (b : ℕ) (L : ℕ+) (N : ℕ) : IntLab b L N ≃ IntPt b L × LieIdx N where
  toFun φ := (⟨φ.1.1, φ.2⟩, φ.1.2)
  invFun q := ⟨(q.1.1, q.2), q.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The internal gauge coordinates as functions of the internal points. -/
def ptE (b : ℕ) (L : ℕ+) (N : ℕ) : (IntLab b L N → ℝ) ≃ₗ[ℝ] (IntPt b L → Lie N) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (iE b L N).symm).trans (cE (IntPt b L) N).symm

theorem gfld_eq_ptE (a : IntLab b L N → ℝ) (x : IntPt b L) : gfld b L N a x.1 = ptE b L N a x := by
  simp only [gfld, LinearMap.coe_mk, AddHom.coe_mk, dif_pos x.2, ptE, LinearEquiv.trans_apply]
  rfl

/-- The coordinates of an internal gauge function. -/
def crdI (b : ℕ) (L : ℕ+) (N : ℕ) : (Pt (Torus L) → Lie N) →ₗ[ℝ] (IntLab b L N → ℝ) :=
  (ptE b L N).symm.toLinearMap ∘ₗ LinearMap.pi fun x : IntPt b L => LinearMap.proj x.1

theorem gfld_crdI (ψ : Pt (Torus L) → Lie N) (hψ : ∀ x, InCoarseT b x → ψ x = 0) :
    gfld b L N (crdI b L N ψ) = ψ := by
  funext x
  by_cases hx : InCoarseT b x
  · rw [gfld_coarse _ hx, hψ x hx]
  · rw [gfld_eq_ptE _ ⟨x, hx⟩, crdI]
    simp

/-- `Ad(V)` as a linear map. -/
def adL (V : SU N) : Lie N →ₗ[ℝ] Lie N := (YMFlow.Lib.Ward.adIso V).toLinearIsometry.toLinearMap

theorem abs_det_adL (V : SU N) : |LinearMap.det (adL V)| = 1 := by
  rw [← LinearMap.normDet_eq_abs_det]
  exact LinearIsometry.normDet_eq_one _

/-- `Ad_g` on the internal gauge coordinates. -/
def Rlin (g : Gauge (Torus L) N) : (IntLab b L N → ℝ) →ₗ[ℝ] (IntLab b L N → ℝ) :=
  (ptE b L N).symm.toLinearMap ∘ₗ
    (LinearMap.pi fun x : IntPt b L => (adL (g x.1)).comp (LinearMap.proj x)) ∘ₗ (ptE b L N).toLinearMap

theorem gfld_Rlin (g : Gauge (Torus L) N) (a : IntLab b L N → ℝ) :
    gfld b L N (Rlin g a) = adG g (gfld b L N a) := by
  funext x
  by_cases hx : InCoarseT b x
  · rw [gfld_coarse _ hx, adG, gfld_coarse _ hx, YMFlow.Lib.SUChart.adSU_zero]
  · rw [gfld_eq_ptE _ ⟨x, hx⟩, adG, gfld_eq_ptE _ ⟨x, hx⟩, Rlin]
    simp [adL, YMFlow.Lib.Ward.adIso_apply]

theorem abs_det_Rlin (g : Gauge (Torus L) N) : |LinearMap.det (Rlin (b := b) g)| = 1 := by
  have e : Rlin (b := b) g = (ptE b L N).symm.toLinearMap ∘ₗ
      (LinearMap.pi fun x : IntPt b L => (adL (g x.1)).comp (LinearMap.proj x)) ∘ₗ
        (ptE b L N).symm.symm.toLinearMap := rfl
  rw [e, LinearMap.det_conj, LinearMap.det_pi, Finset.abs_prod]
  exact Finset.prod_eq_one fun x _ => abs_det_adL _

/-- `𝒟_U(X)φ` on the link `e` depends on `X` only through `X_e`. -/
theorem gaugeDerivD_congr (U : Field (Torus L) (SU N)) {X X' : Field (Torus L) (Lie N)} {e : Link (Torus L)}
    (h : X e = X' e) (φ : Pt (Torus L) → Lie N) : gaugeDerivD U X φ e = gaugeDerivD U X' φ e := by
  unfold gaugeDerivD gaugeAct expMul
  rw [h]

/-- **The tree rows of `𝒟_U(X)` do not depend on `X` off the tree.** -/
theorem dt_tree (U : Field (Torus L) (SU N)) {X : Field (Torus L) (Lie N)} (hX : ∀ e, inTreeT b e → X e = 0)
    (e : FLabT L N ≃ IntLab b L N ⊕ FreeLinkT b L N) :
    dt e (fromCols (dMat b U X) (jMat b L N)) = dt e (fromCols (dMat b U 0) (jMat b L N)) := by
  set Z : Matrix (FreeLinkT b L N) (IntLab b L N) ℝ := fun f φ => dMat b U X f.1 φ - dMat b U 0 f.1 φ
  have hD : dMat b U X = dMat b U 0 + jMat b L N * Z := by
    refine Matrix.ext fun i φ => ?_
    rw [Matrix.add_apply, Matrix.mul_apply]
    by_cases hi : inTreeT b i.1
    · have h0 : ∑ f : FreeLinkT b L N, jMat b L N i f * Z f φ = 0 :=
        Finset.sum_eq_zero fun f _ => by
          have : i ≠ f.1 := fun h => f.2 (h ▸ hi)
          simp [jMat, this]
      rw [h0, add_zero]
      unfold dMat gaugeDKer
      rw [gaugeDerivD_congr U (X' := (0 : Field (Torus L) (Lie N))) (hX i.1 hi)]
    · rw [Finset.sum_eq_single ⟨i, hi⟩ (fun f _ hf => by
          have : i ≠ f.1 := fun h => hf (Subtype.ext h.symm)
          simp [jMat, this]) (by simp)]
      simp [jMat, Z]
  have hM : fromCols (dMat b U X) (jMat b L N) =
      fromCols (dMat b U 0) (jMat b L N) * fromBlocks 1 0 Z 1 := by
    rw [fromCols_mul_fromBlocks, hD]
    simp
  rw [hM, dt_mul_right, det_fromBlocks_zero₁₂]
  simp

variable (U : Field (Torus L) (SU N)) (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT)

/-- **The Jacobian identity, algebraic part.** -/
theorem jac_alg (Q : Field (Torus L) (Lie N) →ₗ[ℝ] Field (Torus L) (Lie N))
    (Dw : (FreeLinkT b L N → ℝ) →ₗ[ℝ] (FreeLinkT b L N → ℝ))
    (Ψ : (FreeLinkT b L N → ℝ) →ₗ[ℝ] (Pt (Torus L) → Lie N)) (g : Gauge (Torus L) N)
    {X₀ X₁ : Field (Torus L) (Lie N)} (hX₀ : ∀ e, X₀ e ∈ Bg N) (hX₁ : ∀ e, X₁ e ∈ Bg N)
    (hX₁t : ∀ e, inTreeT b e → X₁ e = 0) (hΨ : ∀ v x, InCoarseT b x → Ψ v x = 0)
    (hA : ∀ a, Q (DL U X₀ (gfld b L N a)) = DL U X₁ (adG g (gfld b L N a)))
    (hB : ∀ v, jfld b L N (Dw v) = DL U X₁ (adG g (Ψ v)) + Q (lfld b tg G U v))
    (e : FLabT L N ≃ IntLab b L N ⊕ FreeLinkT b L N) :
    |LinearMap.det Q| * |dt e (fromCols (dMat b U X₀) (lMat b tg G U))| =
      |dt e (fromCols (dMat b U 0) (jMat b L N))| * |LinearMap.det Dw| := by
  set P := Pi.basisFun ℝ (IntLab b L N)
  set F := Pi.basisFun ℝ (FreeLinkT b L N)
  set Rm := LinearMap.toMatrix P P (Rlin (b := b) g)
  set Ψm := LinearMap.toMatrix F P (crdI b L N ∘ₗ Ψ)
  have h1 : LinearMap.toMatrix fB fB Q * dMat b U X₀ = dMat b U X₁ * Rm := by
    rw [← toMatrix_DL U X₀ hX₀, ← toMatrix_DL U X₁ hX₁, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    congr 1
    refine LinearMap.ext fun a => ?_
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, gfld_Rlin]
    exact hA a
  have h2 : LinearMap.toMatrix fB fB Q * lMat b tg G U =
      dMat b U X₁ * (-(Rm * Ψm)) + jMat b L N * LinearMap.toMatrix F F Dw := by
    have hlin : Q ∘ₗ lfld b tg G U = ((DL U X₁).toLinearMap ∘ₗ gfld b L N) ∘ₗ
        (-(Rlin (b := b) g ∘ₗ (crdI b L N ∘ₗ Ψ))) + jfld b L N ∘ₗ Dw := by
      refine LinearMap.ext fun v => ?_
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.add_apply, LinearMap.neg_apply,
        gfld_Rlin, gfld_crdI _ (hΨ v), map_neg, hB v]
      abel
    have := congrArg (LinearMap.toMatrix F fB) hlin
    rw [LinearMap.toMatrix_comp F fB fB, map_add, LinearMap.toMatrix_comp F P fB, map_neg,
      LinearMap.toMatrix_comp F P P, LinearMap.toMatrix_comp F F fB, toMatrix_DL U X₁ hX₁,
      toMatrix_lfld, toMatrix_jfld] at this
    exact this
  have key := det_slice e h1 h2
  rw [LinearMap.det_toMatrix, LinearMap.det_toMatrix, LinearMap.det_toMatrix, dt_tree U hX₁t] at key
  have := congrArg abs key
  rw [abs_mul, abs_mul, abs_mul, abs_det_Rlin, mul_one] at this
  exact this

end YMFlow.M3.Proofs.VacuumGraphs
