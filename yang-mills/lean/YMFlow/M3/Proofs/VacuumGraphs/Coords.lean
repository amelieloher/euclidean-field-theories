module

public import YMFlow.M3.Proofs.VacuumGraphs.KProj
public import YMFlow.Lib.SUChart.SUChart06
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import YMFlow.Lib.Haar.RZ1
public import YMFlow.Lib.Laplace.RY1

/-!
# Coordinates of fields and of gauge functions

`fB` is the basis `(e, α) ↦ (lieBasis α at e)` of the fields of the torus, with the coordinates
`⟨lieBasis α, X e⟩` (`fB_repr`). The internal gauge functions are `gfld a` (`a : IntLab → ℝ`), the free fields
`jfld w = j w` and the fields of `ker 𝔨` are `lfld w = Π_𝔨 j w` (`w : FreeLinkT → ℝ`). The matrices of linear maps
in these bases are those of the other helpers: `toMatrix_comp_gfld` (`dMat` for `𝒟`), `toMatrix_jfld` (`jMat`),
`toMatrix_lfld` (`lMat`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow.Lib.Haar (jMat crdE jfld)
open YMFlow.Lib.Laplace (IntLab gfld lMat lfld)

open YMFlow Matrix
open scoped Classical

variable {N : ℕ} {L : ℕ+} {b : ℕ} {TT : Type}

/-- The basis of the fields. -/
def fB : Module.Basis (FLabT L N) ℝ (Field (Torus L) (Lie N)) := Module.Basis.ofEquivFun crdE

theorem fB_repr (X : Field (Torus L) (Lie N)) (i : FLabT L N) :
    fB.repr X i = inner ℝ (lieBasis N i.2) (X i.1) := by
  simp [fB, crdE]

theorem fB_apply (i : FLabT L N) : (fB i : Field (Torus L) (Lie N)) = Pi.single i.1 (lieBasis N i.2) := by
  obtain ⟨e₀, α₀⟩ := i
  rw [fB, Module.Basis.coe_ofEquivFun]
  funext e
  simp only [crdE, LinearEquiv.coe_symm_mk]
  by_cases he : e = e₀
  · subst he
    simp [Pi.single_apply]
  · rw [Pi.single_eq_of_ne he]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [Pi.single_eq_of_ne (fun h => he (congrArg Prod.fst h)), zero_smul]

theorem gfld_single (φ : IntLab b L N) :
    gfld b L N (Pi.single φ 1) = Pi.single φ.1.1 (lieBasis N φ.1.2) := by
  funext x
  simp only [gfld, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hx : x = φ.1.1
  · subst hx
    rw [dif_pos φ.2, Pi.single_eq_same]
    rw [Finset.sum_eq_single φ.1.2 (fun α _ hα => by
      rw [Pi.single_eq_of_ne (fun h => hα (by rw [← h])), zero_smul]) (by simp)]
    rw [show (⟨(φ.1.1, φ.1.2), φ.2⟩ : IntLab b L N) = φ from rfl, Pi.single_eq_same, one_smul]
  · rw [Pi.single_eq_of_ne hx]
    by_cases h : InCoarseT b x
    · simp [h]
    · rw [dif_pos h]
      refine Finset.sum_eq_zero fun α _ => ?_
      rw [Pi.single_eq_of_ne (fun e => hx (congrArg (fun p : IntLab b L N => p.1.1) e)), zero_smul]

theorem gfld_coarse (a : IntLab b L N → ℝ) {x : Pt (Torus L)} (hx : InCoarseT b x) : gfld b L N a x = 0 := by
  simp [gfld, hx]

theorem toMatrix_fB_symm {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix (FLabT L N) ι ℝ) :
    LinearMap.toMatrix (Pi.basisFun ℝ ι) fB (crdE.symm.toLinearMap ∘ₗ Matrix.toLin' M) = M := by
  ext i j
  rw [LinearMap.toMatrix_apply, fB, Module.Basis.ofEquivFun_repr_apply]
  simp [Matrix.toLin'_apply]

theorem toMatrix_jfld : LinearMap.toMatrix (Pi.basisFun ℝ _) fB (jfld b L N) = jMat b L N :=
  toMatrix_fB_symm _

theorem toMatrix_lfld (tg : GaugeTarget (Torus L) N TT) (G : GaugeKernels (Torus L) N TT)
    (U : Field (Torus L) (SU N)) : LinearMap.toMatrix (Pi.basisFun ℝ _) fB (lfld b tg G U) = lMat b tg G U :=
  toMatrix_fB_symm _

/-- The matrix of `T ∘ gfld` for a linear map `T` of gauge functions. -/
theorem toMatrix_comp_gfld (T : (Pt (Torus L) → Lie N) →ₗ[ℝ] Field (Torus L) (Lie N)) (i : FLabT L N)
    (φ : IntLab b L N) :
    LinearMap.toMatrix (Pi.basisFun ℝ _) fB (T ∘ₗ gfld b L N) i φ =
      inner ℝ (lieBasis N i.2) (T (Pi.single φ.1.1 (lieBasis N φ.1.2)) i.1) := by
  rw [LinearMap.toMatrix_apply, fB_repr, Pi.basisFun_apply, LinearMap.comp_apply, gfld_single]

end YMFlow.M3.Proofs.VacuumGraphs
