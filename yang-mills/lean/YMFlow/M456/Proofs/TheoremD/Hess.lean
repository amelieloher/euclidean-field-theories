module

public import YMFlow.M1.Statements.Energy
public import YMFlow.Paper.Defs.HS
public import YMFlow.Lib.Haar.PK1
public import YMFlow.Lib.Haar.Haar05
public import YMFlow.Lib.Taylor.Taylor26
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Theorem D: the matrices of the Hessians (13:70, 13:72)

The matrix of the Hessian of a function is its symmetric second derivative in the basis vectors at links;
`Hess H_m = Hess S_m + Hess (H_m - S_m)`; the entries are continuous in the field for a smooth function.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.TheoremD

open YMFlow

variable {N : ℕ} {L : ℕ+}

/-- The second derivative at `0` of `A ↦ G(e^A U)` in the basis vectors `a`, `b` at links. -/
def secondD (G : Field (Torus L) (SU N) → ℝ) (U : Field (Torus L) (SU N)) (a b : LinkIdx L N) : ℝ :=
  iteratedFDeriv ℝ 2 (fun A : Field (Torus L) (Lie N) => G (expMul A U)) 0 ![basisAt a, basisAt b]

/-- The coordinate derivative of SmoothEnergy is `secondD`. -/
theorem secondD_eq_coord (G : Field (Torus L) (SU N) → ℝ) (U : Field (Torus L) (SU N))
    (a b : LinkIdx L N) :
    secondD G U a b = iteratedFDeriv ℝ 2 (fun A : Field (Torus L) (Lie N) => G (expMul A U)) 0
      (fun i => atLink (![a.1, b.1] i) (lieBasis N (![a.2, b.2] i))) := by
  unfold secondD
  congr 1
  funext i
  fin_cases i <;> rfl

theorem contDiffAt_of_isCk_univ {k : WithTop ℕ∞} {G : Field (Torus L) (SU N) → ℝ}
    (hG : IsCk k G Finset.univ) (U : Field (Torus L) (SU N)) :
    ContDiffAt ℝ k (fun A : Field (Torus L) (Lie N) => G (expMul A U)) 0 := by
  let R : Field (Torus L) (Lie N) →L[ℝ] (↥(Finset.univ : Finset (Link (Torus L))) → Lie N) :=
    ContinuousLinearMap.pi fun e => ContinuousLinearMap.proj e.1
  have h := hG U
  rw [show (0 : ↥(Finset.univ : Finset (Link (Torus L))) → Lie N) = R 0 from (map_zero R).symm] at h
  have h2 := h.comp (0 : Field (Torus L) (Lie N)) R.contDiff.contDiffAt
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun A => ?_)
  show G (expMul A U) = G (expMul (extendZero Finset.univ (R A)) U)
  congr 2
  funext e
  simp [extendZero, R]

/-- The matrix of the Hessian is the second derivative. -/
theorem formMat_vHess {G : Field (Torus L) (SU N) → ℝ} {U : Field (Torus L) (SU N)}
    (hG : ContDiffAt ℝ 2 (fun A : Field (Torus L) (Lie N) => G (expMul A U)) 0) (a b : LinkIdx L N) :
    formMat (vHess G U) a b = secondD G U a b := by
  have h1 : ∀ B : Field (Torus L) (Lie N), vHess G U B =
      iteratedFDeriv ℝ 2 (fun A : Field (Torus L) (Lie N) => G (expMul A U)) 0 ![B, B] := fun B =>
    YMFlow.Lib.Taylor.iteratedDeriv_line_TorusMoment hG B
  have hs := hG.isSymmSndFDerivAt (by simp)
  have h2 := hs.eq (basisAt a) (basisAt b)
  unfold secondD formMat bilinOf
  rw [h1, h1, h1]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_add,
    add_apply]
  rw [h2]
  ring

theorem secondD_symm {G : Field (Torus L) (SU N) → ℝ} {U : Field (Torus L) (SU N)}
    (hG : ContDiffAt ℝ 2 (fun A : Field (Torus L) (Lie N) => G (expMul A U)) 0) (a b : LinkIdx L N) :
    secondD G U a b = secondD G U b a := by
  unfold secondD
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (hG.isSymmSndFDerivAt (by simp)).eq _ _

variable {ε : ℝ} {K : Construction N ε}

theorem contDiffAt_energy (F : Flow K) (m : ℕ) (hm : F.Def m) (U : Field (Torus (F.side m)) (SU N)) :
    ContDiffAt ℝ 2 (fun A : Field (Torus (F.side m)) (Lie N) => F.energyAt m hm (expMul A U)) 0 :=
  (YMFlow.Lib.Haar.isSmooth_energyAt F m hm U).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))

/-- `Hess H_m = Hess S_m + Hess (H_m - S_m)` (13:72), entry by entry. -/
theorem formMat_energy (F : Flow K) (m : ℕ) (hm : F.Def m)
    (hg : IsCk 6 (SmoothEnergy.gap F m hm) Finset.univ) (U : Field (Torus (F.side m)) (SU N))
    (a b : LinkIdx (F.side m) N) :
    formMat (vHess (F.energyAt m hm) U) a b =
      formMat (vHess (F.S m hm) U) a b + secondD (SmoothEnergy.gap F m hm) U a b := by
  have hH := contDiffAt_energy F m hm U
  have hG : ContDiffAt ℝ 2
      (fun A : Field (Torus (F.side m)) (Lie N) => SmoothEnergy.gap F m hm (expMul A U)) 0 :=
    (contDiffAt_of_isCk_univ hg U).of_le (by norm_num)
  have e : (fun A : Field (Torus (F.side m)) (Lie N) => F.S m hm (expMul A U)) =
      (fun A => F.energyAt m hm (expMul A U)) - fun A => SmoothEnergy.gap F m hm (expMul A U) := by
    funext A
    simp [SmoothEnergy.gap]
  have hS : ContDiffAt ℝ 2
      (fun A : Field (Torus (F.side m)) (Lie N) => F.S m hm (expMul A U)) 0 := by
    rw [e]; exact hH.sub hG
  rw [formMat_vHess hH, formMat_vHess hS]
  unfold secondD
  rw [e, iteratedFDeriv_sub_apply hH hG]
  simp

theorem formMat_energy_symm (F : Flow K) (m : ℕ) (hm : F.Def m) (U : Field (Torus (F.side m)) (SU N))
    (a b : LinkIdx (F.side m) N) :
    formMat (vHess (F.energyAt m hm) U) a b = formMat (vHess (F.energyAt m hm) U) b a := by
  rw [formMat_vHess (contDiffAt_energy F m hm U), formMat_vHess (contDiffAt_energy F m hm U)]
  exact secondD_symm (contDiffAt_energy F m hm U) a b

theorem continuous_formMat_energy (F : Flow K) (m : ℕ) (hm : F.Def m) (a b : LinkIdx (F.side m) N) :
    Continuous fun U => formMat (vHess (F.energyAt m hm) U) a b := by
  have hH := YMFlow.Lib.Haar.isSmooth_energyAt F m hm
  have h1 : ∀ B : Field (Torus (F.side m)) (Lie N), Continuous fun U => vHess (F.energyAt m hm) U B := by
    intro B
    have e : (fun U => vHess (F.energyAt m hm) U B) =
        fun U => HS.vDeriv (fun V => HS.vDeriv (F.energyAt m hm) V B) U B :=
      funext fun U => YMFlow.Lib.Haar.vHess_eq hH U B
    rw [e]
    exact YMFlow.Lib.Haar.IsSmooth.continuous_vDeriv (YMFlow.Lib.Haar.IsSmooth.vDeriv hH B) B
  unfold formMat bilinOf
  exact (((h1 _).sub (h1 _)).sub (h1 _)).div_const _

end YMFlow.M456.Proofs.TheoremD
