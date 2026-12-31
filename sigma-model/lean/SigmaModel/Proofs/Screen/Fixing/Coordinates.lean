module

public import SigmaModel.Statements.Screen.Fixed
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-!
# Scalar tests in the active coordinates
Pullback and smooth pasting for the fibre supremum in `ScreenFixDual`, L5820–L5822.
-/

public section

open scoped ENat

local notation "smoothOrder" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace SigmaModel.ScreenFixing

open Bg FormCalc ContinuousAlternatingMap

noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}

private def scalarEquiv (ι : Type) [Fintype ι] (n : ℕ) :=
  constOfIsEmptyLIE ℝ (ι → Amb n) ℝ (Fin 0)

/-- Evaluate a degree-zero ambient form on its empty list of arguments. -/
def scalarFun (a : Smooth ℝ ι n 0) (u : ι → Amb n) : ℝ :=
  (scalarEquiv ι n).symm (a.toFun u)

/-- View a smooth scalar function as a degree-zero form. -/
def scalarForm (f : (ι → Amb n) → ℝ) (hf : ContDiff ℝ smoothOrder f) : Smooth ℝ ι n 0 where
  toFun u := scalarEquiv ι n (f u)
  smooth := (scalarEquiv ι n).toContinuousLinearEquiv.contDiff.comp hf

theorem scalarFun_smooth (a : Smooth ℝ ι n 0) : ContDiff ℝ smoothOrder (scalarFun a) :=
  (scalarEquiv ι n).symm.toContinuousLinearEquiv.contDiff.comp a.smooth

private theorem scalarEquiv_eval (b : (ι → Amb n) [⋀^Fin 0]→L[ℝ] ℝ)
    (v : Fin 0 → ι → Amb n) : (scalarEquiv ι n).symm b = b v := by
  rw [← (scalarEquiv ι n).apply_symm_apply b] at *
  simp [scalarEquiv]

theorem scalarFun_val (a : Smooth ℝ ι n 0) (q : Config ι n) (I : Idx ι n 0) :
    a.val q I = scalarFun a (ambient q) :=
  (scalarEquiv_eval _ _).symm

theorem scalarFun_ext (a : Smooth ℝ ι n 0) (w : ι → ℝ)
    (q : Config ι n) (D : Idx ι n 1) :
    a.ext w q D = w (D 0).1 * fderiv ℝ (scalarFun a) (ambient q) (frame q (D 0)) := by
  have hd : HasFDerivAt (scalarFun a)
      ((scalarEquiv ι n).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘SL
        fderiv ℝ a.toFun (ambient q)) (ambient q) :=
    ((scalarEquiv ι n).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp _
      ((a.smooth.differentiable (by simp) _).hasFDerivAt)
  rw [hd.fderiv]
  simp [Smooth.ext, ← scalarEquiv_eval]

theorem scalarForm_fun (f : (ι → Amb n) → ℝ) (hf : ContDiff ℝ smoothOrder f) :
    scalarFun (scalarForm f hf) = f := by
  funext u
  exact (scalarEquiv ι n).symm_apply_apply (f u)

/-- Ambient restriction to the active coordinates. -/
def restrictAmbient (s : κ → ι) : (ι → Amb n) →L[ℝ] (κ → Amb n) :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (s k)

omit [Fintype ι] [Fintype κ] in
theorem restrictAmbient_frame (s : κ → ι) (hs : Function.Injective s)
    (q : Config ι n) (k : κ) (j : Fin n) :
    restrictAmbient s (frame q (s k, j)) = frame (q ∘ s) (k, j) := by
  classical
  ext y
  simp only [restrictAmbient, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
    frame, ambFrame, ambient]
  by_cases hy : y = k
  · subst y
    simp
  · rw [Pi.single_eq_of_ne (fun h => hy (hs h)), Pi.single_eq_of_ne hy]

/-- Pull back a scalar test along restriction to the active spins. -/
def liftTest (s : κ → ι) (a : Smooth ℝ κ n 0) : Smooth ℝ ι n 0 :=
  scalarForm (scalarFun a ∘ restrictAmbient s)
    ((scalarFun_smooth a).comp (restrictAmbient s).contDiff)

theorem liftTest_val (s : κ → ι) (a : Smooth ℝ κ n 0) (q : Config ι n) (I : Idx ι n 0) :
    (liftTest s a).val q I = a.val (q ∘ s) default := by
  rw [scalarFun_val, scalarFun_val, liftTest, scalarForm_fun]
  rfl

theorem liftTest_ext (s : κ → ι) (hs : Function.Injective s) (a : Smooth ℝ κ n 0)
    (w : ι → ℝ) (q : Config ι n) (I : Idx κ n 1) :
    (liftTest s a).ext w q (fun j => (s (I j).1, (I j).2)) = a.ext (w ∘ s) (q ∘ s) I := by
  rw [scalarFun_ext, scalarFun_ext, liftTest, scalarForm_fun]
  have hd := ((scalarFun_smooth a).differentiable (by simp)
    (restrictAmbient s (ambient q))).hasFDerivAt
  rw [(hd.comp (ambient q) (restrictAmbient s).hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply, restrictAmbient_frame s hs]
  rfl

end

end SigmaModel.ScreenFixing
