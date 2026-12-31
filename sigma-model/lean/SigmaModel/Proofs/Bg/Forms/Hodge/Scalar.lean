module

public import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass
public import SigmaModel.Proofs.Bg.Forms.Smoothing.Measure

/-! Scalar tests and constants for `FiniteGap` (paper L213–L226). -/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg.FiniteGap

open FormCalc

noncomputable section

variable {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {n : ℕ}

abbrev Ambient (ι : Type) (n : ℕ) := ι → Amb n

abbrev SmoothOrder : WithTop ℕ∞ := ↑(⊤ : ℕ∞)

/-- The degree-zero alternating map evaluates to its scalar. -/
def scalarEquiv :
    𝕜 ≃L[ℝ] (Ambient ι n [⋀^Fin 0]→L[ℝ] 𝕜) :=
  (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (Ambient ι n) 𝕜 (Fin 0)).toContinuousLinearEquiv

/-- A smooth ambient scalar function as a degree-zero form. -/
def scalarTest (F : Ambient ι n → 𝕜) (hF : ContDiff ℝ SmoothOrder F) : Smooth 𝕜 ι n 0 :=
  let e := scalarEquiv (𝕜 := 𝕜) (ι := ι) (n := n)
  ⟨e ∘ F, (e.contDiff.comp hF : ContDiff ℝ SmoothOrder (e ∘ F))⟩

theorem scalarTest_val (F : Ambient ι n → 𝕜) (hF : ContDiff ℝ SmoothOrder F) :
    (scalarTest F hF).val = fun q => funArr (F (ambient q)) := by
  funext q I
  change scalarEquiv (ι := ι) (n := n) (F (ambient q)) (fun k => frame q (I k)) = _
  simp [scalarEquiv, funArr]

theorem scalarTest_ext (F : Ambient ι n → 𝕜) (hF : ContDiff ℝ SmoothOrder F)
    (q : Config ι n) (J : Idx ι n 1) :
    (scalarTest F hF).ext (fun _ => 1) q J = fderiv ℝ F (ambient q) (frame q (J 0)) := by
  rw [Smooth.ext, Fin.sum_univ_one]
  let e := scalarEquiv (𝕜 := 𝕜) (ι := ι) (n := n)
  have hd := e.toContinuousLinearMap.hasFDerivAt.comp (ambient q)
    (hF.differentiable (by simp) _).hasFDerivAt
  rw [show fderiv ℝ (scalarTest F hF).toFun (ambient q) = _ from hd.fderiv]
  simp only [Fin.val_zero, pow_zero, RCLike.ofReal_one, mul_one, one_mul,
    ContinuousLinearMap.comp_apply]
  simp [e, scalarEquiv]

variable {μ : Measure (Config ι n)} [IsFiniteMeasure μ]

theorem funCls_isClass {F : Ambient ι n → 𝕜} (hF : ContDiff ℝ SmoothOrder F) :
    IsClass (funCls μ (F ∘ ambient)) (fun q => funArr (F (ambient q))) := by
  simpa only [scalarTest_val, funCls, Function.comp_apply] using
    ((SmoothFormClass.proof 𝕜 ι n 0 (scalarTest F hF) (fun _ => 1)).2.2 μ).1

theorem const_graph (a : 𝕜) :
    WithLp.toLp 2 (funCls μ (fun _ => a), 0) ∈ extGraph 𝕜 μ (fun _ => 1) 0 := by
  let F : Ambient ι n → 𝕜 := fun _ => a
  let A := scalarTest F contDiff_const
  have hv : A.val = fun _ => funArr a := scalarTest_val F contDiff_const
  have hd : A.ext (fun _ => 1) = 0 := by
    funext q J
    rw [scalarTest_ext]
    simp [F]
  obtain ⟨_, ht, hG⟩ := (SmoothFormClass.proof 𝕜 ι n 0 A (fun _ => 1)).2.2 μ
  have hz : cls μ (A.ext (fun _ => 1)) = 0 := by
    apply FormSmoothing.eq_of_isClass ht
    change (0 : Lp (Arr 𝕜 ι n 1) 2 μ) =ᵐ[μ] fun q => arr (A.ext (fun _ => 1) q)
    rw [hd]
    have hzero : arr (0 : Idx ι n 1 → 𝕜) = (0 : Arr 𝕜 ι n 1) := by
      apply PiLp.ext
      intro I
      simp [arr]
    filter_upwards [Lp.coeFn_zero (Arr 𝕜 ι n 1) 2 μ] with q hq
    exact hq.trans hzero.symm
  rw [hv, hz] at hG
  exact hG

theorem const_smul_cls (a : 𝕜) :
    a • funCls μ (fun _ => 1) = funCls μ (fun _ => a) := by
  apply FormSmoothing.eq_of_isClass (W := fun _ => funArr a) _ (funCls_isClass contDiff_const)
  let c : FormSp 𝕜 μ 0 := funCls μ (fun _ => 1)
  have h : IsClass c (fun _ => funArr 1) :=
    funCls_isClass (μ := μ) (F := fun _ => (1 : 𝕜)) contDiff_const
  filter_upwards [Lp.coeFn_smul a c.val, h] with q h₁ h₂
  change (a • c.val) q = _
  refine h₁.trans ?_
  change a • c.val q = _
  change c.val q = _ at h₂
  rw [h₂]
  apply PiLp.ext
  intro I
  simp [arr, funArr]

end

end SigmaModel.Bg.FiniteGap


