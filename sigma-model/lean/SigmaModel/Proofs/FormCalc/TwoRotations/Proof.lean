module

public import SigmaModel.Statements.FormCalc.TwoLabels
import SigmaModel.Proofs.FormCalc.TwoRotations.ScaleBounds
import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation
import SigmaModel.Proofs.FormCalc.TwoRotations.ScoreClass

/-!
# TwoRotations and RotationScore
Proof of the separated-label estimates in L4836–L4865 and L5924–L5968,
using the finite scale telescoping of the two graph residuals.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FormCalc

open TwoRotations

variable {𝕜 ι κ κ' : Type} [RCLike 𝕜] [Fintype ι] [Fintype κ] [Fintype κ'] {n p : ℕ}

theorem TwoRotations.proof : TwoRotations.Stmt := by
  intro 𝕜 _ ι κ₁ κ₂ _ _ _ n s₁ s₂ hs₁ hs₂ hc U₁ U₂ hU₁ hU₂ ν
    φ₁ φ₂ W₁ W₂ hφ₁ hφ₂ v hv V hV hsupp F L N hL
  let D : SeparateSystem (ι := ι) (κ := κ₁) (κ' := κ₂) (n := n) :=
    ⟨s₁, s₂, hs₁, hs₂, hc, U₁, U₂, hU₁, hU₂, _, rfl⟩
  let _ : IsFiniteMeasure (expLaw D.U) := Bg.Codifferential.finite_expLaw D.smooth.continuous
  let _ : IsFiniteMeasure (expLaw D.U') := Bg.Codifferential.finite_expLaw D.smooth'.continuous
  let _ : IsFiniteMeasure (expLaw D.potential) :=
    Bg.Codifferential.finite_expLaw D.potential_smooth.continuous
  have hw := class_neg (wedgeForm_class D.data φ₁ φ₂ W₁ W₂ hφ₁ hφ₂)
  have hw' : IsClass (-wedgeForm D.data φ₁ φ₂)
      (fun q => wedgeArr (extendOne s₁ (W₁ (q ∘ s₁)))
        (extendOne s₂ (W₂ (q ∘ s₂)))) := by
    have he : (fun q I => wedgeArr (extendOne s₁ (W₁ (q ∘ s₁)))
        (extendOne s₂ (W₂ (q ∘ s₂))) I) =
        fun q I => -insertOne D.s D.t (W₁ (q ∘ D.s)) (W₂ (q ∘ D.t)) I := by
      funext q I
      exact insertOne_wedgeArr s₁ s₂ hs₁ hs₂ _ _ I
    rw [he]
    exact hw
  have hF : F = -wedgeForm D.data φ₁ φ₂ := cls_of_class hw'
  refine ⟨hF.symm ▸ hw', ?_⟩
  rw [hF, inner_neg_left, norm_neg]
  exact wedge_scale_bound D φ₁ φ₂ v hv V hV hsupp L N hL

theorem RotationScore.proof : RotationScore.Stmt := by
  intro 𝕜 _ ι κ₁ κ₂ _ _ _ n s₁ s₂ hs₁ hs₂ hc U₁ U₂ hU₁ hU₂ ν
    φ W G hφ hG v hv V hV hsupp F L N hL
  let D : SeparateSystem (ι := ι) (κ := κ₁) (κ' := κ₂) (n := n) :=
    ⟨s₁, s₂, hs₁, hs₂, hc, U₁, U₂, hU₁, hU₂, _, rfl⟩
  let _ : IsFiniteMeasure (expLaw D.U) := Bg.Codifferential.finite_expLaw D.smooth.continuous
  let _ : IsFiniteMeasure (expLaw D.U') := Bg.Codifferential.finite_expLaw D.smooth'.continuous
  let _ : IsFiniteMeasure (expLaw D.potential) :=
    Bg.Codifferential.finite_expLaw D.potential_smooth.continuous
  have hg : IsClass (funCls (expLaw U₂) G) (fun q => funArr (G q)) := funCls_class G hG
  have hw := scalarForm_class D.data φ (funCls (expLaw U₂) G) W _ hφ hg
  have hw' : IsClass (scalarForm D.data φ (funCls (expLaw U₂) G))
      (fun q I => G (q ∘ s₂) * extendOne s₁ (W (q ∘ s₁)) (I 0)) := by
    have he : (fun q I => G (q ∘ s₂) * extendOne s₁ (W (q ∘ s₁)) (I 0)) =
        fun q I => G (q ∘ s₂) * extendSlots s₁ (W (q ∘ s₁)) I := by
      funext q I
      rw [extendOne_eq_slots hs₁ (W (q ∘ s₁)) I]
    rw [he]
    exact hw
  have hF : F = scalarForm D.data φ (funCls (expLaw U₂) G) := cls_of_class hw'
  refine ⟨hF.symm ▸ hw', ?_⟩
  rw [hF]
  exact score_scale_bound D φ (funCls (expLaw U₂) G) v hv V hV hsupp L N hL

end SigmaModel.FormCalc

