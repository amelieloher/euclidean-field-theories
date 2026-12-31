module

public import SigmaModel.Statements.FormCalc.Score
public import SigmaModel.Proofs.Screen.SlowEnergy.LabelCutoff
import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphClosed

/-!
# Label multipliers for ScoreUpper (L5436–L5451)

Symmetric two-label averages and the associated real Hilbert space identities.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FormCalc.ScoreUpperAux

open ScreenEnergy

variable {ι : Type} [Fintype ι] {n p : ℕ} {ν : Measure (Config ι n)}

noncomputable def avg (f : ι → ℝ) (l : Fin 2 → ι) : ℝ :=
  (f (l 0) + f (l 1)) / 2

omit [Fintype ι] in
theorem avg_symm (f : ι → ℝ) (σ : Equiv.Perm (Fin 2)) (l : Fin 2 → ι) :
    avg f (l ∘ σ) = avg f l := by
  unfold avg
  congr 1
  simpa only [Fin.sum_univ_two, Function.comp_apply] using
    (Equiv.sum_comp σ (fun k => f (l k)))

noncomputable def cut (f : ι → ℝ) (V : FormSp ℝ ν 1) : FormSp ℝ ν 1 :=
  labelMul (fun l => f (l 0)) (cutoffOne_perm f) V

noncomputable def avgCut (f : ι → ℝ) (V : FormSp ℝ ν 2) : FormSp ℝ ν 2 :=
  labelMul (avg f) (avg_symm f) V

theorem inner_array (V W : FormSp ℝ ν p) :
    ⟪V, W⟫_ℝ = ∫ q, ∑ I : Idx ι n p, V.val q I * W.val q I ∂ν := by
  rw [Submodule.coe_inner, L2.inner_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

theorem inner_label {Φ : (Fin p → ι) → ℝ} {V W V' W' : FormSp ℝ ν p}
    (hV : IsLabelMul Φ V V') (hW : IsLabelMul Φ W W') :
    ⟪V', W⟫_ℝ = ⟪V, W'⟫_ℝ := by
  rw [inner_array, inner_array]
  apply integral_congr_ae
  filter_upwards [hV, hW] with q hq hq'
  apply Finset.sum_congr rfl
  intro I _
  rw [show V'.val q I = _ from hq I, show W'.val q I = _ from hq' I]
  ring

theorem cut_ae (f : ι → ℝ) (V : FormSp ℝ ν 1) :
    IsLabelMul (fun l => f (l 0)) V (cut f V) :=
  labelMul_ae _ _ _

theorem avgCut_ae (f : ι → ℝ) (V : FormSp ℝ ν 2) :
    IsLabelMul (avg f) V (avgCut f V) :=
  labelMul_ae _ _ _

end SigmaModel.FormCalc.ScoreUpperAux
