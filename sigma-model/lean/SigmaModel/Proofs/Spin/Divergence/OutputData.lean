module

public import SigmaModel.Proofs.Spin.Divergence.AuxiliaryIdentity
public import SigmaModel.Proofs.Spin.Divergence.ObservationScore
public import SigmaModel.Proofs.Spin.Output.Lifted
public import SigmaModel.Proofs.Spin.Output.OutputScales

/-!
# Good-output chart coordinates

L3293–L3302 and L3360. The good output is within the positive-hemisphere
chart and satisfies the scale required by the potential estimate.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinDivergence

open Bg SpinOutput

noncomputable section

theorem output_data_of_chord {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (V : Config ((spinAux L r).Grp 1) n) (K : ℝ) (hK : 0 ≤ K)
    (hg : 0 < spinNoise D.b) (hσ : 0 < D.σ)
    (hsize : K*D.σ^12 ≤ D.σ^20) (hsmall : spinNoise D.b*(2*D.σ^20) < 1)
    (h : ∀ y, ‖(V y : Amb n) - SpinAuxiliary.pole V‖ ≤ spinNoise D.b*K*D.σ^12) :
    (∀ y, 0 < inner ℝ (SpinAuxiliary.pole V : Amb n) (V y : Amb n)) ∧
    (∀ y, (spinNoise D.b)⁻¹ * ‖project (SpinAuxiliary.pole V) (V y)‖ ≤ D.σ^20) ∧
      ‖(fun i : (spinAux L r).Grp 1 × Fin n => D.coords V i.1 i.2)‖ ≤ K*D.σ^12 := by
  have hchord (y : (spinAux L r).Grp 1) : ‖(V y : Amb n) - SpinAuxiliary.pole V‖ < 1 := by
    refine (h y).trans_lt ?_
    calc
      _ = spinNoise D.b*(K*D.σ^12) := by ring
      _ ≤ spinNoise D.b*D.σ^20 := mul_le_mul_of_nonneg_left hsize hg.le
      _ < _ := by nlinarith [mul_nonneg hg.le (pow_nonneg hσ.le 20)]
  have hcoord (y : (spinAux L r).Grp 1) :
      (spinNoise D.b)⁻¹ * ‖project (SpinAuxiliary.pole V) (V y)‖ ≤ K*D.σ^12 := by
    have hh := (project_le_chord (SpinAuxiliary.pole V) (V y)).trans (h y)
    calc
      _ ≤ (spinNoise D.b)⁻¹*(spinNoise D.b*K*D.σ^12) :=
        mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hg.le)
      _ = _ := by field_simp
  refine ⟨fun y => inner_of_short_chord _ _ (hchord y), fun y => (hcoord y).trans hsize, ?_⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro ⟨y,j⟩
  refine (PiLp.norm_apply_le (D.coords V y) j).trans ?_
  rw [SpinAuxiliary.coords,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hg.le),
    ← project_coe]
  exact hcoord y

theorem AuxiliaryTransfer.action_smooth {L r n : ℕ} [NeZero L] {G : Type}
    {D : SpinAuxiliary L r n} {g : StepGrid} {V : Config ((spinAux L r).Grp 1) n}
    (B : AuxiliaryTransfer (G := G) D g V) (A : ℕ → ℝ) (hn : 2 ≤ n)
    (hg : g.IsRegular A) (hb : 0 < D.b)
    (hc : ((spinAux L r).per 0).IsCoarse g ((spinAux L r).per 1))
    (U : ((spinAux L r).Grp 0 → Amb n) → ℝ)
    (hU : ContDiff ℝ (⊤ : ENat) U) (he : ∀ q, U (ambientConfig q) = D.action q) :
    ContDiff ℝ 1 B.action := by
  let X := spinAux L r
  let read := fun z : X.Grp 0 × Fin n → ℝ =>
    spinChartReadAmbient B.chart.pole B.chart.noise B.chart.σ z
  have hr := chart_readout_smooth (X := X.Grp 0) B.chart.pole B.chart.noise_pos.le
    (by linarith [B.chart.sigma_ge]) (B.chart.small.trans_lt (by norm_num))
  have hO := observation_smooth g D.b (X.per 0) (X.per 1) A hn hg hb hc V
  have haction : B.action = fun z => (U+observationAction g D.b (X.per 0) (X.per 1)
      hg.lawful hc V) (ambientConfig (read z)) := by
    funext z
    unfold AuxiliaryTransfer.action
    change D.action (read z) - Real.log (X.locTransition (fun _ => g) (fun _ => D.b)
      0 (read z) V) = _
    rw [sub_eq_add_neg, ← he, ← observation_trace X 0 g D.b A (by omega) hg hc (read z) V]
    rfl
  rw [haction]
  exact ((hU.add hO).comp hr).of_le (by simp)

end

end SigmaModel.SpinDivergence
