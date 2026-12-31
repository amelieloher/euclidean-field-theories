module

public import SigmaModel.Proofs.Spin.Source.ScalarSource
public import SigmaModel.Proofs.Spin.Source.ActionReadout

/-!
# The actual action and score in the source chart
L3472–L3477 and L3483–L3489. Differentiate the common action
expansion in the fixed-pole translated direction.
-/

public section

namespace SigmaModel.SpinSource

open Bg SpinContraction

/-- A local action expansion produces action and score coefficients of the required
orders, using the global clips and score bound. -/
theorem point_action_data {L r n : ℕ} [NeZero L] {S S' : Finset Lattice}
    (P : PredictionPoint L r n S S') (u : S' → Amb n)
    (K η B D : ℝ) (hK : 2 ≤ K) (_hη : 0 < η) (hB : 0 ≤ B) (_hD : 0 ≤ D)
    (hKD : B * (1 + D) ≤ K) (d : ℕ)
    (hσ : 1 ≤ P.D.σ) (_hg : 0 ≤ spinNoise P.D.b) (hg' : spinNoise P.D.b ≤ 1)
    (hW : ContDiff ℝ 1 P.potential)
    (hWs : ∀ z, |P.potential (z,P.coords)| ≤ spinNoise P.D.b)
    (hSs : ∀ z, |P.score u z| ≤ spinNoise P.D.b)
    (hh : ‖(P.translated u, P.dir u)‖ ≤ D * P.D.σ ^ 20)
    (hw : ‖P.coords‖ ≤ P.D.σ ^ 12)
    (D₂ : (Fin 2 → ((spinAux L r).Grp 0 × Fin n) ⊕ ((spinAux L r).Grp 1 × Fin n)) → ℝ)
    (D₄ : (Fin 4 → ((spinAux L r).Grp 0 × Fin n) ⊕ ((spinAux L r).Grp 1 × Fin n)) → ℝ)
    (h₂ : ∀ i, spinWickIncident (pointJointDist P) η i D₂ ≤ K)
    (h₄ : ∀ i, spinWickIncident (pointJointDist P) η i D₄ ≤ K)
    (he : ∀ z w, ‖z‖ ≤ P.D.σ ^ 18 → ‖w‖ ≤ P.D.σ ^ 12 →
      let err := fun q : Src L r n × FixedPoleOut L r n =>
        P.potential q - spinNoise P.D.b ^ 2 *
          (spinWickEval D₂ (Sum.elim q.1 q.2) + spinWickEval D₄ (Sum.elim q.1 q.2))
      ‖err (z,w)‖ + ‖fderiv ℝ err (z,w)‖ ≤ B * spinNoise P.D.b ^ 4 * P.D.σ ^ d) :
    ∃ A : SourceActionData (pointJointDist P) (P.translated u) P.coords (P.dir u)
      (spinNoise P.D.b) P.D.σ K η (d + 20),
      A.W = (fun z => P.potential (z,P.coords)) ∧ A.s = P.score u := by
  let W := fun z : Src L r n => P.potential (z, P.coords)
  let s := P.score u
  have hWc : Continuous W := hW.continuous.comp (continuous_id.prodMk continuous_const)
  have hsc : Continuous s :=
    (((hW.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const)
  have hglobal (z : Src L r n) : |W z| + |s z| ≤ K * P.D.σ ^ (d + 20) := by
    calc
      _ ≤ 2 := by linarith only [hWs z, hSs z, hg']
      _ ≤ K := hK
      _ ≤ _ := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hσ)
  refine ⟨⟨D₂, D₄, h₂, h₄, W, s, hWc, hsc, hWs, hSs, hglobal, ?_⟩, rfl, rfl⟩
  intro z hz
  have H := action_expansion_direction P.potential (hW.differentiable one_ne_zero)
    D₂ D₄ (spinNoise P.D.b) (B * spinNoise P.D.b ^ 4 * P.D.σ ^ d) z
    (P.translated u) P.coords (P.dir u)
    (he z P.coords (hz.trans (pow_le_pow_right₀ hσ (by decide))) hw)
  have hε : 0 ≤ B * spinNoise P.D.b ^ 4 * P.D.σ ^ d := by positivity
  have hhh : 1 + ‖(P.translated u, P.dir u)‖ ≤ (1 + D) * P.D.σ ^ 20 := by
    nlinarith only [hh, one_le_pow₀ hσ (n := 20)]
  refine (add_le_add H.1 H.2).trans ?_
  calc
    _ = B * spinNoise P.D.b ^ 4 * P.D.σ ^ d * (1 + ‖(P.translated u,P.dir u)‖) := by ring
    _ ≤ B * spinNoise P.D.b ^ 4 * P.D.σ ^ d * ((1 + D) * P.D.σ ^ 20) :=
      mul_le_mul_of_nonneg_left hhh hε
    _ = (B * (1 + D)) * spinNoise P.D.b ^ 4 * P.D.σ ^ (d + 20) := by rw [pow_add]; ring
    _ ≤ _ := by gcongr

end SigmaModel.SpinSource
