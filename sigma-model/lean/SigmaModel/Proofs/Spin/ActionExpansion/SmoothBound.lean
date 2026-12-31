module

public import SigmaModel.Proofs.Spin.ActionExpansion.Error
public import SigmaModel.Defs.Spin.Action
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import SigmaModel.Defs.Spin.Chart
import SigmaModel.Proofs.Spin.Auxiliary.PotentialRemainder
import SigmaModel.Proofs.Spin.Auxiliary.ChartJets

/-!
# Smooth bulk bound for SpinActionExpansion

L3326 bounds the smooth bulk term by the sixth power of the noise.
The same order is retained for its first derivative in L3472.
-/

public section

namespace SigmaModel.SpinActionExpansion

noncomputable section

open SpinAuxPotential LiftFlatScore

theorem smooth_fold_error (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (e : Sph n)
        (σ g N : ℝ), 1 ≤ σ → 0 < g → 0 ≤ N → 2 * g * σ ^ 20 ≤ 1 / 64 →
        ∀ f : (spinActionPatch σ 0 → Amb n) → ℝ,
        ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f →
        (∀ (w : LocWord (spinActionPatch σ 0) n) (q : Config (spinActionPatch σ 0) n),
          w.IsUnit → w.length ≤ 4 →
          g ^ w.length * |Bg.rotWord w f (Bg.ambientConfig q)| ≤ N) →
        ∀ z : G × Fin n → ℝ, ErrorLe (fun v => spinActionFold T
          (spinActionTranslate f) (spinChartReadAmbient e g σ v)) z
          ((Fintype.card G : ℝ) * C * N * σ ^ 128) := by
  classical
  obtain ⟨A,hA,H⟩ := clipCoord_jet n 4
  obtain ⟨C,hC,H'⟩ := remainder_fold n A hA
  refine ⟨2*C,by linarith,?_⟩
  intro G _ _ T e σ g N hσ hg hN hsmall f hf hword z
  let u := fun (p : G × Fin n → ℝ) x => clipCoord e (σ ^ 20) x p
  let q := fun (p : G × Fin n → ℝ) => spinChartReadAmbient e g σ p
  let P : (G × Fin n → ℝ) →L[ℝ] (G × Fin n → ℝ) := ContinuousLinearMap.id ℝ _
  have hP : ‖P‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hU (x : G) : JetAt 4 (fun p => u p x) z A :=
    H P hP e (σ ^ 20) x z (one_le_pow₀ hσ)
  have hu (p : G × Fin n → ℝ) (x : G) : ‖u p x‖ ≤ 1 := clipCoord_norm e _ x p
  have ht (p : G × Fin n → ℝ) (x : G) :
      inner ℝ (e : Amb n) (u p x) = 0 := clipCoord_tangent e _ x p
  have he (p : G × Fin n → ℝ) (x : G) : (q p x : Amb n) =
      Real.sqrt (1 - (2 * g * σ ^ 20) ^ 2 * ‖u p x‖ ^ 2) • (e : Amb n) +
        (2 * g * σ ^ 20) • u p x :=
    chart_read_eq e hg.le (zero_lt_one.trans_le hσ) (hsmall.trans (by norm_num)) x p
  have h := H' T z e u q σ g N hσ hg hN hsmall (hu z) hu ht he hU f hf hword
  refine ⟨h.smooth.differentiableAt (by norm_num),?_⟩
  have h0 := h.norm_le 0 (by decide)
  have h1 := h.norm_le 1 (by decide)
  rw [norm_iteratedFDeriv_zero] at h0
  rw [norm_iteratedFDeriv_one] at h1
  dsimp [q] at h0 h1
  change ‖spinActionFold T (spinActionTranslate f) (spinChartReadAmbient e g σ z)‖ +
    ‖fderiv ℝ (fun x => spinActionFold T (spinActionTranslate f)
      (spinChartReadAmbient e g σ x)) z‖ ≤ _
  rw [Real.norm_eq_abs]
  linarith only [h0,h1]

end

end SigmaModel.SpinActionExpansion
