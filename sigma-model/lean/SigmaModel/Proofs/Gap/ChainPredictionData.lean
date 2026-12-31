module

public import SigmaModel.Defs.Stiff.Input
import SigmaModel.Proofs.Compact.Profiles.PassProfile

/-!
# Conditional data without histories, P2:L2313–2338, L3760–3770
The estimate of the regular minimum is stated for conditional data. It does not read the
histories, so it applies to the data of a step with the history factor one.
-/

public section

open scoped ContDiff Topology

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred

namespace GapChainPrediction

theorem extension_zero {X : Type*} {n : ℕ} :
    normalizedExtension (fun _ : Config X n => (0 : ℝ)) = fun _ => 0 := by
  funext v
  unfold normalizedExtension
  split <;> rfl

theorem history_one {g : Grid} {d : ℕ} (D : ConditionalData g d) (hD : D.Z = fun _ => 1) :
    D.HistoryControl 1 1 1 := by
  have hjet : ∀ (r : Config g.X (d+1) × Config g.Y (d+1)) (m : ℕ) (I : Fin m → g.X ⊕ g.Y)
      (v : Fin m → Amb (d+1)), Hist.jointJet (fun r => Real.log (D.Z r)) r I v = 0 := by
    intro r m I v
    have h : (fun r => Real.log (D.Z r)) ∘ splitState =
        fun _ : Config (g.X ⊕ g.Y) (d+1) => (0 : ℝ) := by
      funext q
      simp [hD]
    unfold Hist.jointJet jet
    rw [h, extension_zero]
    simp
  refine ⟨by rw [hD]; exact measurable_const, ?_, fun r _ => by simp [hD],
    fun r _ a => by simp [hD], ?_⟩
  · unfold Hist.SmoothOn
    refine (contDiffOn_const (c := (1 : ℝ))).congr fun v hv => ?_
    have hv' : ∀ x, v x ≠ 0 := hv.choose
    simp [normalizedExtension, hv', hD]
  · intro r _ m I v _ _
    refine ⟨?_, fun r' _ i l _ => ?_⟩
    · rw [hjet, abs_zero]
      positivity
    · rw [hjet, hjet, sub_zero, abs_zero]
      positivity

/-- The hypotheses of `ConditionalData.Input` for the data of a step with history factor one. -/
theorem exists_data {g : Grid} {d : ℕ} {φ : ℝ → ℝ} {t : Tests} {b : ℝ}
    (I : Incoming g (d+1)) (S : Config g.Y (d+1) → Config g.X (d+1)) (hg : g.Legal)
    (hφ : IsBump φ) (ht : t.Valid) {c B a csp M' p Cc ac : ℝ} {M Ader : ℕ → ℝ} {j : ℕ}
    (hc : 0 < c) (hQ : IsQuadratic c B csp I.K)
    (hco : ∀ f, c * (dirichlet f + (∑ x, f x^2) / (g.L : ℝ)^2) ≤ quadratic (g.A φ I.K) f)
    (hrow : ∀ x, ∑ y, |g.A φ I.K x y| * (siteDist x y : ℝ)^2 *
      Real.exp (a * siteDist x y / g.L) ≤ B)
    (hAP : g.A φ I.K * g.P φ I.K = (g.Q φ).transpose) (hone : ∀ x, ∑ Y, g.P φ I.K x Y = 1)
    (hP : g.PredictionBound φ I.K a B) (hstep : StepRegular t.τ csp b M M' p I.U I.K)
    (hb : (t.τ^2)⁻¹ ≤ b)
    (hS : ∃ Sstar, CompactCentreEstimates g φ I b t.τ t.kpen t.δ t.σ Cc ac Ader j Sstar S) :
    ∃ W : ConditionalData g d, W.φ = φ ∧ W.tests = t ∧ W.b = b ∧ W.incoming = I ∧
      W.Input c B a csp M' p Cc ac 1 1 1 M Ader j := by
  have hσ : 0 < t.σ := ht.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨trunc⟩ := CompactPassProfileExists.proof (1/32) (1/16) (by norm_num)
  obtain ⟨radial⟩ := CompactPassProfileExists.proof (1/4) (1/2) (by norm_num)
  obtain ⟨wallCut⟩ := CompactPassProfileExists.proof 1 2 (by norm_num)
  obtain ⟨penCut⟩ := CompactPassProfileExists.proof (2*t.σ^2) (4*t.σ^2)
    (by have := pow_pos hσ 2; linarith)
  have hAt : (g.A φ I.K).transpose = g.A φ I.K := by
    simp only [Grid.A, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      hQ.1]
  refine ⟨⟨φ, t, b, I, S, fun _ => 1, trunc, radial, penCut, wallCut⟩, rfl, rfl, rfl, rfl,
    hg, hφ, ht, ⟨hAt, fun f => le_trans ?_ (hco f), hrow, hAP, hone, hP⟩, hQ, hstep, hb, hS,
    history_one _ rfl⟩
  have h0 : 0 ≤ dirichlet f := by
    unfold dirichlet
    positivity
  rw [mul_add, mul_div_assoc', div_mul_eq_mul_div]
  exact le_add_of_nonneg_left (mul_nonneg hc.le h0)

end GapChainPrediction

end SigmaModel
