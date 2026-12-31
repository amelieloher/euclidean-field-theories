module

public import SigmaModel.Proofs.Spin.Divergence.ActualScore
public import SigmaModel.Proofs.Spin.Divergence.TransferIdentity

/-!
# Joint divergence representative with specified smooth extensions
L3308–L3317, L3358–L3364. The chosen slice extensions determine the measurable
pointwise representative used for the quantitative comparison.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace SigmaModel.SpinDivergence

open Bg
noncomputable section

open Classical in
@[expose] def sphereDivergence {G : Type} [Fintype G] {n : ℕ}
    (A : (G → Amb n) → ℝ) (U : (G → Amb n) → G → Amb n) (q : Config G n) : ℝ :=
  fderiv ℝ A (ambientConfig q) (U (ambientConfig q)) -
    ∑ x : G, ∑ a : RotPlane n, rotDeriv x (planeGenerator a)
      (fun w => inner ℝ (planeGenerator a (w x)) (U w x)) (ambientConfig q)

theorem sphereDivergence_zero {G : Type} [Fintype G] {n : ℕ}
    (A : (G → Amb n) → ℝ) (q : Config G n) :
    sphereDivergence A (fun _ => 0) q = 0 := by
  classical
  unfold sphereDivergence
  simp [rotDeriv,fderiv_fun_const]

theorem sphereDivergence_chart {X G : Type} [Fintype X] [Fintype G] {n : ℕ}
    (B : ChartTransfer X G n) (A : (G → Amb n) → ℝ)
    (u : (X × Fin n → ℝ) → X × Fin n → ℝ) (q : Config G n) :
    sphereDivergence A (B.field u) q = B.returnedDivergence A u q := rfl

theorem joint_residual_weak (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (Ag : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) (i : ℕ)
    (hr : ∀ k < i+1, (g k).IsRegular Ag ∧ 0 < b k)
    (A : Config (X.Grp (i+1)) n → (X.Grp i → Amb n) → ℝ)
    (U : Config (X.Grp (i+1)) n → (X.Grp i → Amb n) → X.Grp i → Amb n)
    (hA : ∀ V, ContDiff ℝ 1 (A V))
    (hAeq : ∀ V q, A V (ambientConfig q) = X.liftReverseAction g b β i q V)
    (hU : ∀ V, ContDiff ℝ 1 (U V))
    (u : Config (X.Grp i) n × Config (X.Grp (i+1)) n → X.Grp i → Amb n)
    (hu : Measurable u) (hUeq : ∀ V q, U V (ambientConfig q) = u (q,V))
    (ht : ∀ q V x, inner ℝ (q x : Amb n) (u (q,V) x) = 0)
    (f : Config (X.Grp i) n → ℝ) (Q : Config (X.Grp (i+1)) n → ℝ)
    (hf : Measurable f) (hQ : Measurable Q) :
    let err := fun p => f p.1 - Q p.2 - sphereDivergence (A p.2) (U p.2) p.1
    StronglyMeasurable err ∧ ∀ V, SpinWeakDivergence (X.locBelow g b β i V)
      (fun q => u (q,V)) (fun q => f q - Q V - err (q,V)) := by
  classical
  intro err
  have hUm : Measurable (fun p : Config (X.Grp i) n × Config (X.Grp (i+1)) n =>
      U p.2 (ambientConfig p.1)) := by simpa only [hUeq] using hu
  have hAm : Measurable (fun p : Config (X.Grp i) n × Config (X.Grp (i+1)) n =>
      A p.2 (ambientConfig p.1)) := by
    simpa only [hAeq] using true_action_measurable X g b β Ag hn i hr
  have htan (V : Config (X.Grp (i+1)) n) (q : Config (X.Grp i) n) (x : X.Grp i) :
      inner ℝ (q x : Amb n) (U V (ambientConfig q) x) = 0 := by rw [hUeq]; exact ht q V x
  have hm : Measurable (fun p : Config (X.Grp i) n × Config (X.Grp (i+1)) n =>
      sphereDivergence (A p.2) (U p.2) p.1) :=
    measurable_sphere_divergence A U hA hU hAm hUm htan
  refine ⟨((hf.comp measurable_fst).sub (hQ.comp measurable_snd) |>.sub hm).stronglyMeasurable,
    fun V => ?_⟩
  have hw := sphere_weak_divergence_trace (A V) (hA V) (U V) (hU V) (htan V)
  have hμ := Tools.reverseAction_withDensity hn X g Ag b β i hr V
  simp_rw [← hAeq V] at hμ
  rw [hμ]
  have he : (fun q => f q - Q V - err (q,V)) = fun q =>
      sphereDivergence (A V) (U V) q := by
    funext q; dsimp only [err]; ring
  rw [he]
  simpa only [hUeq,sphereDivergence] using hw

end

end SigmaModel.SpinDivergence
