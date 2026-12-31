module

public import SigmaModel.Proofs.Exp.IntegralBase.LocalJets
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! Integrable domination of the physical test after density transfer, L1507–L1514. -/

public section

namespace SigmaModel.IntegralBase

open Classical MeasureTheory Set

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (C : Finset (StepLabel G G')) (V : Config G' n)

local notation "B" => X.selections.support C
local notation "m" => StepOn.patternOf C
local notation "ηType" => Config (X.fixed B m) n
local notation "ZType" => (X.free B m × Fin n → ℝ)

@[expose] noncomputable def noiseSize (Z : ZType) : ℝ :=
  ∑ x : X.free B m, if x.1 ∈ readSites X B C then
    ‖tang (X.parent V x : Amb n) (WithLp.toLp 2 fun i => Z (x,i))‖^2 else 0

theorem noiseSize_nonneg (Z : ZType) : 0 ≤ noiseSize X C V Z := by
  unfold noiseSize
  exact Finset.sum_nonneg fun x _ => by split <;> positivity

theorem noiseSize_measurable : Measurable (noiseSize X C V) := by
  unfold noiseSize
  apply Finset.measurable_sum
  intro x hx
  by_cases h : x.1 ∈ readSites X B C
  · simp only [ite_eq_left h]
    apply Measurable.pow_const _ 2
    apply Measurable.norm
    unfold tang
    have hm : Measurable fun Z : ZType => WithLp.toLp 2 (fun i => Z (x,i)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable.comp
        (Measurable.of_eval fun i => measurable_pi_apply _)
    exact hm.sub ((measurable_const.inner (𝕜 := ℝ) hm).smul measurable_const)
  · simp [h]

@[expose] def failureEvent (η : ηType) : Set ZType :=
  {Z | ∀ l ∈ failures C, X.Fails ⟨B,m,V,X.sample B m V η Z⟩ l}

@[expose] noncomputable def momentAmplitude (D Kmark C₀ : ℝ)
    (w : TermKind → G' → Finset G' → ℝ) (N : Finset G → Finset (EdgeOf G) → ℝ) : ℝ :=
  markedAmplitude X C Kmark * (∏ l ∈ C, bareEnvelope C₀ w N l) * (jetScale X C D)^8

@[expose] noncomputable def majorant (η : ηType) (D Kmark C₀ : ℝ)
    (w : TermKind → G' → Finset G' → ℝ) (N : Finset G → Finset (EdgeOf G) → ℝ)
    (Z : ZType) : ℝ :=
  (failureEvent X C V η).indicator (fun _ => momentAmplitude X C D Kmark C₀ w N) Z

theorem majorant_eq (η : ηType) (D Kmark C₀ : ℝ)
    (w : TermKind → G' → Finset G' → ℝ) (N : Finset G → Finset (EdgeOf G) → ℝ)
    (Z : ZType) :
    majorant X C V η D Kmark C₀ w N Z =
      (markedAmplitude X C Kmark *
        ∏ l ∈ C, factorEnvelope X ⟨B,m,V,X.sample B m V η Z⟩ C₀ w N l) *
          (jetScale X C D)^8 := by
  unfold majorant momentAmplitude
  rw [envelope_product]
  by_cases h : Z ∈ failureEvent X C V η
  · rw [Set.indicator_of_mem h]
    rw [ite_eq_left (show ∀ l ∈ failures C,
      X.Fails ⟨B,m,V,X.sample B m V η Z⟩ l from h)]
  · simp [Set.indicator_of_notMem h,show ¬ ∀ l ∈ failures C,
      X.Fails ⟨B,m,V,X.sample B m V η Z⟩ l from h]

theorem majorant_moment (η : ηType) (D Kmark C₀ : ℝ)
    (hC₀ : 0 ≤ C₀) (hD : 1 ≤ D)
    (w : TermKind → G' → Finset G' → ℝ) (hw : ∀ κ o P, 0 ≤ w κ o P)
    (N : Finset G → Finset (EdgeOf G) → ℝ) (hN : ∀ P J, 0 ≤ N P J)
    (e : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hS : MeasurableSet (failureEvent X C V η))
    (h : ∫⁻ Z in failureEvent X C V η, ENNReal.ofReal ((1+noiseSize X C V Z)^e)
      ∂X.noise n B m ≤ ENNReal.ofReal M) :
    Integrable (fun Z => majorant X C V η D Kmark C₀ w N Z *
      (1+noiseSize X C V Z)^e) (X.noise n B m) ∧
    ∫ Z, majorant X C V η D Kmark C₀ w N Z *
      (1+noiseSize X C V Z)^e ∂X.noise n B m ≤
        momentAmplitude X C D Kmark C₀ w N * M := by
  have hA : 0 ≤ momentAmplitude X C D Kmark C₀ w N := by
    unfold momentAmplitude
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (Finset.prod_nonneg fun l _ => bareEnvelope_nonneg hC₀ hw hN l)) (by
        dsimp [jetScale]
        positivity)
  have he : (fun Z => majorant X C V η D Kmark C₀ w N Z *
      (1+noiseSize X C V Z)^e) =
      (failureEvent X C V η).indicator
        (fun Z => momentAmplitude X C D Kmark C₀ w N * (1+noiseSize X C V Z)^e) := by
    funext Z
    by_cases hZ : Z ∈ failureEvent X C V η <;> simp [majorant,hZ]
  rw [he]
  exact event_moment (X.noise n B m) _ hS (noiseSize X C V)
    (noiseSize_measurable X C V) (noiseSize_nonneg X C V) e M _ hM hA h

end SigmaModel.IntegralBase

