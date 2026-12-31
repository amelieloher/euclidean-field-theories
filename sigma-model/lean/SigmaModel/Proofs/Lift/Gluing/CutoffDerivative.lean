module

public import SigmaModel.Proofs.Lift.Gluing.Derivative
public import SigmaModel.Proofs.Lift.Chords.Cutoff
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The squared-chord cutoff is stationary on the good event (L4020 and L4058). -/

public section

open Filter
open scoped Topology

namespace SigmaModel.LiftGluingTools

/-- A differentiable multiplier attaining one at a local maximum preserves the derivative
of any scalar function, including the total derivative convention. -/
theorem fderiv_mul_max {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (x : E) (hf : DifferentiableAt ℝ f x)
    (hfx : f x = 1) (hmax : IsLocalMax f x) :
    fderiv ℝ (fun y => f y * g y) x = fderiv ℝ g x := by
  by_cases hg : DifferentiableAt ℝ g x
  · change fderiv ℝ (f * g) x = _
    rw [fderiv_mul hf hg, hmax.fderiv_eq_zero, hfx]
    simp
  · have hn : ¬ DifferentiableAt ℝ (fun y => f y * g y) x := by
      intro h
      have hdiv := h.mul (hf.inv (show f x ≠ 0 by rw [hfx]; norm_num))
      apply hg
      apply hdiv.congr_of_eventuallyEq
      filter_upwards [hf.continuousAt.eventually_ne (show f x ≠ 0 by rw [hfx]; norm_num)] with y hy
      change g y = f y * g y * (f y)⁻¹
      field_simp
    rw [fderiv_zero_of_not_differentiableAt hn, fderiv_zero_of_not_differentiableAt hg]

/-- Basis derivative of a product is unchanged by a differentiable cutoff on its unit plateau. -/
theorem basisDeriv_mul_cutoff {G : Type*} {n : ℕ} (a : LiftLabel G n) (q : Config G n)
    (χ f : Config G n → ℝ)
    (hχ : DifferentiableAt ℝ (fun t : ℝ => χ (LocScore.siteCurve a.1
      (Bg.planeGenerator a.2) q t)) 0)
    (hχq : χ q = 1) (hχle : ∀ q', χ q' ≤ 1) :
    liftBasisDeriv a (fun v => χ v * f v) q = liftBasisDeriv a f q := by
  let ρ : (Fin 1 → ℝ) → Config G n := fun t =>
    locSpinFlow [(a.1, Bg.planeGenerator a.2)] t q
  have he (t : Fin 1 → ℝ) : ρ t = LocScore.siteCurve a.1 (Bg.planeGenerator a.2) q (t 0) :=
    congrArg (fun t => ρ t) (funext fun i => congrArg t (Fin.eq_zero i))
  have hχ' : DifferentiableAt ℝ (fun t => χ (ρ t)) 0 := by
    simp_rw [he]
    let g := fun t : ℝ => χ (LocScore.siteCurve a.1 (Bg.planeGenerator a.2) q t)
    change DifferentiableAt ℝ (g ∘ fun t : Fin 1 → ℝ => t 0) 0
    have hg : DifferentiableAt ℝ g ((0 : Fin 1 → ℝ) 0) := hχ
    exact hg.comp (0 : Fin 1 → ℝ) (differentiableAt_apply 0 (0 : Fin 1 → ℝ))
  have hq' : ρ 0 = q := by
    rw [he]
    exact LocScore.siteCurve_zero a.1 (Bg.Harmonics.plane_skew a.2) q
  have hmax : IsLocalMax (fun t => χ (ρ t)) 0 :=
    Filter.Eventually.of_forall fun t => by
      change χ (ρ t) ≤ χ (ρ 0)
      rw [hq', hχq]
      exact hχle _
  have hh := fderiv_mul_max (fun t => χ (ρ t)) (fun t => f (ρ t)) 0 hχ'
    (by rw [hq', hχq]) hmax
  unfold liftBasisDeriv locWordDeriv
  change iteratedFDeriv ℝ 1 (fun t => χ (ρ t) * f (ρ t)) 0 (fun j => Pi.single j 1) =
    iteratedFDeriv ℝ 1 (fun t => f (ρ t)) 0 (fun j => Pi.single j 1)
  rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply, hh]

/-- The squared chord is differentiable along every input rotation curve, even at a zero chord. -/
theorem cutoff_curve_differentiable {n : ℕ} (X : TorusChain) (g : StepGrid)
    (b b' : ℝ) (i : ℕ) (x : X.Grp i) (a : LiftLabel (X.Grp i) n)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (hs : 0 < Real.log b) :
    DifferentiableAt ℝ (fun t : ℝ => X.liftCutoff g b b' i x
      (LocScore.siteCurve a.1 (Bg.planeGenerator a.2) q t) V) 0 := by
  classical
  let s := Real.log b
  let P := X.liftBlocks g i x (s ^ 14)
  let Q := fun t => LocScore.siteCurve a.1 (Bg.planeGenerator a.2) q t
  have hQ (y : X.Grp i) : DifferentiableAt ℝ (fun t : ℝ => (Q t y : Amb n)) 0 :=
    (LocScore.hasDerivAt_siteCurve a.1 (Bg.Harmonics.plane_skew a.2) q y).differentiableAt
  obtain ⟨_, _, hcut⟩ := Bg.RescaledCutoff.proof 0
  have hsm := (hcut (s ^ 2) ((2 * s) ^ 2) (by nlinarith)).1.differentiable (by simp)
  unfold TorusChain.liftCutoff
  apply DifferentiableAt.fun_finsetProd
  intro e _
  apply (hsm _).comp
  rcases e with e | e | y
  · simp only [TorusChain.liftPatchChords]
    split
    · simp only [TorusChain.liftFineChord, Periods.diff, mul_pow]
      exact (differentiableAt_const (𝕜 := ℝ) _).mul
        (DifferentiableAt.norm_sq (𝕜 := ℝ) ((hQ _).sub (hQ _)))
    · exact differentiableAt_const _
  · simp only [TorusChain.liftPatchChords]
    split <;> exact differentiableAt_const _
  · simp only [TorusChain.liftPatchChords]
    split
    · simp only [TorusChain.liftParentChord, mul_pow]
      exact (differentiableAt_const (𝕜 := ℝ) _).mul
        (DifferentiableAt.norm_sq (𝕜 := ℝ) ((hQ _).sub (differentiableAt_const (𝕜 := ℝ) _)))
    · exact differentiableAt_const _

end SigmaModel.LiftGluingTools
