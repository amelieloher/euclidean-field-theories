module

public import SigmaModel.Proofs.Mob.Radial.Initial
public import SigmaModel.Proofs.Mob.Radial.ScaleBudget
public import SigmaModel.Proofs.Spin.Prediction.Scales
public import SigmaModel.Proofs.Mob.Radial.Flow

/-! Polynomial budget of the reduced test at L5243. -/

public section

namespace SigmaModel.MobRadialBounds

open Bg SpinPredictionBounds CostAngleChord SpinGrouped

theorem initial_budget (n : ℕ) (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∃ T : ℝ, 1 < T ∧ ∀ x ≥ T, ∀ b ≥ T, b ≤ 2*x →
      ∀ (W : (spinWindow 0 (spinRadius 1 b) → Amb n) → Amb n),
      SpinCOne W →
      (∀ q : Config (spinWindow 0 (spinRadius 1 b)) n,
        ∀ v : spinWindow 0 (spinRadius 1 b) × Fin n,
        ‖fderiv ℝ W (ambientConfig q) (FormCalc.frame q v)‖ ≤ C*x^2) →
      ∀ (V : ReferenceTest (n := n) (l := 1) (S := spinWindow 0 (spinRadius 1 b))
        A (fun y => A * spinDecay (euclNorm (y.1-0)))),
      ∃ d D' : ℝ, 0 ≤ d ∧ 0 ≤ D' ∧ d+C*D' ≤ x^4 ∧
        (∀ q : Config (spinWindow 0 (spinRadius 1 b)) n, spinGood b 3 q →
          ∀ u, SpinVelocity (origin b) b q u →
          ‖fderiv ℝ (degreeOneIso n ∘ W) (ambientConfig q) u‖ ≤ d) ∧
        ∀ q : Config (spinWindow 0 (spinRadius 1 b)) n, spinGood b 3 q →
          ∀ u, SpinVelocity (origin b) b q u →
          ‖fderiv ℝ V.val (ambientConfig q) u‖ ≤ D' := by
  obtain ⟨T,hT,hw⟩ := window_budget
  obtain ⟨G,hG,hV⟩ := reference_derivative
  let T' := max T (2*(n:ℝ)*C+C*(G*A)+2)
  refine ⟨T',hT.trans_le (le_max_left _ _),?_⟩
  intro x hx b hb hb' W hW hWd V
  have hx₁ : 1 < x := hT.trans_le ((le_max_left _ _).trans hx)
  have hb₁ : 1 < b := hT.trans_le ((le_max_left _ _).trans hb)
  have hbpos : 0 < b := by linarith
  have hg₁ : spinNoise b ≤ 1 := by
    unfold spinNoise
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hb₁.le)
  have hg := noise_pos hbpos
  let d := 2*(n:ℝ)*C*x^3
  let D' := G*A
  have hD' : 0 ≤ D' := by dsimp [D']; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  refine ⟨d,D',hd,hD',?_,?_,?_⟩
  · have hxh := (le_max_right _ _).trans hx
    dsimp [d,D']
    have hx₃ : 1 ≤ x^3 := one_le_pow₀ hx₁.le
    have hcG : 0 ≤ C*(G*A) := by positivity
    calc
      _ ≤ (2*(n:ℝ)*C+C*(G*A))*x^3 := by nlinarith only [hcG,hx₃]
      _ ≤ x*x^3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  · intro q hq u hu
    have hdW := siteDeriv_of_frame W q (C*x^2) (by positivity) (hWd q)
    have h := velocity_derivative_le (origin b) W q u hu
      (fun _ => (n:ℝ)*(C*x^2)) hdW (fun _ => by positivity)
    have hsum := (hw b ((le_max_left _ _).trans hb)).2.2 (0:Lattice)
    have hnorm : ‖fderiv ℝ (degreeOneIso n ∘ W) (ambientConfig q) u‖ =
        ‖fderiv ℝ W (ambientConfig q) u‖ := by
      have he := (degreeOneIso n).toContinuousLinearEquiv.hasFDerivAt.comp
        (ambientConfig q) (cOne_diff hW q).hasFDerivAt
      change ‖fderiv ℝ ((degreeOneIso n).toContinuousLinearEquiv ∘ W) (ambientConfig q) u‖ = _
      rw [he.fderiv]
      exact (degreeOneIso n).norm_map _
    rw [hnorm]
    refine h.trans ?_
    rw [← Finset.mul_sum]
    change spinNoise b * ((n:ℝ)*(C*x^2) * ∑ y : spinWindow 0 (spinRadius 1 b),
      euclNorm (y.1-0)^2) ≤ d
    calc
      _ ≤ 1*((n:ℝ)*(C*x^2)*(2*x)) := by gcongr; exact hsum.trans hb'
      _ = d := by dsimp [d]; ring
  · intro q hq u hu
    exact (hV (origin b) hg.le hA V q u hu).trans
      (by dsimp [D']; nlinarith only [mul_le_mul_of_nonneg_left hg₁ (show 0 ≤ G*A by positivity)])

end SigmaModel.MobRadialBounds
