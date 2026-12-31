module

public import Phi44Eps.Statements.Foundations.FndB.Energies
import Phi44Eps.Proofs.Foundations.DiffusionPath.ExistsUnique
import Phi44Eps.Proofs.Foundations.Forced.LinearOrder
import Phi44Eps.Proofs.Foundations.SpinEnergy.Energy
import Phi44Eps.Proofs.Foundations.Tangent.First

/-!
# The derivative of the flow of the spins in the initial value

Paper `paper/phi44eps.tex`, e.vol.tangent and the first display of Step 2 of the proof of Lemma 15.7 (lines 5741–5757), for the finite system with a ferromagnetic matrix `J = -(A + λ)` and one path of the noise:
the derivative `Υ_t` of the solution in the initial value solves `∂ₜ Υ = (J - 3g φ²) Υ`, so `0 ≤ Υ_t ≤ K_t` for the solution `K` of `∂ₜ K = J K`, and
`Υ_t(x,x) ≥ exp ∫₀ᵗ (J(x,x) - 3g φ(s,x)²) ds`.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal Matrix

namespace Phi44Eps.Proofs.Correlation

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The derivative of the drift is `-∂²U = J - 3g φ²`. -/
private theorem driftJacobian_spin {g : ℝ≥0∞} (hg : 0 < g) (hg' : g < ⊤) {J : Matrix X X ℝ} (hJ : J.IsSymm)
    (hd : Differentiable ℝ (diffusionDrift 1 (Phi44Eps.spinEnergy g 0 J 0))) (t : ℝ≥0) (φ : X → ℝ) :
    driftJacobian (fun _ => diffusionDrift 1 (Phi44Eps.spinEnergy g 0 J 0)) t φ = J - Matrix.diagonal fun x => 3 * g.toReal * φ x ^ 2 := by
  have hH := (spinEnergy X g 0 J 0 hg hg' hJ).2.2.2.1 φ
  ext x y
  have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x).hasFDerivAt.comp φ (hd φ).hasFDerivAt).fderiv
  have h2 : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x) ∘ diffusionDrift 1 (Phi44Eps.spinEnergy g 0 J 0) =
      fun ψ => -spinGradient (Phi44Eps.spinEnergy g 0 J 0) ψ x := by
    funext ψ
    simp [diffusionDrift]
  rw [h2, fderiv_fun_neg] at h1
  have h3 := congrFun (congrFun hH y) x
  have h4 := DFunLike.congr_fun h1 (Pi.single y 1)
  change fderiv ℝ (diffusionDrift 1 (Phi44Eps.spinEnergy g 0 J 0)) φ (Pi.single y 1) x = _
  refine h4.symm.trans ?_
  change -spinHessian (Phi44Eps.spinEnergy g 0 J 0) φ y x = _
  rw [h3, Matrix.sub_apply, Matrix.sub_apply, hJ.apply, neg_sub, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- **The bounds of the tangent flow** (e.vol.tangent, line 5743, and line 5756). `K` is the solution of `K(t) = 1 + ∫₀ᵗ J K(s) ds`. -/
theorem tangent_bounds {g : ℝ≥0∞} (hg : 0 < g) (hg' : g < ⊤) {J : Matrix X X ℝ} (hJ : J.IsSymm) (hoff : ∀ x y, x ≠ y → 0 ≤ J x y)
    {K : ℝ≥0 → Matrix X X ℝ} (hK : Continuous K) (hKeq : ∀ t x y, K t x y = (1 : Matrix X X ℝ) x y + ∫ s in (0 : ℝ)..t, (J * K s.toNNReal) x y)
    {w : X → ℝ≥0 → ℝ} (hw : ∀ x, Continuous (w x)) {Φ : (X → ℝ) → ℝ≥0 → X → ℝ}
    (hΦ : ∀ u, Φ u 0 = u ∧ IsDiffusionPath 1 (Phi44Eps.spinEnergy g 0 J 0) w (Φ u)) (t : ℝ≥0) (u : X → ℝ) :
    ∃ D : Matrix X X ℝ, HasFDerivAt (fun v => Φ v t) (Matrix.toLin' D).toContinuousLinearMap u ∧ (∀ x y, 0 ≤ D x y ∧ D x y ≤ K t x y) ∧
      ∀ x, Real.exp (∫ s in (0 : ℝ)..t, (J x x - 3 * g.toReal * Φ u s.toNNReal x ^ 2)) ≤ D x x := by
  obtain ⟨hU, -, hgrad, -⟩ := spinEnergy X g 0 J 0 hg hg' hJ
  have hdrift : diffusionDrift 1 (Phi44Eps.spinEnergy g 0 J 0) = fun φ x => -(g.toReal * φ x ^ 3 - (J *ᵥ φ) x - (0 : X → ℝ) x) := by
    funext φ x
    simp [diffusionDrift, hgrad]
  have hd : Differentiable ℝ (diffusionDrift 1 (Phi44Eps.spinEnergy g 0 J 0)) := by
    rw [hdrift]
    refine differentiable_pi.2 fun x => ?_
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hJac (t : ℝ≥0) (φ : X → ℝ) := driftJacobian_spin hg hg' hJ hd t φ
  have hJc : Continuous fun φ : X → ℝ => J - Matrix.diagonal fun x => 3 * g.toReal * φ x ^ 2 :=
    continuous_const.sub (Continuous.matrix_diagonal (by fun_prop))
  have hw' : Continuous (fun t x => w x t) := continuous_pi hw
  obtain ⟨D, hD, hDd, hDeq⟩ := forcedEquationTangent X _ (diffusionPathExistsUnique X 1 _ (by simp) hU.contDiff hU.semiconvex).1 (fun _ => hd)
    (by simp only [hJac]; exact hJc.comp continuous_snd) (fun t => √2 • ((1 : Matrix X X ℝ)ᵀ *ᵥ fun y => w y t)) (by fun_prop) Φ hΦ
  let M : ℝ≥0 → Matrix X X ℝ := fun s => J - Matrix.diagonal fun x => 3 * g.toReal * Φ u s x ^ 2
  have hM : Continuous M := hJc.comp (hΦ u).2.continuous
  have hDu : Continuous (D u) := hD.comp (continuous_const.prodMk continuous_id)
  have hMoff : ∀ t x y, x ≠ y → 0 ≤ M t x y := fun t x y h => by
    simpa [M, Matrix.diagonal_apply_ne _ h] using hoff x y h
  have hMle : ∀ t x y, M t x y ≤ J x y := fun t x y => by
    simp only [M, Matrix.sub_apply, Matrix.diagonal_apply]
    have : 0 ≤ 3 * g.toReal * Φ u t x ^ 2 := by positivity
    split_ifs <;> linarith only [this]
  have hDeq' : ∀ t x y, D u t x y = (1 : Matrix X X ℝ) x y + ∫ s in (0 : ℝ)..t, (M s.toNNReal * D u s.toNNReal) x y := fun t x y => by
    rw [hDeq u t x y]
    simp only [hJac, M]
  obtain ⟨h1, h2, -⟩ := linearFlowOrder X M (D u) hM hDu hMoff hDeq'
  refine ⟨D u t, hDd u t, fun x y => ⟨h1 t x y, ?_⟩, fun x => ?_⟩
  · exact linearFlowOrderMajorant X M (fun _ => J) (D u) K hM continuous_const hDu hK hMoff hMle hDeq' hKeq t x y
  · simpa [M] using h2 t x

end Phi44Eps.Proofs.Correlation
