module

public import SigmaModel.Proofs.Drift.OneStep.AffineSmooth
public import SigmaModel.Proofs.Drift.OneStep.JetInputs
import SigmaModel.Proofs.Drift.MapRegularity.TensorLineInputs
import SigmaModel.Proofs.Drift.MapRegularity.ScalarEnvironment

/-!
# Time paths on compatible finite quotients

L2375–L2408. The folded time path has finitely many affine coordinates.
Its first two time derivatives can therefore be taken using the
joint smoothness of the finite corrections.
-/

public section

open scoped Matrix Matrix.Norms.Operator Topology

namespace SigmaModel.DriftMapOneStepBounds

/-- The finite polynomial path, with first and second scalar directions. -/
@[expose] def finiteJetEval {d : ℕ} {X : Type} (K : Fin 3 → X → X → ℝ)
    (F : Fin 2 → DriftTensor d X 4) (G : DriftTensor d X 6) (t : ℝ) :
    DriftTensors d X :=
  ⟨fun x y => K 0 x y + t * K 1 x y + t ^ 2 * K 2 x y,
    fun I w => F 0 I w + t * F 1 I w, G⟩

/-- The same path written in three affine coordinates. -/
@[expose] def finiteJetControl {d : ℕ} {X : Type} (K : Fin 3 → X → X → ℝ)
    (F : Fin 2 → DriftTensor d X 4) (G : DriftTensor d X 6) (j : Fin 3) :
    DriftTensors d X :=
  if j = 0 then finiteJetEval K F G 0
  else if j = 1 then
    ⟨K 0 + K 1, F 0 + F 1, G⟩
  else ⟨K 0 + K 2, F 0, G⟩

theorem finiteJetEval_affine {d : ℕ} {X : Type} (K : Fin 3 → X → X → ℝ)
    (F : Fin 2 → DriftTensor d X 4) (G : DriftTensor d X 6) (t : ℝ) :
    finiteJetEval K F G t =
      tensorAffine (finiteJetControl K F G) (![1 - t - t ^ 2, t, t ^ 2]) := by
  unfold finiteJetEval tensorAffine finiteJetControl
  congr 1
  · funext x y
    simp [Fin.sum_univ_three, finiteJetEval]
    ring
  · funext I w
    simp [Fin.sum_univ_three, finiteJetEval]
    ring
  · funext I w
    simp [Fin.sum_univ_three, finiteJetEval]
    ring

theorem finiteJetControl_multilinear {d : ℕ} {X : Type} (K : Fin 3 → X → X → ℝ)
    (F : Fin 2 → DriftTensor d X 4) (G : DriftTensor d X 6)
    (hF : ∀ j I, ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, F j I w = A w)
    (hG : ∀ I, ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, G I w = A w) :
    (∀ j I, ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, (finiteJetControl K F G j).F I w = A w) ∧
    (∀ j I, ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, (finiteJetControl K F G j).G I w = A w) := by
  constructor
  · intro j I
    obtain ⟨A, hA⟩ := hF 0 I
    obtain ⟨B, hB⟩ := hF 1 I
    fin_cases j
    · exact ⟨A, fun w => by simp [finiteJetControl, finiteJetEval, hA]⟩
    · exact ⟨A+B, fun w => by simp [finiteJetControl, hA, hB]⟩
    · exact ⟨A, fun w => by simp [finiteJetControl, hA]⟩
  · intro j I
    obtain ⟨A, hA⟩ := hG I
    fin_cases j <;> exact ⟨A, fun w => by simp [finiteJetControl, finiteJetEval, hA]⟩

/-- The two corrections on a finite polynomial path are smooth,
with positive inverse in a neighborhood of zero. -/
theorem finite_jet_corrections_smooth {d m : ℕ} {J X Y : Type}
    [Fintype J] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (weight : J → ℝ) (hw : ∑ j, weight j = 1) (site : Y → J → X)
    (K : Fin 3 → X → X → ℝ) (F : Fin 2 → DriftTensor d X 4) (G : DriftTensor d X 6)
    (hF : ∀ j I, ∃ A : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, F j I w = A w)
    (hG : ∀ I, ∃ A : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, G I w = A w)
    (Q : Matrix Y X ℝ) (hQ : Q = (fun y x => ∑ j, if site y j = x then weight j else 0))
    (hU : IsUnit (Matrix.of (finiteJetEval K F G 0).K + Qᵀ * Q))
    (hCov : ∀ᶠ t in nhds (0 : ℝ),
      ((Matrix.of (finiteJetEval K F G t).K + Qᵀ * Q)⁻¹ : Matrix X X ℝ).PosSemidef)
    (p : Fin 2) (I : Fin m → Y) (w : Fin m → Amb d) (n : ℕ) :
    ContDiffAt ℝ n (fun t =>
      let D := driftFiniteCorrections Q (finiteJetEval K F G t) m
      (if p = 0 then D.1 else D.2) I w) 0 := by
  let a (t : ℝ) : Fin 3 → ℝ := ![1 - t - t ^ 2, t, t ^ 2]
  let T := finiteJetControl K F G
  have he (t : ℝ) : finiteJetEval K F G t = tensorAffine T (a t) := finiteJetEval_affine K F G t
  have ha (j : Fin 3) : ContDiffAt ℝ n (fun t => a t j) 0 := by
    fin_cases j <;> simp [a] <;> fun_prop
  have hMult := finiteJetControl_multilinear K F G hF hG
  have hU' : IsUnit (Matrix.of (tensorAffine T (a 0)).K + Qᵀ * Q) := he 0 ▸ hU
  have hCov' : ∀ᶠ t in nhds (0 : ℝ), (∑ j, a t j = 1) ∧
      ((Matrix.of (tensorAffine T (a t)).K + Qᵀ * Q)⁻¹ : Matrix X X ℝ).PosSemidef := by
    filter_upwards [hCov] with t ht
    refine ⟨?_, he t ▸ ht⟩
    simp [a, Fin.sum_univ_three]
    ring
  simp only [he]
  have h := affine_corrections_smooth weight hw site T a 0 ha hMult.1 hMult.2 p I w Q hU' hCov' hQ
  by_cases hp : p = 0 <;> simpa only [hp, ite_true, ite_false] using h

end SigmaModel.DriftMapOneStepBounds
