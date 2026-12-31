module

public import Phi44.Proofs.S1314.Generator.Volterra
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! Smooth dependence of a forced integral ODE on its initial value, using the
Volterra inverse in the implicit function theorem. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace Phi44.Proofs.Generator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {T : ℝ} (hT : 0 ≤ T)

private abbrev Path (T : ℝ) (E : Type*) [TopologicalSpace E] := C(Icc (0 : ℝ) T, E)

/-- On a compact time interval, a continuous solution map of an integral ODE is
smooth when the drift on path space is smooth and its derivative acts pointwise. -/
public theorem contDiff_integral_ode
    (B : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E)) (hB : ContDiff ℝ ∞ B)
    (A : C(Icc (0 : ℝ) T, E) → C(Icc (0 : ℝ) T, E →L[ℝ] E))
    (hA : ∀ u v s, fderiv ℝ B u v s = A u s (v s))
    (W : C(Icc (0 : ℝ) T, E)) (Y : E → C(Icc (0 : ℝ) T, E)) (hY : Continuous Y)
    (he : ∀ x (s : Icc (0 : ℝ) T), Y x s = x + W s +
      ∫ r in (0 : ℝ)..(s : ℝ), B (Y x) (projIcc 0 T hT r)) :
    ContDiff ℝ ∞ Y := by
  let I := Icc (0 : ℝ) T
  let J := volterraOperator hT (ContinuousMap.const I (ContinuousLinearMap.id ℝ E))
  let C := ContinuousLinearMap.const (R := ℝ) (M := E) I
  let Ψ (p : E × Path T E) := p.2 - (C p.1 + W + J (B p.2))
  have hΨ : ContDiff ℝ ∞ Ψ := by
    exact contDiff_snd.sub (((C.contDiff.comp contDiff_fst).add contDiff_const).add
      (J.contDiff.comp (hB.comp contDiff_snd)))
  have heq (x : E) : Ψ (x, Y x) = 0 := by
    ext s
    change Y x s - (x + W s + J (B (Y x)) s) = 0
    dsimp only [J]
    rw [sub_eq_zero, volterraOperator_apply]
    exact he x s
  apply contDiff_iff_contDiffAt.2
  intro x
  let p := (x, Y x)
  let L : (E × Path T E) →L[ℝ] Path T E :=
    ContinuousLinearMap.snd ℝ _ _ - (C.comp (ContinuousLinearMap.fst ℝ _ _) +
      J.comp ((fderiv ℝ B (Y x)).comp (ContinuousLinearMap.snd ℝ _ _)))
  have hd : HasFDerivAt Ψ L p := by
    have hu := (C.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ E (Path T E)).hasFDerivAt).add_const W
    have hv := J.hasFDerivAt.comp p (((hB.differentiable (by simp) (Y x)).hasFDerivAt).comp p
      (ContinuousLinearMap.snd ℝ E (Path T E)).hasFDerivAt)
    exact (ContinuousLinearMap.snd ℝ E (Path T E)).hasFDerivAt.sub (hu.add hv)
  have heL : fderiv ℝ Ψ p ∘L ContinuousLinearMap.inr ℝ E (Path T E) =
      1 - volterraOperator hT (A (Y x)) := by
    rw [hd.fderiv]
    ext v s
    change v s - ((C 0) s + J (fderiv ℝ B (Y x) v) s) =
      v s - volterraOperator hT (A (Y x)) v s
    dsimp only [J]
    rw [map_zero, ContinuousMap.zero_apply, zero_add, volterraOperator_apply, volterraOperator_apply]
    simp only [hA]
    rfl
  have hi : (fderiv ℝ Ψ p ∘L ContinuousLinearMap.inr ℝ E (Path T E)).IsInvertible := by
    rw [heL]
    obtain ⟨u, hu⟩ := volterra_sub_isUnit hT (A (Y x))
    exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ (Path T E) u, hu⟩
  have hΨ' : ContDiffAt ℝ ∞ Ψ p := hΨ.contDiffAt
  have hc : Tendsto (fun y => (y, Y y)) (𝓝 x) (𝓝 p) :=
    (continuous_id.prodMk hY).tendsto x
  have hlocal := hc.eventually (hΨ'.eventually_apply_eq_iff_implicitFunction (by simp) hi)
  have hsame : Y =ᶠ[𝓝 x] hΨ'.implicitFunction (by simp) hi := by
    filter_upwards [hlocal] with y hy
    exact (hy.mp ((heq y).trans (heq x).symm)).symm
  exact (hΨ'.contDiffAt_implicitFunction (by simp) hi).congr_of_eventuallyEq hsame

end Phi44.Proofs.Generator
