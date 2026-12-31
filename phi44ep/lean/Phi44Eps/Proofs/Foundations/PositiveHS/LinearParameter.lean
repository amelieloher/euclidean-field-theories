module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.Matrix
import Phi44Eps.Proofs.Foundations.Tangent.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Linear matrix equations with a parameter

`continuous_linear_parameter`: if `J(p,t) = 1 + ∫₀ᵗ M(p,s) J(p,s) ds` with `M` continuous in `(p,s)`, then `J` is continuous in `(p,t)`. Used for the tangent flow (paper `paper/phi44eps.tex`, line 8136).
-/

open MeasureTheory Set Function
open scoped NNReal Matrix

namespace Phi44Eps.Proofs.PositiveHS

variable {X P : Type*} [Fintype X] [DecidableEq X] [TopologicalSpace P] [LocallyCompactSpace P]

private theorem exists_column {M : P → ℝ → Matrix X X ℝ} (hM : Continuous (uncurry M)) {J : P → ℝ≥0 → Matrix X X ℝ} (hJ : ∀ p, Continuous (J p))
    (h : ∀ p (t : ℝ≥0) x y, J p t x y = (1 : Matrix X X ℝ) x y + ∫ s in (0 : ℝ)..t, (M p s * J p s.toNNReal) x y) (y : X) :
    ∃ N : P → ℝ → X → ℝ, Continuous (uncurry N) ∧ ∀ p (t : ℝ≥0) x, J p t x y = N p t x := by
  let A : P → ℝ → (X → ℝ) →L[ℝ] (X → ℝ) := fun p s => (Matrix.toLin' (M p s)).toContinuousLinearMap
  have hA : Continuous (uncurry A) := by
    refine continuous_clm_apply.2 fun v => ?_
    exact hM.matrix_mulVec continuous_const
  obtain ⟨N, hN, hNe⟩ := Tangent.linear_exists hA (Pi.single y 1)
  refine ⟨N, hN, fun p t x => ?_⟩
  have hAs : Continuous (A p) := hA.comp (continuous_const.prodMk continuous_id)
  have hNs : Continuous (N p) := hN.comp (continuous_const.prodMk continuous_id)
  let g : ℝ → X → ℝ := fun s x => J p s.toNNReal x y
  have hg : Continuous g := continuous_pi fun x => ((hJ p).comp continuous_real_toNNReal).matrix_elem x y
  have hi1 (r : ℝ) : IntervalIntegrable (fun s => A p s (g s)) volume 0 r := (hAs.clm_apply hg).intervalIntegrable _ _
  have hi2 (r : ℝ) : IntervalIntegrable (fun s => A p s (N p s)) volume 0 r := (hAs.clm_apply hNs).intervalIntegrable _ _
  have hge (r : ℝ) (hr : 0 ≤ r) : g r = Pi.single y 1 + ∫ s in (0 : ℝ)..r, A p s (g s) := by
    funext x
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x).intervalIntegral_comp_comm (hi1 r)
    simp only [ContinuousLinearMap.proj_apply] at h1
    rw [Pi.add_apply, ← h1]
    change J p r.toNNReal x y = _
    rw [h, Real.coe_toNNReal r hr, Matrix.one_apply, Pi.single_apply]
    rfl
  have h2 := Tangent.linear_unique hAs (g := fun s => g s - N p s) (hg.sub hNs) (fun r hr => by
    simp only [map_sub]
    rw [intervalIntegral.integral_sub (hi1 r) (hi2 r), hNe p r hr, hge r hr, add_sub_add_left_eq_sub]) t t.2
  have h3 := congrFun h2 x
  simp only [g, Pi.sub_apply, Real.toNNReal_coe, Pi.zero_apply] at h3
  exact sub_eq_zero.1 h3

public theorem continuous_linear_parameter {M : P → ℝ → Matrix X X ℝ} (hM : Continuous (uncurry M)) {J : P → ℝ≥0 → Matrix X X ℝ} (hJ : ∀ p, Continuous (J p))
    (h : ∀ p (t : ℝ≥0) x y, J p t x y = (1 : Matrix X X ℝ) x y + ∫ s in (0 : ℝ)..t, (M p s * J p s.toNNReal) x y) : Continuous (uncurry J) := by
  choose N hN hNe using exists_column hM hJ h
  refine continuous_pi fun x => continuous_pi fun y => ?_
  have e : (fun q : P × ℝ≥0 => uncurry J q x y) = fun q => uncurry (N y) (q.1, (q.2 : ℝ)) x := funext fun q => hNe y q.1 q.2 x
  rw [e]
  exact (continuous_apply x).comp ((hN y).comp (continuous_fst.prodMk (NNReal.continuous_coe.comp continuous_snd)))

end Phi44Eps.Proofs.PositiveHS
