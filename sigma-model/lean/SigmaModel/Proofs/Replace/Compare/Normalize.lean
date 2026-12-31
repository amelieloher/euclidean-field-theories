module

public import SigmaModel.Proofs.Replace.Compare.Matrix
public import SigmaModel.Proofs.Compact.Quartic.Taylor
public import SigmaModel.Proofs.Loc.Chords.ChartChord
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring

/-! # Tangential component of the comparison force (P2:L1292–1299). -/

public section

open SigmaModel.Compact SigmaModel.CompactQuartic SigmaModel.Bg
open Filter
open scoped Topology Matrix

namespace SigmaModel.Replace.Compare

noncomputable section

variable {R : ℕ} [NeZero R]

private theorem objective_eq_spin (d : Tests) (c : ℝ)
    (K : Matrix (Site R R) (Site R R) ℝ) (q : Config (Site R R) 3) :
    objective d c K (Replace.ambient q) = spinQuadratic K q + d.V q := by
  unfold objective
  have h : matrixEnergy (K-c • lapMatrix R) (Replace.ambient q) =
      (matrixPair K (Replace.ambient q) (Replace.ambient q) -
        c*matrixPair (lapMatrix R) (Replace.ambient q) (Replace.ambient q))/2 := by
    change matrixPair (K-c • lapMatrix R) _ _ / 2 = _
    rw [matrixPair_sub_matrix, matrixPair_smul_matrix]
  rw [h, matrixPair_lapMatrix]
  simp only [real_inner_self_eq_norm_sq, Xi, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : (∑ e : Bond R, c * ‖diff (Replace.ambient q) e‖^2/2) =
      c*(∑ e : Bond R, ‖diff (Replace.ambient q) e‖^2)/2 := by
    simp only [← Finset.sum_div, ← Finset.mul_sum]
  rw [h1]
  have h2 (e : Bond R) : ‖diff (Replace.ambient q) e‖ = chord q e := by
    unfold diff Replace.ambient chord
    exact norm_sub_rev _ _
  simp_rw [h2]
  unfold matrixPair spinQuadratic Tests.V Replace.ambient
  ring

private def normalizeField (v : Site R R → Amb 3) : Site R R → Amb 3 :=
  fun x => hat (v x)

private def fieldProj (q : Config (Site R R) 3) :
    (Site R R → Amb 3) →L[ℝ] (Site R R → Amb 3) :=
  ContinuousLinearMap.pi (fun x => (tangentProjection (q x)).comp (ContinuousLinearMap.proj x))

omit [NeZero R] in
private theorem normalizeField_at (q : Config (Site R R) 3) :
    normalizeField (Replace.ambient q) = Replace.ambient q := by
  funext x
  simp [normalizeField, Replace.ambient, hat]

private theorem hasFDerivAt_normalizeField (q : Config (Site R R) 3) :
    HasFDerivAt normalizeField (fieldProj q) (Replace.ambient q) := by
  apply hasFDerivAt_pi.mpr
  intro x
  have h := ((hat_smooth (spin_ne_zero (q x))).differentiableAt (by simp)).hasFDerivAt
  rw [hat_fderiv_unit] at h
  exact h.comp (Replace.ambient q)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Site R R => Amb 3) x).hasFDerivAt

omit [NeZero R] in
private theorem fieldProj_single (q : Config (Site R R) 3) (x : Site R R) (v : Amb 3) :
    fieldProj q (Pi.single x v) = Pi.single x (spinProj (q x) v) := by
  classical
  funext y
  by_cases he : y = x
  · subst y
    simp [fieldProj, tangentProjection_apply, spinProj]
  · simp [fieldProj, Pi.single_eq_of_ne he]

private theorem normalized_energy_eventually (d : Tests) (c : ℝ)
    (U : Config (Site R R) 3 → ℝ) (K : Matrix (Site R R) (Site R R) ℝ)
    (q : Config (Site R R) 3) :
    normalizedExtension (spinEnergy d U) =ᶠ[𝓝 (Replace.ambient q)]
      normalizedExtension (remainder K U) + objective d c K ∘ normalizeField := by
  have hn (x : Site R R) : ∀ᶠ w : Site R R → Amb 3 in 𝓝 (Replace.ambient q), w x ≠ 0 :=
    (continuous_apply x).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (spin_ne_zero (q x)))
  filter_upwards [Filter.eventually_all.mpr hn] with w hw
  let v : Config (Site R R) 3 := fun x => unitSpin (w x) (hw x)
  have hv : normalizeField w = Replace.ambient v := by
    funext x
    rfl
  rw [Pi.add_apply, Function.comp_apply, hv, objective_eq_spin]
  unfold normalizedExtension
  rw [dite_eq_left hw, dite_eq_left hw]
  change spinEnergy d U v = remainder K U v + (spinQuadratic K v + d.V v)
  unfold spinEnergy remainder
  ring

/-- The ambient objective derivative in a tangential direction is the difference of
the two normalized first jets. -/
theorem tangent_force_eq {d : Tests} {c C rate : ℝ}
    {U : Config (Site R R) 3 → ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
    (hU : IsRegularEnergy d.τ C rate U) (hXi : Differentiable ℝ (Xi d c))
    {q : Config (Site R R) 3} (hq : q ∈ chart d.τ) (x : Site R R) (v : Amb 3) :
    fderiv ℝ (objective d c K) (Replace.ambient q) (Pi.single x (spinProj (q x) v)) =
      jet (spinEnergy d U) q ![x] ![v] - jet (remainder K U) q ![x] ![v] := by
  have hR : DifferentiableAt ℝ (normalizedExtension (remainder K U)) (Replace.ambient q) :=
    ((remainder_smooth hU (K := K)).contDiffAt
      ((chart_open d.τ).mem_nhds (coe_mem_ambient hq))).differentiableAt (by simp)
  have hobj : Differentiable ℝ (objective d c K) := by
    unfold objective
    apply (differentiable_matrixEnergy _).add
    apply Differentiable.fun_sum
    intro e _
    apply hXi.comp
    unfold diff
    fun_prop
  have hF := hasFDerivAt_normalizeField q
  have hD := (hobj.differentiableAt.hasFDerivAt.comp _ hF)
  rw [normalizeField_at] at hD
  have hE := hR.hasFDerivAt.add hD
  have hEq := (normalized_energy_eventually d c U K q).fderiv_eq (𝕜 := ℝ)
  simp only [jet, iteratedFDeriv_one_apply, Matrix.cons_val_zero]
  change _ = fderiv ℝ (normalizedExtension (spinEnergy d U)) (Replace.ambient q)
      (Pi.single x v) - fderiv ℝ (normalizedExtension (remainder K U)) (Replace.ambient q)
      (Pi.single x v)
  rw [hEq, hE.fderiv, add_apply, ContinuousLinearMap.comp_apply, fieldProj_single]
  ring

end
end SigmaModel.Replace.Compare
