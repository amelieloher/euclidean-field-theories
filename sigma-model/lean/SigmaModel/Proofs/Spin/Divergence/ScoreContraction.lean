module

public import SigmaModel.Proofs.Spin.Divergence.AuxiliaryIdentity
public import SigmaModel.Proofs.Spin.Divergence.BlockLift
public import SigmaModel.Proofs.Tools.History.RotationDerivative

/-!
# The score difference in the returned divergence

L3364–L3367. Pushing the effective velocity through the graph readout
gives the same rotation coefficients at each auxiliary and actual site.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinDivergence.ChartTransfer

open Bg LiftFlatScore LiftPushforward

noncomputable section

variable {X G : Type} [Fintype X] [Fintype G] [DecidableEq G] {n : ℕ}
variable (D : ChartTransfer X G n)

omit [Fintype G] [DecidableEq G] in
open Classical in
theorem readout_effective_velocity (u : (X × Fin n → ℝ) → X × Fin n → ℝ)
    (q : Config G n)
    (hχ : D.cutoff (D.coords (ambientConfig q)) ≠ 0)
    (hpos : ∀ x, 0 < inner ℝ (D.pole : Amb n) (q (D.label x) : Amb n))
    (x : X) :
    let z := D.coords (ambientConfig q)
    let v := D.cutoff z • projectedCoords D.pole (u z)
    fderiv ℝ (fun w => (spinChartReadAmbient D.pole D.noise D.σ w x : Amb n)) z v =
      D.field u (ambientConfig q) (D.label x) := by
  intro z v
  have he : siteVector x v = D.effective u z x := by
    have hv : v = (fun i : X × Fin n => D.effective u z i.1 i.2) :=
      (congrFun (D.effective_coordinates u) z).symm
    rw [hv]
    ext j
    exact siteVector_apply x _ j
  rw [D.graph_velocity q hχ hpos x v, he, ambientProj_eq_self D.pole (D.effective_tangent u z x),
    D.field_label u q hpos]

open Classical in
theorem score_difference (A : (G → Amb n) → ℝ)
    (A₀ : (X → Amb n) → ℝ) (hA₀ : Differentiable ℝ A₀)
    (u : (X × Fin n → ℝ) → X × Fin n → ℝ) (q : Config G n)
    (hχ : D.cutoff (D.coords (ambientConfig q)) ≠ 0)
    (hpos : ∀ x, 0 < inner ℝ (D.pole : Amb n) (q (D.label x) : Amb n)) :
    let z := D.coords (ambientConfig q)
    let v := D.cutoff z • projectedCoords D.pole (u z)
    let q₀ := fun x => q (D.label x)
    fderiv ℝ A (ambientConfig q) (D.field u (ambientConfig q)) -
      fderiv ℝ (fun w => A₀ (ambientConfig (spinChartReadAmbient D.pole D.noise D.σ w))) z v =
      ∑ x : X, ∑ a : RotPlane n,
        inner ℝ (planeGenerator a (q (D.label x))) (D.field u (ambientConfig q) (D.label x)) *
        (rotDeriv (D.label x) (planeGenerator a) A (ambientConfig q) -
          rotDeriv x (planeGenerator a) A₀ (ambientConfig q₀)) := by
  intro z v q₀
  let read := fun w : X × Fin n → ℝ => ambientConfig (spinChartReadAmbient D.pole D.noise D.σ w)
  have hread := SpinOutput.chart_readout_smooth (X := X) D.pole D.noise_pos.le
    (by linarith [D.sigma_ge]) (D.small.trans_lt (by norm_num))
  have hq : read z = ambientConfig q₀ := funext fun x =>
    congrArg Subtype.val (D.read_recovers q hχ hpos x)
  have hv : fderiv ℝ read z v = fun x => D.field u (ambientConfig q) (D.label x) := by
    funext x
    have h := (ContinuousLinearMap.proj x : (X → Amb n) →L[ℝ] Amb n).hasFDerivAt.comp z
      ((hread.differentiable (by simp)) z).hasFDerivAt
    change HasFDerivAt (fun w => (spinChartReadAmbient D.pole D.noise D.σ w x : Amb n))
      _ z at h
    have he := congrArg (fun L : (X × Fin n → ℝ) →L[ℝ] Amb n => L v) h.fderiv
    exact he.symm.trans (D.readout_effective_velocity u q hχ hpos x)
  rw [show (fun w => A₀ (ambientConfig (spinChartReadAmbient D.pole D.noise D.σ w))) =
    A₀ ∘ read from rfl, fderiv_comp z (hA₀ (read z)) (hread.differentiable (by simp) z),
    ContinuousLinearMap.comp_apply, hq, hv]
  have he (P : (G → Amb n) → ℝ) :
      fderiv ℝ P (ambientConfig q) (D.field u (ambientConfig q)) =
        ∑ x : G, ∑ a : RotPlane n, inner ℝ (planeGenerator a (q x))
          (D.field u (ambientConfig q) x) * rotDeriv x (planeGenerator a) P (ambientConfig q) := by
    conv_lhs => rw [← direction_as_rotation_sum q _ (D.field_tangent u q)]
    simp only [map_sum,map_smul,smul_eq_mul,rotDeriv]
  have he₀ : fderiv ℝ A₀ (ambientConfig q₀) (fun x => D.field u (ambientConfig q) (D.label x)) =
      ∑ x : X, ∑ a : RotPlane n, inner ℝ (planeGenerator a (q (D.label x)))
        (D.field u (ambientConfig q) (D.label x)) *
        rotDeriv x (planeGenerator a) A₀ (ambientConfig q₀) := by
    conv_lhs => rw [← direction_as_rotation_sum q₀ _ (fun x => D.field_tangent u q (D.label x))]
    simp only [map_sum,map_smul,smul_eq_mul,rotDeriv,q₀]
  rw [he,he₀]
  let g := fun x : G => ∑ a : RotPlane n, inner ℝ (planeGenerator a (q x))
    (D.field u (ambientConfig q) x) * rotDeriv x (planeGenerator a) A (ambientConfig q)
  have hsum : (∑ x : G, g x) = ∑ x : X, g (D.label x) := by
    rw [← Finset.sum_map Finset.univ D.label]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have h : x ∉ Set.range D.label := by simpa using hx
    simp [g, D.field_outside u x h]
  change (∑ x : G, g x) - _ = _
  rw [hsum]
  simp only [g,mul_sub,Finset.sum_sub_distrib]

end

end SigmaModel.SpinDivergence.ChartTransfer
