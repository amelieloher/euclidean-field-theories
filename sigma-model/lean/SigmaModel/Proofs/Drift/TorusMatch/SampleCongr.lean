module

public import SigmaModel.Proofs.Step.LowExpansion.NumeratorTaylor
public import SigmaModel.Proofs.Drift.TorusMatch.AnchorFrame
import all SigmaModel.Proofs.Drift.TorusMatch.AnchorFrame

/-!
# The numerator is independent of the chosen output graph frame, L2231–L2236

It reads the actual output spins and the ambient noise. Equal physical
readouts give exactly equal numerator paths at that scale.
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical LowExpansionAux

private theorem path_apply_congr {A B : Type} {n : ℕ} (K : A → B → ℝ)
    {f h : B → ℝ → Amb n} (x : A) (t : ℝ) (he : ∀ y, f y t = h y t) :
    pathApply K f x t = pathApply K h x t := by
  unfold pathApply
  simp_rw [he]

section Paths

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {n : ℕ}
    (I : FormalInput X Y) {φ ψ : Leg X Y → Amb n} (t : ℝ)
    (hout : ∀ y, pathOut φ y t = pathOut ψ y t)

include hout in
private theorem ref_congr (x : X) :
    FormalInput.pathRef I φ x t = FormalInput.pathRef I ψ x t := hout _

include hout in
private theorem dual_congr (r : RowOf Y) :
    FormalInput.pathDual I φ r t = FormalInput.pathDual I ψ r t :=
  path_apply_congr I.rows' r t hout

include hout in
private theorem carry_congr (r : RowOf X ⊕ Y) :
    FormalInput.pathCarry I φ r t = FormalInput.pathCarry I ψ r t :=
  path_apply_congr I.ops.isoM r t (dual_congr I t hout)

include hout in
private theorem physicalAt_congr {q q' : X → ℝ → Amb n} {d d' : Y → ℝ → Amb n}
    (hq : ∀ x, q x t = q' x t) (hd : ∀ y, d y t = d' y t)
    (r : RowOf X ⊕ Y) :
    FormalInput.pathPhysicalAt I φ q d r t = FormalInput.pathPhysicalAt I ψ q' d' r t := by
  cases r with
  | inl r => simp only [FormalInput.pathPhysicalAt, Sum.elim_inl, Pi.sub_apply,
      path_apply_congr I.rows r t hq, carry_congr I t hout]
  | inr y => simp only [FormalInput.pathPhysicalAt, Sum.elim_inr, Pi.sub_apply, hout y, hd y,
      carry_congr I t hout]

include hout in
private theorem offset_congr (r : RowOf X ⊕ Y) :
    FormalInput.pathOffset I φ r t = FormalInput.pathOffset I ψ r t :=
  physicalAt_congr I t hout (ref_congr I t hout) hout r

include hout in
private theorem mean_congr (x : X) :
    FormalInput.pathMean I φ x t = FormalInput.pathMean I ψ x t := by
  have he (y : X) : SigmaModel.tang (FormalInput.pathRef I φ y t)
      (pathApply (kerT I.full) (FormalInput.pathOffset I φ) y t) =
    SigmaModel.tang (FormalInput.pathRef I ψ y t)
      (pathApply (kerT I.full) (FormalInput.pathOffset I ψ) y t) := by
    rw [ref_congr I t hout, path_apply_congr _ y t (offset_congr I t hout)]
  have hA := path_apply_congr I.ops.cov
    (f := fun y t => SigmaModel.tang (FormalInput.pathRef I φ y t)
      (pathApply (kerT I.full) (FormalInput.pathOffset I φ) y t))
    (h := fun y t => SigmaModel.tang (FormalInput.pathRef I ψ y t)
      (pathApply (kerT I.full) (FormalInput.pathOffset I ψ) y t)) x t he
  unfold FormalInput.pathMean
  rw [ref_congr I t hout, hA]

variable (hz : ∀ x, φ (.noise x) = ψ (.noise x))

include hout hz in
private theorem chart_congr (x : X) :
    FormalInput.pathChart I φ x t = FormalInput.pathChart I ψ x t := by
  unfold FormalInput.pathChart
  rw [mean_congr I t hout, ref_congr I t hout, hz]

include hout hz in
private theorem fine_congr (x : X) :
    FormalInput.pathFineSpin I φ x t = FormalInput.pathFineSpin I ψ x t := by
  unfold FormalInput.pathFineSpin
  rw [chart_congr I t hout hz, ref_congr I t hout]

include hout hz in
private theorem block_congr (y : Y) :
    FormalInput.pathBlockDir I φ y t = FormalInput.pathBlockDir I ψ y t := by
  unfold FormalInput.pathBlockDir FormalInput.pathBlockMean
  rw [path_apply_congr I.ops.avg y t (fine_congr I t hout hz)]

include hout hz in
private theorem cross_congr (r : RowOf Y) :
    FormalInput.pathCross I φ r t = FormalInput.pathCross I ψ r t := by
  have he (h : RowOf X ⊕ Y) :
      h.elim (pathApply I.rows (FormalInput.pathFineSpin I φ))
        (fun y => pathOut φ y - FormalInput.pathBlockDir I φ y) t =
      h.elim (pathApply I.rows (FormalInput.pathFineSpin I ψ))
        (fun y => pathOut ψ y - FormalInput.pathBlockDir I ψ y) t := by
    cases h with
    | inl r => exact path_apply_congr I.rows r t (fine_congr I t hout hz)
    | inr y => simp only [Sum.elim_inr,Pi.sub_apply,hout,block_congr I t hout hz]
  unfold FormalInput.pathCross
  rw [dual_congr I t hout, path_apply_congr (kerT I.ops.isoM) r t he]

include hout in
private theorem normal_congr (r : RowOf Y ⊕ Y) :
    FormalInput.pathNormal I φ r t = FormalInput.pathNormal I ψ r t := by
  unfold FormalInput.pathNormal
  rw [path_apply_congr I.ops.isoN r t (dual_congr I t hout)]

include hout in
private theorem defect_congr (r : RowOf Y) :
    FormalInput.pathDefect I φ r t = FormalInput.pathDefect I ψ r t := by
  have he (z : RowOf Y ⊕ Y) :
    pathApply I.ops.isoN (FormalInput.pathDual I φ) z t =
      pathApply I.ops.isoN (FormalInput.pathDual I ψ) z t :=
    path_apply_congr I.ops.isoN z t (dual_congr I t hout)
  unfold FormalInput.pathDefect
  rw [dual_congr I t hout, path_apply_congr (kerT I.ops.isoM) r t (carry_congr I t hout),
    path_apply_congr (kerT I.ops.isoN) r t he]

include hout hz in
private theorem squares_congr (r : RowOf X ⊕ Y) :
    FormalInput.pathSquares I φ r t = FormalInput.pathSquares I ψ r t := by
  have hp : FormalInput.pathPhysical I φ r t = FormalInput.pathPhysical I ψ r t :=
    physicalAt_congr I t hout (fine_congr I t hout hz) (block_congr I t hout hz) r
  have ha : FormalInput.pathAffine I φ r t = FormalInput.pathAffine I ψ r t := by
    unfold FormalInput.pathAffine
    simp only [Pi.add_apply,path_apply_congr I.full r t (chart_congr I t hout hz),
      offset_congr I t hout]
  have hr : FormalInput.pathResidual I φ r t = FormalInput.pathResidual I ψ r t := by
    unfold FormalInput.pathResidual
    simp only [Pi.add_apply,path_apply_congr I.full r t (mean_congr I t hout),
      offset_congr I t hout]
  unfold FormalInput.pathSquares
  rw [hp,ha,hr]

include hout hz in
private theorem old_congr (y : Y) :
    FormalInput.pathOld I φ y t = FormalInput.pathOld I ψ y t := by
  have he (o : X) (r : Site 0 0) :
      FormalInput.pathRelative I φ o r t = FormalInput.pathRelative I ψ o r t := by
    unfold FormalInput.pathRelative
    rw [fine_congr I t hout hz,fine_congr I t hout hz]
  have hp (o : X) {k : ℕ} (r : Fin k → Site 0 0 × Site 0 0) :
      FormalInput.pathPoly I φ o r t = FormalInput.pathPoly I ψ o r t := by
    unfold FormalInput.pathPoly FormalInput.pathSquare
    simp only [he]
  unfold FormalInput.pathOld
  simp only [hp]

include hout in
private theorem radial_congr (x y : X) :
    FormalInput.pathCovRadial I φ x y t = FormalInput.pathCovRadial I ψ x y t := by
  unfold FormalInput.pathCovRadial FormalInput.pathRadial
  simp only [ref_congr I t hout]

include hout in
private theorem tangent_congr {U V : X → ℝ → Amb n} (hUV : ∀ x, U x t = V x t) (x : X) :
    FormalInput.pathTangent I φ U x t = FormalInput.pathTangent I ψ V x t := by
  have hm (w : X) : FormalInput.pathMixed I φ U w t = FormalInput.pathMixed I ψ V w t := by
    unfold FormalInput.pathMixed
    simp only [ref_congr I t hout,hUV]
  unfold FormalInput.pathTangent
  simp only [ref_congr I t hout,hUV,hm,radial_congr I t hout]

include hout hz in
/-- All terms of the sample numerator depend only on physical output
spins and the ambient noise field at the chosen scale. -/
theorem numerator_congr (y : Y) :
    FormalInput.pathNumerator I φ y t = FormalInput.pathNumerator I ψ y t := by
  have ha (x : X) : FormalInput.pathArea I φ x t = FormalInput.pathArea I ψ x t := by
    unfold FormalInput.pathArea
    rw [chart_congr I t hout hz]
  have ht (x : X) : FormalInput.pathTrace I φ x t = FormalInput.pathTrace I ψ x t := by
    unfold FormalInput.pathTrace
    simp only [radial_congr I t hout]
  unfold FormalInput.pathNumerator
  simp only [ha, cross_congr I t hout hz, defect_congr I t hout, normal_congr I t hout,
    old_congr I t hout hz, squares_congr I t hout hz, ht,
    tangent_congr I t hout (chart_congr I t hout hz),
    tangent_congr I t hout (mean_congr I t hout)]

end Paths

section Moving

open Filter
open scoped Topology

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype Y] {n : ℕ}

noncomputable def movingLegs (e : Amb n) (v : Y → Amb n) (Z : X → Amb n)
    (o : Y) (g : ℝ) : Leg X Y → Amb n :=
  legValue (chartSpin e (v o) g) (fun y => anchorField e (v o) (v y) g) Z

omit [AddCommGroup Y] in
private theorem chart_small (v : Y → Amb n) :
    ∀ᶠ g : ℝ in 𝓝 0, ∀ z, g^2*‖v z‖^2 ≤ 1 := by
  have h (z : Y) : ∀ᶠ g : ℝ in 𝓝 0, g^2*‖v z‖^2 < 1 :=
    (show ContinuousAt (fun g : ℝ => g^2*‖v z‖^2) 0 by fun_prop).eventually_lt_const
      (by norm_num)
  filter_upwards [Filter.eventually_all.mpr h] with g hg z
  exact (hg z).le

omit [AddCommGroup X] [AddCommGroup Y] in
theorem moving_legs_tangent (e : Amb n) (he : inner ℝ e e = 1)
    (v : Y → Amb n) (hv : ∀ y, inner ℝ e (v y) = 0)
    (Z : X → Amb n) (o : Y) :
    ∀ᶠ g : ℝ in 𝓝 0, inner ℝ (movingLegs e v Z o g .pole)
        (movingLegs e v Z o g .pole) = 1 ∧
      ∀ z, inner ℝ (movingLegs e v Z o g .pole) (movingLegs e v Z o g (.out z)) = 0 := by
  filter_upwards [chart_small v] with g hg
  exact ⟨chartSpin_unit he (hv o) (hg o),fun z => anchorField_tangent he (hv o) (hv z) (hg o)⟩

omit [AddCommGroup X] [AddCommGroup Y] [Fintype Y] in
private theorem pathOut_read (e : Amb n) (v : Y → Amb n) (Z : X → Amb n)
    (g : ℝ) (y : Y) :
    pathOut (legValue e v Z) y g = chartSpin e (v y) g := by
  unfold pathOut chartSpin chartScalar
  rw [real_inner_self_eq_norm_sq]
  rfl

theorem moving_numerator_germ (I : FormalInput X Y) (e : Amb n) (he : inner ℝ e e = 1)
    (v : Y → Amb n) (hv : ∀ y, inner ℝ e (v y) = 0) (Z : X → Amb n) (o y : Y) :
    (fun g : ℝ => FormalInput.pathNumerator I (legValue e v Z) y g) =ᶠ[𝓝 0]
      fun g => FormalInput.pathNumerator I (movingLegs e v Z o g) y g := by
  filter_upwards [chart_small v, Filter.eventually_all.mpr (fun z => anchorCos_near (v o) (v z))]
    with g hg hc
  apply numerator_congr I g
  · intro z
    rw [pathOut_read]
    change chartSpin e (v z) g =
      pathOut (legValue (chartSpin e (v o) g)
        (fun y => anchorField e (v o) (v y) g) Z) z g
    rw [pathOut_read]
    exact (moving_chart_read he (hv o) (hv z) (hg o) (hg z) (hc z)).symm
  · intro x
    rfl

end Moving

end SigmaModel.DriftTorusMatch
