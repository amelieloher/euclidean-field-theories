module

public import SigmaModel.Proofs.Del.SampleJoin.SpatialBlend
public import SigmaModel.Proofs.Del.SampleJoin.SampledArc

/-!
# Matching the endpoint bridges to a sampled template

Where the interpolation weight equals one the sample has the template's exact
value, and the agreement of the two exteriors joins the pieces, P2:L4505.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Compact

variable {R : ℕ} [NeZero R]

/-- The two interpolated endpoints have the same exterior where the
original endpoints and the templates agree. -/
theorem radialBlend_agreesOff {h a : ℝ} {o : Site R R} {A : Finset (Site R R)}
    {q q' : Spins R 3} {v w : JoinContField} {hnear hnear'}
    (hq : agreesOff A q q')
    (hv : ∀ x ∉ A, v (nodePoint h o x) = w (nodePoint h o x)) :
    agreesOff A ((radialBlend h a o q v hnear).path 1)
      ((radialBlend h a o q' w hnear').path 1) := by
  intro x hx
  apply Subtype.ext
  rw [Blend.coe_path (by simp), Blend.coe_path (by simp)]
  unfold Blend.raw Blend.perturbation
  simp only [radialBlend, hq x hx, hv x hx]

theorem radialBlend_reads_template {h a : ℝ} {o x : Site R R} {q : Spins R 3}
    {v : JoinContField} {hnear} (hx : ‖nodePoint h o x‖ ≤ a - 1)
    (hv : ‖v (nodePoint h o x)‖ = 1) :
    ((radialBlend h a o q v hnear).path 1 x : Amb 3) = v (nodePoint h o x) :=
  Blend.path_one_of_weight_one (radialWeight_one hx) hv

/-- Replace the nodes in the middle patch by the second template.
On a window where the bridge reads the first template exactly, this middle
sample reads the second template exactly. -/
theorem patchSample_reads_template {A W : Finset (Site R R)} {h a : ℝ} {o : Site R R}
    {q : Spins R 3} {v w : JoinContField} {hnear}
    (hread : ∀ x ∈ W, ‖nodePoint h o x‖ ≤ a - 1)
    (hunit : ∀ x ∈ W, ‖v (nodePoint h o x)‖ = 1)
    (hunit' : ∀ x ∈ A, ‖w (nodePoint h o x)‖ = 1)
    (hoff : ∀ x ∉ A, v (nodePoint h o x) = w (nodePoint h o x)) :
    ∀ x ∈ W, (patchSample A ((radialBlend h a o q v hnear).path 1)
      (fun x => w (nodePoint h o x)) hunit' x : Amb 3) = w (nodePoint h o x) := by
  intro x hx
  by_cases hx' : x ∈ A
  · exact patchSample_apply hx'
  · rw [patchSample_apply_off hx', radialBlend_reads_template (hread x hx) (hunit x hx), hoff x hx']

theorem patchSample_radialBlend_endpoint {h a : ℝ} {o : Site R R} {A : Finset (Site R R)}
    {q q' : Spins R 3} {v w : JoinContField} {hnear hnear'}
    (hq : agreesOff A q q')
    (hoff : ∀ x ∉ A, v (nodePoint h o x) = w (nodePoint h o x))
    (hweight : ∀ x ∈ A, ‖nodePoint h o x‖ ≤ a - 1)
    (hunit : ∀ x ∈ A, ‖w (nodePoint h o x)‖ = 1) :
    patchSample A ((radialBlend h a o q v hnear).path 1) (fun x => w (nodePoint h o x)) hunit =
      (radialBlend h a o q' w hnear').path 1 := by
  funext x
  by_cases hx : x ∈ A
  · apply Subtype.ext
    exact (patchSample_apply hx).trans (radialBlend_reads_template (hweight x hx) (hunit x hx)).symm
  · rw [patchSample_apply_off hx]
    exact radialBlend_agreesOff hq hoff x hx

end SigmaModel.DelSampleJoin
