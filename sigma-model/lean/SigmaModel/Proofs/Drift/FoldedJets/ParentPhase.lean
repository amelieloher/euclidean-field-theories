module

public import SigmaModel.Proofs.Drift.FoldedJets.ScaledFields
public import SigmaModel.Proofs.Drift.FoldedJets.FieldSmooth
public import SigmaModel.Proofs.Drift.FiniteConditional.Density
import all SigmaModel.Proofs.Drift.Finite.PartitionJets

/-!
# The regular conditional phase in the parent chart, L2219–2229.
All variables in the phase are scaled tangent fields. The inverse normal
precision is retained until its Taylor coefficients are read.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open DriftFinite DriftFiniteJoint
open scoped Matrix

noncomputable section

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] {d : ℕ}
    (I : SigmaModel.FormalInput X Y) (v : Y → Amb d)

def parentRead (g : ℝ) (w : X → Amb (d+1)) : X → Amb d :=
  fun x => readTail (parentBase (v (I.parent x)) g (w x))

def scaledCoarse (g : ℝ) : ℝ :=
  (∑ r : RowOf Y, ‖∑ y, I.rows' r y • outBase (v y) g‖^2)/2

def commonCost (κ : Lattice → ℝ) (g : ℝ) (u : X → Amb d) : ℝ :=
  scaledEnergy I.fine κ I.poly u 1 (g^2) +
    scaledObservation (Matrix.of I.ops.avg) u v (g^2)

def radialMatrix (g : ℝ) : Matrix X X ℝ :=
  fun x y => -I.prec x y / 2 * ‖scaledRef I v g x - scaledRef I v g y‖^2

def normalMatrix (g : ℝ) : Matrix X X ℝ :=
  Matrix.of I.prec + radialMatrix I v g

def mixedScalar (g : ℝ) (w : X → Amb (d+1)) (y : X) : ℝ :=
  ∑ x, I.prec x y * inner ℝ (scaledRef I v g y) (w x)

def normalForm (g : ℝ) (w : X → Amb (d+1)) : ℝ :=
  ∑ x, ∑ y, (normalMatrix I v g)⁻¹ x y * mixedScalar I v g w x * mixedScalar I v g w y

def affineSquare (g : ℝ) (w : X → Amb (d+1)) : ℝ :=
  ∑ r : RowOf X ⊕ Y, ‖affineField (Matrix.of I.full : Matrix (RowOf X ⊕ Y) X ℝ)
    (scaledOffset I v g) w r‖^2

/-- Exact conditional perturbation relative to the output energy and fixed
ambient Gaussian. -/
def parentPhase (κ : Lattice → ℝ) (g : ℝ) (w : X → Amb (d+1)) : ℝ :=
  scaledCoarse I v g - commonCost I v κ g (parentRead I v g w) +
    (affineSquare I v g w - affineSquare I v g (scaledMean I v g))/2 -
    (normalForm I v g w - normalForm I v g (scaledMean I v g))/2 -
    (∑ x, areaLog (g^2*‖w x‖^2))/2 +
    Real.log (1 + Matrix.of I.ops.cov * radialMatrix I v g).det / 2

omit [DecidableEq X] [Fintype Y] in
theorem parent_read_smooth {r : ℕ∞} :
    ContDiff ℝ r (fun p : ℝ × (X → Amb (d+1)) => parentRead I v p.1 p.2) := by
  let R : X → ℝ × Amb (d+1) → Amb d :=
    fun x p => readTail (parentBase (v (I.parent x)) p.1 p.2)
  have hR (x : X) : ContDiff ℝ r (R x) :=
    (read_tail_smooth (r := r)).comp (parent_base_smooth (r := r) _)
  exact smooth_field_local R hR

omit [DecidableEq X] in
theorem common_cost_smooth (κ : Lattice → ℝ) {r : ℕ∞} :
    ContDiff ℝ r (fun p : ℝ × (X → Amb d) => commonCost I v κ p.1 p.2) := by
  unfold commonCost
  have h₁ := (scaledEnergy_smooth I.fine κ I.poly (d := d) (k := r)).comp
    (show ContDiff ℝ r (fun p : ℝ × (X → Amb d) => ((p.2, (1 : ℝ)), p.1^2)) by fun_prop)
  have h₂ := (scaledObservation_smooth (Matrix.of I.ops.avg) (d := d) (k := r)).comp
    (show ContDiff ℝ r (fun p : ℝ × (X → Amb d) => ((p.2,v),p.1^2)) by fun_prop)
  exact h₁.add h₂

omit [DecidableEq X] [Fintype X] in
theorem coarse_scaled_smooth {r : ℕ∞} : ContDiff ℝ r (scaledCoarse I v) := by
  unfold scaledCoarse
  apply ContDiff.div_const
  apply ContDiff.sum
  intro r _
  exact (contDiff_norm_sq ℝ).comp (ContDiff.sum fun y _ =>
    (out_base_smooth (v y)).const_smul _)

omit [DecidableEq X] [Fintype X] [Fintype Y] in
theorem radial_matrix_smooth (x y : X) {r : ℕ∞} :
    ContDiff ℝ r (fun g => radialMatrix I v g x y) :=
  contDiff_const.mul ((contDiff_norm_sq ℝ).comp
    ((scaled_ref_smooth I v x).sub (scaled_ref_smooth I v y)))

omit [DecidableEq X] [Fintype X] [Fintype Y] in
theorem normal_matrix_smooth (x y : X) {r : ℕ∞} :
    ContDiff ℝ r (fun g => normalMatrix I v g x y) :=
  contDiff_const.add (radial_matrix_smooth I v x y)

private theorem matrix_det_smooth {Z M : Type} [Fintype M] [DecidableEq M]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : Z → Matrix M M ℝ) {r : WithTop ℕ∞}
    (hA : ∀ i j, ContDiff ℝ r (fun z => A z i j)) :
    ContDiff ℝ r (fun z => (A z).det) := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hA _ _)

omit [Fintype Y] in
theorem normal_inv_smooth (g : ℝ) (h : (normalMatrix I v g).det ≠ 0)
    (x y : X) {r : ℕ∞} :
    ContDiffAt ℝ r (fun g => (normalMatrix I v g)⁻¹ x y) g := by
  have hadj : ContDiff ℝ r (fun g => (normalMatrix I v g).adjugate x y) := by
    simp only [Matrix.adjugate_apply]
    apply matrix_det_smooth
    intro i j
    by_cases hi : i = y
    · subst i
      simpa using (contDiff_const (c := (Pi.single x 1 : X → ℝ) j))
    · simpa [Matrix.updateRow_ne hi] using normal_matrix_smooth I v i j
  have hdet := matrix_det_smooth (normalMatrix I v) (normal_matrix_smooth I v (r := r))
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Pi.inv_apply] using (hdet.contDiffAt.inv h).mul hadj.contDiffAt

omit [DecidableEq X] [Fintype Y] in
theorem mixed_scalar_smooth (x : X) {r : ℕ∞} :
    ContDiff ℝ r (fun p : ℝ × (X → Amb (d+1)) => mixedScalar I v p.1 p.2 x) := by
  unfold mixedScalar
  apply ContDiff.sum
  intro y _
  apply contDiff_const.mul
  exact ((scaled_ref_smooth I v x).comp contDiff_fst).inner ℝ
    ((contDiff_apply _ _ y).comp contDiff_snd)

omit [Fintype Y] in
theorem normal_form_smooth_at (p : ℝ × (X → Amb (d+1)))
    (h : (normalMatrix I v p.1).det ≠ 0) {r : ℕ∞} :
    ContDiffAt ℝ r (fun p : ℝ × (X → Amb (d+1)) => normalForm I v p.1 p.2) p := by
  unfold normalForm
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact (((normal_inv_smooth I v p.1 h i j).comp p contDiffAt_fst).mul
    (mixed_scalar_smooth I v i).contDiffAt).mul (mixed_scalar_smooth I v j).contDiffAt

omit [DecidableEq X] in
theorem affine_square_smooth {r : ℕ∞} :
    ContDiff ℝ r (fun p : ℝ × (X → Amb (d+1)) => affineSquare I v p.1 p.2) := by
  unfold affineSquare affineField
  apply ContDiff.sum
  intro r _
  apply (contDiff_norm_sq ℝ).comp
  exact (ContDiff.sum fun x _ => ((contDiff_apply _ _ x).comp contDiff_snd).const_smul _).add
    ((scaled_offset_smooth I v r).comp contDiff_fst)

omit [DecidableEq X] in
private theorem mean_pair_smooth {r : ℕ∞} :
    ContDiff ℝ r (fun p : ℝ × (X → Amb (d+1)) => (p.1, scaledMean I v p.1)) := by
  have hm : ContDiff ℝ r (scaledMean I v) :=
    contDiff_pi.mpr fun x => scaled_mean_smooth I v x
  exact contDiff_fst.prodMk (hm.comp contDiff_fst)

omit [Fintype Y] in
private theorem log_det_smooth (g : ℝ)
    (hlog : (1 + Matrix.of I.ops.cov * radialMatrix I v g).det ≠ 0) {r : ℕ∞} :
    ContDiffAt ℝ r (fun g => Real.log (1 + Matrix.of I.ops.cov * radialMatrix I v g).det) g := by
  have hlogdet : ContDiff ℝ r (fun g => (1 + Matrix.of I.ops.cov * radialMatrix I v g).det) := by
    apply matrix_det_smooth
    intro i j
    simp only [Matrix.add_apply, Matrix.mul_apply]
    exact contDiff_const.add (ContDiff.sum fun k _ => contDiff_const.mul
      (radial_matrix_smooth I v k j))
  exact hlogdet.contDiffAt.log hlog

omit [AddCommGroup X] [DecidableEq X] in
private theorem area_sum_smooth {r : ℕ∞} :
    ContDiff ℝ r (fun p : ℝ × (X → Amb (d+1)) => ∑ x, areaLog (p.1^2*‖p.2 x‖^2)) := by
  apply ContDiff.sum
  intro x _
  have h : ContDiff ℝ r (fun p : ℝ × (X → Amb (d+1)) => p.1^2*‖p.2 x‖^2) :=
    (contDiff_fst.pow 2).mul
      ((contDiff_norm_sq ℝ).comp ((contDiff_apply _ _ x).comp contDiff_snd))
  exact areaLog_smooth.comp h

omit [DecidableEq X] in
private theorem parent_cost_smooth (κ : Lattice → ℝ) {r : ℕ∞} :
    ContDiff ℝ r (fun p : ℝ × (X → Amb (d+1)) =>
      commonCost I v κ p.1 (parentRead I v p.1 p.2)) := by
  let E := ℝ × (X → Amb (d+1))
  let R : E → ℝ × (X → Amb d) := fun p => (p.1,parentRead I v p.1 p.2)
  let A : ℝ × (X → Amb d) → ℝ := fun p => commonCost I v κ p.1 p.2
  have hR : ContDiff ℝ r R := contDiff_fst.prodMk (parent_read_smooth I v)
  have hA : ContDiff ℝ r A := common_cost_smooth I v κ
  change ContDiff ℝ r (A ∘ R)
  exact hA.comp hR

omit [DecidableEq X] in
private theorem parent_affine_smooth {r : ℕ∞} :
    ContDiff ℝ r (fun p : ℝ × (X → Amb (d+1)) =>
      (affineSquare I v p.1 p.2 - affineSquare I v p.1 (scaledMean I v p.1))/2) := by
  have h : ContDiff ℝ r (fun p : ℝ × (X → Amb (d+1)) => affineSquare I v p.1 p.2) :=
    affine_square_smooth I v
  exact (h.sub (h.comp (mean_pair_smooth I v))).div_const 2

private theorem parent_normal_smooth (p : ℝ × (X → Amb (d+1)))
    (h : (normalMatrix I v p.1).det ≠ 0) {r : ℕ∞} :
    ContDiffAt ℝ r (fun p : ℝ × (X → Amb (d+1)) =>
      (normalForm I v p.1 p.2 - normalForm I v p.1 (scaledMean I v p.1))/2) p := by
  let q := (p.1, scaledMean I v p.1)
  have hq : (normalMatrix I v q.1).det ≠ 0 := h
  have hs := normal_form_smooth_at I v q hq (r := r)
  exact ((normal_form_smooth_at I v p h).sub
    (hs.comp p (mean_pair_smooth I v).contDiffAt)).div_const 2

theorem parent_phase_smooth_at (κ : Lattice → ℝ) (p : ℝ × (X → Amb (d+1)))
    (h : (normalMatrix I v p.1).det ≠ 0)
    (hlog : (1 + Matrix.of I.ops.cov * radialMatrix I v p.1).det ≠ 0) {r : ℕ∞} :
    ContDiffAt ℝ r (fun p : ℝ × (X → Amb (d+1)) => parentPhase I v κ p.1 p.2) p := by
  let E := ℝ × (X → Amb (d+1))
  let e (p : E) := scaledCoarse I v p.1
  let c (p : E) := commonCost I v κ p.1 (parentRead I v p.1 p.2)
  let a (p : E) := (affineSquare I v p.1 p.2 - affineSquare I v p.1 (scaledMean I v p.1))/2
  let n (p : E) := (normalForm I v p.1 p.2 - normalForm I v p.1 (scaledMean I v p.1))/2
  let A (p : E) := (∑ x, areaLog (p.1^2*‖p.2 x‖^2))/2
  let l (p : E) := Real.log (1 + Matrix.of I.ops.cov * radialMatrix I v p.1).det / 2
  have he : ContDiffAt ℝ r e p :=
    (coarse_scaled_smooth I v).contDiffAt.comp p contDiffAt_fst
  have hc : ContDiffAt ℝ r c p := (parent_cost_smooth I v κ).contDiffAt
  have ha : ContDiffAt ℝ r a p := (parent_affine_smooth I v).contDiffAt
  have hn : ContDiffAt ℝ r n p := parent_normal_smooth I v p h
  have hA : ContDiffAt ℝ r A p := (area_sum_smooth (X := X) (d := d)).contDiffAt.div_const 2
  have hl : ContDiffAt ℝ r l p := ((log_det_smooth I v p.1 hlog).comp p contDiffAt_fst).div_const 2
  change ContDiffAt ℝ r (e-c+a-n-A+l) p
  exact ((((he.sub hc).add ha).sub hn).sub hA).add hl

end

end SigmaModel.DriftFoldedJets
