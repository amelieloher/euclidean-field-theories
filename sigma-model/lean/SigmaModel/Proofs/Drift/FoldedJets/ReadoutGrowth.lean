module

public import SigmaModel.Proofs.Drift.FoldedJets.SampleJoint
public import SigmaModel.Proofs.Drift.FoldedJets.CoordinateGrowth
import all SigmaModel.Proofs.Drift.FoldedJets.CutoffCoordinates
import all SigmaModel.Proofs.Drift.Finite.PartitionJets

/-!
# Polynomial jet majorants for both scaled projection coordinates,
L2231–2236.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open LiftFlatScore DriftFinite

noncomputable section

theorem parent_base_joint_smooth {d : ℕ} {r : ℕ∞} :
    ContDiff ℝ r (fun p : (ℝ × Amb d) × Amb (d+1) =>
      parentBase p.1.2 p.1.1 p.2) := by
  let E := (ℝ × Amb d) × Amb (d+1)
  let a (p : E) := p.1.1^2*‖p.2‖^2
  have ha : ContDiff ℝ r a :=
    (contDiff_fst.fst.pow 2).mul ((contDiff_norm_sq ℝ).comp contDiff_snd)
  have hh := height_smooth.comp ha
  have hd (p : E) : 1+height (a p) ≠ 0 := by
    unfold height; positivity
  unfold parentBase
  exact ((hh.smul (out_base_joint_smooth.comp contDiff_fst)).add
    (((contDiff_fst.fst.neg.mul ((contDiff_norm_sq ℝ).comp contDiff_snd)).div
      (contDiff_const.add hh) hd).smul contDiff_const)).add contDiff_snd

variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
    [DecidableEq X] {d : ℕ} (I : SigmaModel.FormalInput X Y)

abbrev ReadInput (X Y : Type) (d : ℕ) := (Y → Amb d) × (X × Fin (d+1) → ℝ)
abbrev ReadOutput (X : Type) (d : ℕ) := (X → Amb (d+1)) × (X → Amb (d+1))

def parentReadout (p : ReadInput X Y d × ℝ) : ReadOutput X d :=
  let w := parentLin I p.1.1 p.2 p.1.2 + scaledMean I p.1.1 p.2
  (commonProjection I p.1.1 p.2 w,w)

def commonReadout (p : ReadInput X Y d × ℝ) : ReadOutput X d :=
  let w := commonLin p.1.2 + commonMean I p.1.1
  (w,parentProjection I p.1.1 p.2 w)

private def parentReadSample (p : ReadInput X Y d × ℝ) : X → Amb (d+1) :=
  parentLin I p.1.1 p.2 p.1.2 + scaledMean I p.1.1 p.2

private theorem parent_read_sample_smooth {r : ℕ∞} :
    ContDiff ℝ r (parentReadSample I (d := d)) := by
  let E := ReadInput X Y d × ℝ
  let G : E → (ℝ × (Y → Amb d)) × (X × Fin (d+1) → ℝ) :=
    fun p => ((p.2,p.1.1),p.1.2)
  let F : (ℝ × (Y → Amb d)) × (X × Fin (d+1) → ℝ) → X → Amb (d+1) :=
    fun p => parentLin I p.1.2 p.1.1 p.2 + scaledMean I p.1.2 p.1.1
  have hG : ContDiff ℝ r G :=
    (contDiff_snd.prodMk contDiff_fst.fst).prodMk contDiff_fst.snd
  have hF : ContDiff ℝ r F := parent_sample_joint_smooth I
  change ContDiff ℝ r (F ∘ G)
  exact hF.comp hG

private theorem parent_read_component_smooth (x : X) {r : ℕ∞} :
    ContDiff ℝ r (fun p : ReadInput X Y d × ℝ =>
      tang (pole d) (parentBase (p.1.1 (I.parent x)) p.2 (parentReadSample I p x))) := by
  let E := ReadInput X Y d × ℝ
  let G : E → (ℝ × Amb d) × Amb (d+1) :=
    fun p => ((p.2,p.1.1 (I.parent x)),parentReadSample I p x)
  let F : (ℝ × Amb d) × Amb (d+1) → Amb (d+1) :=
    fun p => tang (pole d) (parentBase p.1.2 p.1.1 p.2)
  have hG : ContDiff ℝ r G :=
    (contDiff_snd.prodMk ((contDiff_apply _ _ _).comp contDiff_fst.fst)).prodMk
      ((contDiff_apply _ _ x).comp (parent_read_sample_smooth I))
  have hF : ContDiff ℝ r F := smooth_tang contDiff_const parent_base_joint_smooth
  change ContDiff ℝ r (F ∘ G)
  exact hF.comp hG

theorem parent_readout_smooth {r : ℕ∞} :
    ContDiff ℝ r (parentReadout (d := d) I) := by
  let E := ReadInput X Y d × ℝ
  have h : ContDiff ℝ r (fun p : E => commonProjection I p.1.1 p.2 (parentReadSample I p)) := by
    unfold commonProjection
    exact contDiff_pi.mpr (fun x => parent_read_component_smooth I x)
  change ContDiff ℝ r (fun p : E =>
    (commonProjection I p.1.1 p.2 (parentReadSample I p),parentReadSample I p))
  exact h.prodMk (parent_read_sample_smooth I)

omit [DecidableEq X] in
private theorem common_mean_joint_smooth {r : ℕ∞} :
    ContDiff ℝ r (fun v : Y → Amb d => commonMean I v) := by
  have hl : ContDiff ℝ r (@liftTail d) := by
    unfold liftTail
    let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d+1) => ℝ)).symm
    apply L.contDiff.comp
    apply contDiff_pi.mpr
    intro i
    cases i using Fin.cases
    · exact contDiff_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) _ : Amb d →L[ℝ] ℝ).contDiff
  have hoff (s : RowOf X ⊕ Y) :
      ContDiff ℝ r (fun v : Y → Amb d => commonOffset (X := X) v s) := by
    cases s
    · exact contDiff_const
    · exact hl.comp (contDiff_apply _ _ _)
  apply contDiff_pi.mpr
  intro x
  unfold commonMean tangentMean
  exact (smooth_tang contDiff_const (ContDiff.sum fun y _ =>
    (smooth_tang contDiff_const (ContDiff.sum fun s _ => (hoff s).const_smul _)).const_smul _)).neg

theorem common_readout_smooth {r : ℕ∞} :
    ContDiff ℝ r (commonReadout (d := d) I) := by
  let E := ReadInput X Y d × ℝ
  let w (p : E) := commonLin p.1.2 + commonMean I p.1.1
  have hw : ContDiff ℝ r w := ((commonLin (X := X) (d := d)).contDiff.comp contDiff_fst.snd).add
    ((common_mean_joint_smooth I).comp contDiff_fst.fst)
  have h (x : X) : ContDiff ℝ r (fun p : E =>
      tang (scaledRef I p.1.1 p.2 x)
        (outBase (readTail (w p x)) p.2 - outBase (p.1.1 (I.parent x)) p.2)) := by
    apply smooth_tang ((ref_joint_smooth I x).comp (contDiff_snd.prodMk contDiff_fst.fst))
    apply ContDiff.sub
    · have hp : ContDiff ℝ r (fun p : E => (p.2,readTail (w p x))) :=
        contDiff_snd.prodMk (read_tail_smooth.comp ((contDiff_apply _ _ x).comp hw))
      exact out_base_joint_smooth.comp hp
    · exact out_base_joint_smooth.comp
        (contDiff_snd.prodMk ((contDiff_apply _ _ _).comp contDiff_fst.fst))
  exact hw.prodMk (contDiff_pi.mpr h)

theorem parent_readout_scale (p : ReadInput X Y d) (a : ℝ) (t : ℝ) :
    parentReadout I (a • p,t) = a • parentReadout I (p,a*t) := by
  have hw : parentLin I (a • p.1) t (a • p.2) + scaledMean I (a • p.1) t =
      a • (parentLin I p.1 (a*t) p.2 + scaledMean I p.1 (a*t)) := by
    rw [parent_lin_scale, map_smul,smul_add]
    congr 1
    exact funext (scaled_mean_scale I p.1 a t)
  unfold parentReadout
  simp only [Prod.smul_fst,Prod.smul_snd, hw,common_projection_scale]
  rfl

theorem common_readout_scale (p : ReadInput X Y d) (a : ℝ) (t : ℝ) :
    commonReadout I (a • p,t) = a • commonReadout I (p,a*t) := by
  have hF : commonOffset (X := X) (a • p.1) = a • commonOffset (X := X) p.1 := by
    funext s
    cases s <;> simp [commonOffset,lift_tail_smul]
  have hw : commonLin (X := X) (a • p.2) + commonMean I (a • p.1) =
      a • (commonLin p.2 + commonMean I p.1) := by
    unfold commonMean
    rw [hF,tangent_mean_scale,map_smul,smul_add]
  unfold commonReadout
  simp only [Prod.smul_fst,Prod.smul_snd, hw,parent_projection_scale]
  rfl

theorem readout_growth (r : ℕ) (v : Y → Amb d) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z, LiftFlatScore.JetAt r (fun t => parentReadout I ((v,z),t)) 0
      (B*(1+‖z‖)^(r+1)) ∧ LiftFlatScore.JetAt r (fun t => commonReadout I ((v,z),t)) 0
      (B*(1+‖z‖)^(r+1)) := by
  obtain ⟨A,hA,ha⟩ := coordinate_growth (parentReadout I) r 1
    (parent_readout_smooth I) (fun p a _ t => by simpa using parent_readout_scale I p a t)
  obtain ⟨B,hB,hb⟩ := coordinate_growth (commonReadout I) r 1
    (common_readout_smooth I) (fun p a _ t => by simpa using common_readout_scale I p a t)
  let M := max A B * (1+‖v‖)^(r+1)
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (hA.trans (le_max_left _ _))
    (one_le_pow₀ (by linarith [norm_nonneg v]))
  refine ⟨M,hM,fun z => ⟨(ha (v,z)).mono ?_,(hb (v,z)).mono ?_⟩⟩
  all_goals
    have he : 1+‖(v,z)‖ ≤ (1+‖v‖)*(1+‖z‖) := by
      rw [Prod.norm_def,add_max]
      apply max_le <;> nlinarith [norm_nonneg v, norm_nonneg z]
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖(v,z)‖) he (r+1)
    rw [mul_pow] at hp
    have hh : 0 ≤ max A B := zero_le_one.trans (hA.trans (le_max_left _ _))
    dsimp [M]
    rw [Nat.add_comm 1 r]
    first
    | exact (mul_le_mul_of_nonneg_right (le_max_left A B) (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hp hh).trans_eq (by ring))
    | exact (mul_le_mul_of_nonneg_right (le_max_right A B) (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hp hh).trans_eq (by ring))

end

end SigmaModel.DriftFoldedJets

