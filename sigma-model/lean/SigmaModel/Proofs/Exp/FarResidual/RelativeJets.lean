module

public import SigmaModel.Proofs.Exp.FarResidual.LocalField
public import SigmaModel.Proofs.Exp.FarResidual.MeanEstimate
import SigmaModel.Proofs.Exp.FarResidual.Radial
import SigmaModel.Proofs.Exp.CentreMean.Jets

/-!
# Jets of the local linear predictor (FarResidual, L1386–L1395)
-/

public section

namespace SigmaModel.FarResidual

open LiftFlatProof ExpCentreMean

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (s : StepState n G G')

private theorem point_of_rotation {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {B : ℝ} (h : RotationBound f B) :
    PointJets 8 0 B f :=
  ⟨h.1.contDiffAt.of_le (by simp), fun j hj => by simpa using h.2 j hj⟩

@[expose] noncomputable def predictorChange (o : G') {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : G' → E) (y : G) : E :=
  parentField X v y - ∑ Y ∈ readSet X o, X.ker.pred y Y • v Y

/-- A uniform bound for every component of the finite relative field. -/
theorem relative_jets {m : ℕ} (A : Fin m → G' → Skew n) (o : G')
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    (hw : 0 < X.u') (hsmall : 8 * X.u' ≤ 1) (hm : m ≤ 8)
    (hA : ∀ j Y v, ‖Matrix.toEuclideanLin (A j Y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖)
    (Y : G') :
    PointJets 8 0 (32 * (1 + (X.M : ℝ)) * X.u')
      (fun z => relativeField X o (rotateSpins A z s.V) Y) := by
  classical
  by_cases hY : Y ∈ readSet X o
  · simp only [relativeField, hY, ite_true]
    have h := point_of_rotation (rotatedSpin_diff A s.V Y o hw hsmall hm hA)
    exact h.weaken (by
      linarith [local_output_chord X s hg hc o Y hgood hfar hM hw.le
        (Finset.mem_filter.mp hY).2, mul_nonneg (Nat.cast_nonneg (α := ℝ) X.M) hw.le])
  · simp only [relativeField, hY, ite_false]
    exact (point_of_rotation (RotationBound.zero (E := Fin m → ℝ) (F := Amb n))).weaken
      (by positivity)

theorem predictorChange_jets {m : ℕ} (o : G') (v : G' → (Fin m → ℝ) → Amb n)
    {B P : ℝ} (hB : 0 ≤ B) (hv : ∀ Y, PointJets 8 0 B (v Y))
    (y : G) (hP : ∑ Y ∈ readSet X o, |X.ker.pred y Y| ≤ P) :
    PointJets 8 0 ((1 + P) * B) (fun z => predictorChange X o (fun Y => v Y z) y) := by
  have h := (hv (X.T.blockOf X.g X.T' y)).sub
    (point_weighted (readSet X o) (X.ker.pred y) v hB (fun Y _ _ => hv Y) hP)
  exact h.weaken (by ring_nf; exact le_rfl)

omit [AddCommGroup G] [AddCommGroup G'] in
private theorem squared_relative {m : ℕ} (A : Fin m → G' → Skew n) (a b e : G')
    {D : ℝ}
    (ha : PointJets 8 0 D (fun z => (rotateSpins A z s.V a : Amb n) - rotateSpins A z s.V e))
    (hb : PointJets 8 0 D (fun z => (rotateSpins A z s.V b : Amb n) - rotateSpins A z s.V e)) :
    PointJets 8 0 (256 * D ^ 2) (fun z => inner ℝ (rotateSpins A z s.V e : Amb n)
      ((rotateSpins A z s.V a : Amb n) - rotateSpins A z s.V b)) := by
  have h := ((point_inner hb hb).sub (point_inner ha ha)).smul (1 / 2)
  have he : (fun z => (1 / 2 : ℝ) •
      (inner ℝ ((rotateSpins A z s.V b : Amb n) - rotateSpins A z s.V e)
          ((rotateSpins A z s.V b : Amb n) - rotateSpins A z s.V e) -
        inner ℝ ((rotateSpins A z s.V a : Amb n) - rotateSpins A z s.V e)
          ((rotateSpins A z s.V a : Amb n) - rotateSpins A z s.V e))) =
      fun z => inner ℝ (rotateSpins A z s.V e : Amb n)
        ((rotateSpins A z s.V a : Amb n) - rotateSpins A z s.V b) := by
    funext z
    rw [radial_difference, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    change (1 / 2 : ℝ) * _ = _
    ring
  rw [he] at h
  exact h.weaken (by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring_nf; exact le_rfl)

theorem relative_radial_jets {m : ℕ} (A : Fin m → G' → Skew n) (o : G')
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    (hw : 0 < X.u') (hsmall : 8 * X.u' ≤ 1) (hm : m ≤ 8)
    (hA : ∀ j Y v, ‖Matrix.toEuclideanLin (A j Y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * ‖v‖)
    {x : G} (hx : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (X.T.sitePlace x) ≤ X.M / 5)
    (Y : G') :
    PointJets 8 0 (256 * (48 * (1 + (X.M : ℝ)) * X.u') ^ 2)
      (fun z => inner ℝ (X.parent (rotateSpins A z s.V) x : Amb n)
        (relativeField X o (rotateSpins A z s.V) Y)) := by
  classical
  by_cases hY : Y ∈ readSet X o
  · let e := X.T.blockOf X.g X.T' x
    have hx' := local_parent_chord X s hg hc o hgood hfar hM hw.le hx
    change ‖(s.V e : Amb n) - s.V o‖ ≤ _ at hx'
    have hy' := local_output_chord X s hg hc o Y hgood hfar hM hw.le (Finset.mem_filter.mp hY).2
    have hYe : ‖(s.V Y : Amb n) - s.V e‖ ≤ 32 * (1 + (X.M : ℝ)) * X.u' :=
      (norm_sub_le_norm_sub_add_norm_sub _ (s.V o : Amb n) _).trans (by
        rw [norm_sub_rev (s.V o : Amb n) (s.V e : Amb n)]
        linarith)
    have h₁ := (point_of_rotation (rotatedSpin_diff A s.V Y e hw hsmall hm hA)).weaken
      (show ‖(s.V Y : Amb n) - s.V e‖ + 16 * X.u' ≤ 48 * (1 + (X.M : ℝ)) * X.u' by
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) X.M) hw.le])
    have h₂ := (point_of_rotation (rotatedSpin_diff A s.V o e hw hsmall hm hA)).weaken
      (show ‖(s.V o : Amb n) - s.V e‖ + 16 * X.u' ≤ 48 * (1 + (X.M : ℝ)) * X.u' by
        rw [norm_sub_rev]
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) X.M) hw.le])
    simpa only [relativeField, hY, ite_true, StepOn.parent] using
      squared_relative s A Y o e h₁ h₂
  · simp only [relativeField, hY, ite_false, inner_zero_right]
    exact (point_of_rotation (RotationBound.zero (E := Fin m → ℝ) (F := ℝ))).weaken (by positivity)

end SigmaModel.FarResidual
