module

public import SigmaModel.Proofs.Exp.FarPrediction.LocalDomain
public import SigmaModel.Proofs.Exp.FarPrediction.RotationSeries
public import SigmaModel.Proofs.Lift.FlatKinetic.JetBounds
public import SigmaModel.Proofs.Exp.FarPrediction.SeriesJets
import SigmaModel.Proofs.Loc.Score.Contraction
import SigmaModel.Proofs.Obs.Fold.BlockSupport
import SigmaModel.Proofs.Lift.FlatScore.BlockMean
import SigmaModel.Proofs.Obs.TorusStep.ParentSpread

/-! A locally constant extension of the spin field in `FarPrediction` (L1378–L1395). -/

public section

namespace SigmaModel.FarPrediction

open ExpCentreMean ContinuousLinearMap
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (o : G')

/-- The extension retains a quarter-window of output blocks. -/
@[expose] def keepBlock (Y : G') : Prop :=
  PlaceWithin X.T (X.M / 4 : ℝ) (X.g.blockPlace (X.T'.lift o)) (X.g.blockPlace (X.T'.lift Y))

open Classical in
@[expose] noncomputable def localField {F : Type*} (f : G' → F) (Y : G') : F :=
  if keepBlock X o Y then f Y else f o

private theorem base_parent (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (Y : G') :
    X.T.blockOf X.g X.T' (X.T.blockBase X.g X.T' Y) = Y :=
  LiftFlatScore.blockOf_siteOf hg X.T X.T' hc Y ((ObsFold.mem_block hg 0).mpr hg.origin)

theorem local_field_chord (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hf : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M) (hu : 0 ≤ X.u') (Y : G') :
    ‖(localField X o (F := Sph n) s.V Y : Amb n) - s.V o‖ ≤ 32 * (1 + X.M) * X.u' := by
  classical
  by_cases hY : keepBlock X o Y
  · have hside : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
    let x := X.T.blockBase X.g X.T' o
    let y := X.T.blockBase X.g X.T' Y
    let r : ℝ := X.M / 4 + 2 * X.g.side
    have hx : PlaceWithin X.T X.g.side (X.T.sitePlace x) (X.g.blockPlace (X.T'.lift o)) :=
      site_base_within hg o
    have hy : PlaceWithin X.T X.g.side (X.T.sitePlace y) (X.g.blockPlace (X.T'.lift Y)) :=
      site_base_within hg Y
    have hxy : X.T.dist x y ≤ r := site_dist_of_within
      ((hx.trans (hY.trans hy.symm)).mono (by dsimp [r]; linarith))
    have hchord (e : EdgeOf G') (he : X.T.dist x (X.T.blockBase X.g X.T' e.1) ≤
        2 * r + 8 * X.g.side) : ‖X.T'.diff s.V e‖ ≤ 4 * X.u' := by
      have h₁ := hx.symm.trans (site_within he)
      have h₂ := h₁.trans (site_base_within (T := X.T) hg e.1)
      have h₃ := h₂.trans (coarse_base_within (T := X.T) hg e)
      exact coarse_chord_of_close X s o hg hc hgood hf (by linarith)
        (h₃.mono (by dsimp [r]; linarith))
    have h := ParentSpread.proof X.g G G' X.T X.T' n s.V x y r (4 * X.u')
      hg hc hxy hchord
    have he : ‖(s.V o : Amb n) - s.V Y‖ ≤ 4 * (1 + r / X.g.side) * (4 * X.u') := by
      simpa only [x, y, base_parent X hg hc] using h
    rw [localField, ite_eq_left hY, norm_sub_rev]
    refine he.trans ?_
    have hr : r / X.g.side ≤ X.M := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < X.g.side)]
      have hprod := mul_le_mul_of_nonneg_left hside (Nat.cast_nonneg (α := ℝ) X.M)
      dsimp [r]
      linarith
    have hle : 1 + r / X.g.side ≤ 2 * (1 + (X.M : ℝ)) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hle hu]
  · rw [localField, ite_eq_right hY, sub_self, norm_zero]
    positivity

theorem kept_graphDist (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {Y : G'} (hY : keepBlock X o Y) :
    (X.T'.graphDist Y o : ℝ) ≤ X.M := by
  have hside : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  have hd := centres_of_within hg hc hY.symm
  obtain ⟨z, hz, hn⟩ := ObsTorus.exists_shortest X.T' Y o
  have hp : X.T'.proj (X.T'.lift Y + z) = o := by rw [map_add, X.T'.proj_lift, hz]; abel
  have h := LocScore.graphDist_le_two_eucl X.T' (X.T'.lift Y) (X.T'.lift Y + z)
  rw [X.T'.proj_lift, hp, show X.T'.lift Y - (X.T'.lift Y + z) = -z by abel,
    ObsTorus.euclNorm_neg, hn] at h
  have hn' : 0 ≤ X.T'.dist Y o := by rw [← hn]; exact ObsTorus.euclNorm_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hside hn'
  linarith

/-- Every rotation direction on the extended field has a common bounded generator. -/
theorem local_field_rotation {m : ℕ} (A : Fin m → G' → Skew n) (v : Fin m → ℝ) :
    localField X o (rotateSpins A v s.V) = rotateSpins
      (fun j => localField X o (A j)) v (localField X o s.V) := by
  classical
  funext Y
  by_cases hY : keepBlock X o Y
  · simp only [localField, ite_eq_left hY, rotateSpins]
  · simp only [localField, ite_eq_right hY, rotateSpins]

theorem local_field_generator {m : ℕ} (A : Fin m → G' → Skew n)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (hu : 0 ≤ X.u')
    (hA : ∀ j Y v, ‖Matrix.toEuclideanLin (A j Y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      X.u' * (1 + (X.T'.graphDist Y o : ℝ)) ^ 8 * ‖v‖) :
    ∀ j Y v, ‖Matrix.toEuclideanLin (localField X o (F := Skew n) (A j) Y :
      Matrix (Fin n) (Fin n) ℝ) v‖ ≤ X.u' * (1 + (X.M : ℝ)) ^ 8 * ‖v‖ := by
  classical
  intro j Y v
  by_cases hY : keepBlock X o Y
  · rw [localField, ite_eq_left hY]
    have hdist := kept_graphDist X o hg hc hY
    exact (hA j Y v).trans (by gcongr)
  · rw [localField, ite_eq_right hY]
    have ho := LocScore.graphDist_le_two_eucl X.T' (X.T'.lift o) (X.T'.lift o)
    rw [X.T'.proj_lift, sub_self] at ho
    have hz : euclNorm 0 = 0 := by simp [euclNorm]
    rw [hz, mul_zero] at ho
    have hdist : (X.T'.graphDist o o : ℝ) ≤ X.M := ho.trans (by positivity)
    exact (hA j o v).trans (by gcongr)

open LiftFlatProof in
theorem local_spin_jets {m : ℕ} (A : Fin m → G' → Skew n)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hf : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M) (hu : 0 ≤ X.u')
    (hA : ∀ j Y v, ‖Matrix.toEuclideanLin (A j Y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      X.u' * (1 + (X.T'.graphDist Y o : ℝ)) ^ 8 * ‖v‖)
    {C : ℝ} (hC : 1 ≤ C) (hm : m ≤ 8)
    (hspin : ∀ (A : Fin m → G' → Skew n) (V : Config G' n) (i : G'),
      ContDiff ℝ 8 (fun z => (rotateSpins A z V i : Amb n)) ∧
      ∀ w : ℝ, 0 ≤ w →
        (∀ j v, ‖Matrix.toEuclideanLin (A j i : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ w * ‖v‖) →
        ∀ z (j : ℕ), j ≤ 8 →
          ‖iteratedFDeriv ℝ j (fun z => (rotateSpins A z V i : Amb n)) z‖ ≤ (C * m * w) ^ j)
    (hsmall : C * 8 * (X.u' * (1 + (X.M : ℝ)) ^ 8) ≤ 1) :
    let v := fun Y z => (localField X o (F := Sph n) (rotateSpins A z s.V) Y : Amb n)
    FieldJets v 1 1 ∧ FieldJets (fun Y z => v Y z - (rotateSpins A z s.V o : Amb n))
      2 (64 * C * (X.u' * (1 + (X.M : ℝ)) ^ 8)) := by
  let w := X.u' * (1 + (X.M : ℝ)) ^ 8
  let A' := fun j => localField X o (A j)
  let V' := localField X o s.V
  let v (Y : G') (z : Fin m → ℝ) := (rotateSpins A' z V' Y : Amb n)
  have hgen := local_field_generator X o A hg hc hu hA
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hmw : C * m * w ≤ 1 := by
    have hmc : (m : ℝ) ≤ 8 := by exact_mod_cast hm
    exact (by gcongr : C * m * w ≤ C * 8 * w).trans hsmall
  have hs (Y : G') : ContDiff ℝ 8 (v Y) := (hspin A' V' Y).1
  have hv (Y : G') (z : Fin m → ℝ) (j : ℕ) (hj : j ≤ 8) :
      ‖iteratedFDeriv ℝ j (v Y) z‖ ≤ (C * m * w) ^ j :=
    (hspin A' V' Y).2 w hw (fun i v => hgen i Y v) z j hj
  have hvb (Y : G') (z : Fin m → ℝ) : PointJets 8 z 1 (v Y) :=
    ⟨(hs Y).contDiffAt, fun j hj => (hv Y z j hj).trans
      (pow_le_one₀ (by positivity) hmw)⟩
  have ho : keepBlock X o o := by
    refine ⟨0, map_zero _, ?_⟩
    simp [euclNorm]
    positivity
  have hvo : v o = fun z => (rotateSpins A z s.V o : Amb n) := by
    funext z
    change (rotateSpins A' z V' o : Amb n) = _
    rw [show rotateSpins A' z V' = localField X o (rotateSpins A z s.V) from
      (local_field_rotation X s o A z).symm]
    simp [localField, ho]
  have heq (Y : G') (z : Fin m → ℝ) :
      v Y z = (localField X o (F := Sph n) (rotateSpins A z s.V) Y : Amb n) := by
    rw [local_field_rotation X s o A z]
  have hdiff (Y : G') : PointJets 8 (0 : Fin m → ℝ)
      (64 * C * w) (fun z => v Y z - v o z) := by
    refine ⟨(hs Y).contDiffAt.sub (hs o).contDiffAt, fun j hj => ?_⟩
    by_cases hj₀ : j = 0
    · subst j
      rw [norm_iteratedFDeriv_zero]
      have hzero (Y : G') : v Y 0 = (V' Y : Amb n) := by
        rw [show v Y 0 = (NormedSpace.exp (∑ j : Fin m, (0 : ℝ) •
          ObsJets.matrixEnd n (A' j Y))) (V' Y : Amb n) by
          simp only [v, ObsJets.rotateSpins_ambient, Pi.zero_apply]]
        have hz : (∑ j : Fin m, (0 : ℝ) • ObsJets.matrixEnd n (A' j Y)) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            ext1 v
            simp only [smul_apply, zero_smul, zero_apply]
        rw [hz, NormedSpace.exp_zero]
        rfl
      rw [hzero, hzero, show V' o = s.V o by simp [V', localField, ho]]
      refine (local_field_chord X s o hg hc hgood hf hM hu Y).trans ?_
      have hpow : 1 + (X.M : ℝ) ≤ (1 + (X.M : ℝ)) ^ 8 :=
        le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) X.M]) (by omega)
      dsimp [w]
      have hM' : 0 ≤ (X.M : ℝ) := Nat.cast_nonneg _
      calc
        _ ≤ 32 * (1 + (X.M : ℝ)) ^ 8 * X.u' := by gcongr
        _ = 32 * (X.u' * (1 + (X.M : ℝ)) ^ 8) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have hj' : (j : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hj
      change ‖iteratedFDeriv ℝ j (v Y - v o) 0‖ ≤ _
      rw [iteratedFDeriv_sub_apply ((hs Y).contDiffAt.of_le hj') ((hs o).contDiffAt.of_le hj')]
      have hpow : (C * m * w) ^ j ≤ C * m * w := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀
        rw [pow_succ]
        exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hmw)
      have hb (i : G') : ‖iteratedFDeriv ℝ j (v i) 0‖ ≤ C * m * w :=
        (hv i 0 j hj).trans hpow
      refine (norm_sub_le _ _).trans ((add_le_add (hb Y) (hb o)).trans ?_)
      have hmc : (m : ℝ) ≤ 8 := by exact_mod_cast hm
      have hmul := mul_le_mul_of_nonneg_right hmc (mul_nonneg (by linarith : 0 ≤ C) hw)
      nlinarith
  constructor
  · exact (show FieldJets v 1 1 from ⟨hvb, fun i => hvb i 0, zero_le_one⟩).congr heq
  · refine (show FieldJets (fun Y z => v Y z - v o z) 2 (64 * C * w) from
      ⟨fun Y z => by simpa only [one_add_one_eq_two] using (hvb Y z).sub (hvb o z),
        hdiff, by positivity⟩).congr ?_
    intro Y z
    rw [heq, hvo]

end SigmaModel.FarPrediction
