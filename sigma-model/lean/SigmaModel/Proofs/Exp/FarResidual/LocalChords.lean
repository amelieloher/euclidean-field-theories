module

public import SigmaModel.Proofs.Exp.FarResidual.LocalGeometry
import SigmaModel.Proofs.Obs.TorusStep.ParentSpread
import SigmaModel.Proofs.Obs.TorusStep.Distance
import SigmaModel.Proofs.Obs.Grid.Geometry
import SigmaModel.Proofs.Lift.FlatScore.BlockMean

/-!
# Local chords for FarResidual (L1345–L1350 and L1395)

All parent spins read by a far row and its windows belong to the same short-chord region.
-/

public section

namespace SigmaModel.FarResidual

open ObsTorus

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (s : StepState n G G')

theorem site_dist_le_place (x y : G) :
    X.T.dist x y ≤ X.T.placeDist (X.T.sitePlace x) (X.T.sitePlace y) := by
  obtain ⟨p, hp, he⟩ := place_attained X.T (X.T.sitePlace x) (X.T.sitePlace y)
  let z := X.T.lift y - X.T.lift x - p
  have hz : X.T.proj z = y - x := by simp [z, X.T.proj_lift, hp]
  have he' : X.T.sitePlace x - X.T.sitePlace y + 2 • p = 2 • -z := by
    unfold Periods.sitePlace
    rw [← nsmul_sub, ← nsmul_add]
    congr 1
    dsimp [z]
    abel
  rw [he, he', norm_double, euclNorm_neg]
  exact (ObsTorus.dist_le X.T hz).trans_eq (by ring)

private theorem base_parent (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (o : G') :
    X.T.blockOf X.g X.T' (X.T.siteOf X.g X.T' o 0) = o :=
  LiftFlatScore.blockOf_siteOf hg X.T X.T' hc o
    ((ObsGrid.mem_block_iff_index hg 0).mpr hg.origin)

theorem output_chord_of_close (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (o : G')
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    (f : EdgeOf G')
    (hf : X.T.placeDist (X.g.blockPlace (X.T'.lift o))
        (X.g.blockPlace (X.T'.lift f.1)) ≤ 3 * (X.M : ℝ) / 4) :
    ‖X.T'.diff s.V f‖ ≤ 4 * X.u' := by
  classical
  let a := X.g.coarsePlace (X.T'.lift f.1, f.2)
  have ha := (place_triangle X.T (X.g.blockPlace (X.T'.lift o))
    (X.g.blockPlace (X.T'.lift f.1)) a)
  have hb := coarse_base_le hg X.T X.T' f
  rw [place_symm] at hb
  have htip := (place_triangle X.T (X.g.blockPlace (X.T'.lift o)) a
    (X.g.blockPlace (X.T'.lift (X.T'.tip f))))
  have htip' := coarse_tip_le hg hc f
  have hs : (0 : ℝ) ≤ X.g.side := Nat.cast_nonneg _
  have hf' : f.1 ∈ wide X.g X.T' X.M 1 {o} := mem_wide hg hc (hf.trans (by linarith))
  have ht' : X.T'.tip f ∈ wide X.g X.T' X.M 1 {o} := mem_wide hg hc (by linarith)
  have hbond : f ∈ X.T'.bondsIn (wide X.g X.T' X.M 1 {o}) := by
    simp [Periods.bondsIn, hf', ht']
  have hmark : Sum.inr (Sum.inr f) ∉ s.m := by
    intro h
    exact hfar ⟨_, h, by change X.T.placeDist _ a ≤ _; linarith⟩
  exact (hgood f hbond hmark).le

theorem local_parent_chord (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (o : G')
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M) (hu : 0 ≤ X.u')
    {x : G}
    (hx : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (X.T.sitePlace x) ≤ X.M / 5) :
    ‖(X.parent s.V x : Amb n) - s.V o‖ ≤ 16 * (1 + (X.M : ℝ)) * X.u' := by
  let a := X.T.siteOf X.g X.T' o 0
  have hap := site_parent_place hg hc a
  rw [base_parent X hg hc o] at hap
  have hs : (0 : ℝ) ≤ X.g.side := Nat.cast_nonneg _
  have hdist : X.T.dist a x ≤ (X.M : ℝ) / 4 :=
    (site_dist_le_place X a x).trans ((place_triangle X.T _ (X.g.blockPlace (X.T'.lift o)) _).trans
      (by linarith))
  have hchord (f : EdgeOf G') (hf : X.T.dist a (X.T.blockBase X.g X.T' f.1) ≤
      2 * ((X.M : ℝ) / 4) + 8 * X.g.side) : ‖X.T'.diff s.V f‖ ≤ 4 * X.u' := by
    apply output_chord_of_close X s hg hc o hgood hfar hM f
    let b := X.T.siteOf X.g X.T' f.1 0
    have hb := site_parent_place hg hc b
    rw [base_parent X hg hc f.1] at hb
    have hab := (site_place_le_dist X a b)
    have hsa := (place_triangle X.T (X.g.blockPlace (X.T'.lift o)) (X.T.sitePlace a)
      (X.T.sitePlace b))
    have hsb := (place_triangle X.T (X.g.blockPlace (X.T'.lift o)) (X.T.sitePlace b)
      (X.g.blockPlace (X.T'.lift f.1)))
    rw [place_symm] at hap
    change X.T.dist a b ≤ _ at hf
    linarith
  have h := ParentSpread.proof X.g G G' X.T X.T' n s.V a x ((X.M : ℝ) / 4)
    (4 * X.u') hg hc hdist hchord
  rw [base_parent X hg hc o, norm_sub_rev] at h
  refine h.trans ?_
  have hs' : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  have hd : (X.M : ℝ) / 4 / X.g.side ≤ X.M :=
    (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ X.M / 4) zero_lt_one hs').trans
      (by simp; linarith [Nat.cast_nonneg (α := ℝ) X.M])
  nlinarith [mul_le_mul_of_nonneg_right hd hu]

theorem local_output_chord (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (o Y : G')
    (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M) (hu : 0 ≤ X.u')
    (hY : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (X.g.blockPlace (X.T'.lift Y)) ≤
      (X.M : ℝ) / 6) :
    ‖(s.V Y : Amb n) - s.V o‖ ≤ 16 * (1 + (X.M : ℝ)) * X.u' := by
  let y := X.T.siteOf X.g X.T' Y 0
  have hp := site_parent_place hg hc y
  rw [base_parent X hg hc Y, place_symm] at hp
  have h := local_parent_chord X s hg hc o hgood hfar hM hu (x := y)
    ((place_triangle X.T _ (X.g.blockPlace (X.T'.lift Y)) _).trans
      (by linarith [Nat.cast_nonneg (α := ℝ) X.g.side]))
  change ‖(s.V (X.T.blockOf X.g X.T' y) : Amb n) - s.V o‖ ≤ _ at h
  rw [base_parent X hg hc Y] at h
  exact h

end SigmaModel.FarResidual
