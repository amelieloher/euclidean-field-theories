module

public import SigmaModel.Proofs.Exp.WeightSplit.Factors
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-!
# Output masks in WeightSplit (L1258, L1501–L1505)

The quadratic extension agrees with the clipped branch on the
retained output bonds of a tested component without output marks.
-/

public section

namespace SigmaModel.ExpWeightSplit

open Bg.Polymer ExpMarginals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

private theorem norm_le_oneNorm (z : Lattice) :
    euclNorm z ≤ |(z 0 : ℝ)| + |(z 1 : ℝ)| := by
  rw [euclNorm, Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [sq_abs (z 0 : ℝ), sq_abs (z 1 : ℝ),
      mul_nonneg (abs_nonneg (z 0 : ℝ)) (abs_nonneg (z 1 : ℝ))]

private theorem base_le_mid (a b : Lattice) (i j : Fin 2) :
    euclNorm (b - a) ≤ bondDist (toPlane a, i) (toPlane b, j) + 1 := by
  refine (norm_le_oneNorm _).trans ?_
  have hcoord (k : Fin 2) :
      |(b k : ℝ) - a k| ≤
        |(a k : ℝ) - b k + ((if i = k then 1 else 0) -
          if j = k then 1 else 0) / 2| + 1 / 2 := by
    let d : ℝ := ((if i = k then 1 else 0) - if j = k then 1 else 0) / 2
    have hd : |d| ≤ 1 / 2 := by
      dsimp [d]
      split <;> split <;> norm_num
    rw [abs_sub_comm]
    calc
      _ = |((a k : ℝ) - b k + d) - d| := by ring_nf
      _ ≤ _ := (abs_sub _ _).trans (add_le_add le_rfl hd)
  change |((b 0 - a 0 : ℤ) : ℝ)| + |((b 1 - a 1 : ℤ) : ℝ)| ≤
    |((a 0 - b 0 : ℤ) : ℝ) + ((if i = 0 then 1 else 0) -
      if j = 0 then 1 else 0) / 2| +
    |((a 1 - b 1 : ℤ) : ℝ) + ((if i = 1 then 1 else 0) -
      if j = 1 then 1 else 0) / 2| + 1
  push_cast
  linarith [hcoord 0, hcoord 1]

private theorem extend_diff (T : Periods G') (V : Config G' n) (f : Bond 0) :
    bondDiff (T.extend V) f = T.diff V (T.proj (toLattice f.1), f.2) := by
  unfold bondDiff Periods.extend Periods.diff Periods.tip Periods.step Bond.tip
  rw [LocSiteSums.toLattice_add, LocSiteSums.toLattice_step, map_add]

private theorem planar_mask_one (T : Periods G') (V : Config G' n) {R u ρ : ℝ}
    (hR : 0 < R) (hu : 0 < u) (hs : R * Real.log (2 / u) ≤ ρ)
    (e : EdgeOf G') (hshort : ∀ f : Bond 0, bondDist (T.liftBond e) f ≤ ρ →
      ‖T.diff V (T.proj (toLattice f.1), f.2)‖ ≤ u) :
    T.mask R u V e = 1 := by
  classical
  unfold Periods.mask
  apply ite_eq_left
  intro f
  rw [extend_diff]
  by_cases hf : bondDist (T.liftBond e) f ≤ ρ
  · exact (hshort f hf).trans
      (le_mul_of_one_le_right hu.le (Real.one_le_exp
        (div_nonneg (by unfold bondDist; positivity) hR.le)))
  · have hd : Real.log (2 / u) ≤ bondDist (T.liftBond e) f / R :=
      (le_div_iff₀ hR).mpr (by linarith)
    calc
      _ ≤ 2 := by
        unfold Periods.diff
        exact (norm_sub_le _ _).trans (by norm_num)
      _ = u * Real.exp (Real.log (2 / u)) := by
        rw [Real.exp_log (by positivity), mul_div_cancel₀ _ hu.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd) hu.le

open Classical in
theorem wide_of_dist (hg : X.g.IsLawful) {P : Finset G'} {Y Z : G'} {t : ℝ}
    (hY : Y ∈ P) (hd : (X.g.side : ℝ) * X.T'.dist Y Z ≤ t * X.M) :
    Z ∈ wide X.g X.T' X.M t P := by
  obtain ⟨w, hw, hn⟩ := ObsTorus.exists_shortest X.T' Y Z
  have hs : (0 : ℝ) < X.g.side := by exact_mod_cast hg.side_pos
  have he : euclNorm w ≤ t * X.M / X.g.side + 3 := by
    rw [hn]
    have hd' : X.T'.dist Y Z ≤ t * X.M / X.g.side :=
      (le_div_iff₀ hs).mpr (by rwa [mul_comm])
    linarith
  refine Finset.mem_biUnion.mpr ⟨Y,hY,Finset.mem_image.mpr
    ⟨X.T'.lift Y + w, ?_, by rw [map_add,X.T'.proj_lift,hw]; abel⟩⟩
  refine Finset.mem_filter.mpr ⟨?_, by simpa only [add_sub_cancel_left] using he⟩
  rw [Finset.mem_Icc]
  constructor <;> intro k
  all_goals
    have hcoord := (ObsTorus.coord_abs_le w k).trans (he.trans (Nat.le_ceil _))
    rw [abs_le] at hcoord
    simp only [Pi.add_apply]
    first
    | exact_mod_cast (show (X.T'.lift Y k : ℝ) - ⌈t * X.M / X.g.side + 3⌉₊ ≤
        (X.T'.lift Y k : ℝ) + w k by linarith [hcoord.1])
    | exact_mod_cast (show (X.T'.lift Y k : ℝ) + w k ≤
        (X.T'.lift Y k : ℝ) + ⌈t * X.M / X.g.side + 3⌉₊ by linarith [hcoord.2])

open Classical in
/-- In a tested selection with no output mark, every internal output chord is short. -/
theorem short_internal {C : Finset (StepLabel G G')} {V : Config G' n}
    (hV : X.selections.test X.T' X.u' V C)
    (hm : ¬ hasOutput (StepOn.patternOf C)) {l : StepLabel G G'} (hl : l ∈ C)
    {e : EdgeOf G'} (he : e ∈ X.T'.bondsIn (X.supp l)) :
    ‖X.T'.diff V e‖ ≤ X.u' := by
  by_contra! hn
  have hgraph : e ∈ X.selections.graph X.T' C := Finset.mem_biUnion.mpr ⟨l, hl, he⟩
  obtain ⟨k, hk, hke⟩ := Finset.mem_biUnion.mp (hV.2 e hgraph hn)
  apply hm
  refine ⟨e, Finset.mem_biUnion.mpr ⟨k, hk, ?_⟩⟩
  change e ∈ k.outs at hke
  cases k <;> simp_all [StepLabel.outs, StepLabel.marks]

open Classical in
/-- Both output masks and clipping agree with the quadratic branch near a placement. -/
theorem mask_one_near_place (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) (hR : 0 < X.S.rStar) (hu : 0 < X.u')
    (hs : X.S.rStar * Real.log (2 / X.u') ≤ X.M / X.g.side)
    {C : Finset (StepLabel G G')} {V : Config G' n}
    (hV : X.selections.test X.T' X.u' V C)
    (hm : ¬ hasOutput (StepOn.patternOf C)) {l : StepLabel G G'} (hl : l ∈ C)
    {Y : G'} (hY : Y ∈ X.place l) {e : EdgeOf G'}
    (he : Close X.T (X.g.blockPlace (X.T'.lift Y)) (coarsePos X e) (10 * X.M)) :
    X.T'.mask X.S.rStar X.u' V e = 1 := by
  apply planar_mask_one X.T' V hR hu hs e
  intro f hf
  let p : EdgeOf G' := (X.T'.proj (toLattice f.1), f.2)
  have hside : (0 : ℝ) < X.g.side := by exact_mod_cast hg.side_pos
  have hf' : bondDist (X.T'.liftBond e) f =
      bondDist (toPlane (X.T'.lift e.1), e.2) (toPlane (toLattice f.1), f.2) := by
    rcases f with ⟨⟨a,b⟩,i⟩
    rfl
  have hdist := ObsTorus.dist_le X.T' (x := e.1) (y := p.1)
    (z := toLattice f.1 - X.T'.lift e.1) (by simp [p, X.T'.proj_lift])
  have hnorm := base_le_mid (X.T'.lift e.1) (toLattice f.1) e.2 f.2
  rw [← hf'] at hnorm
  have hbase := centre_dist hg hc (he.trans (coarse_base (T := X.T) hg e))
  have hmul := mul_le_mul_of_nonneg_left (hdist.trans hnorm) hside.le
  have hcut : (X.g.side : ℝ) * bondDist (X.T'.liftBond e) f ≤ X.M :=
    by simpa only [mul_comm] using (le_div_iff₀ hside).mp hf
  have htri := mul_le_mul_of_nonneg_left (ObsEnergy.dist_triangle X.T' Y e.1 p.1) hside.le
  rw [mul_add] at htri hmul
  have hbase' : (X.g.side : ℝ) * X.T'.dist Y p.1 ≤ 12 * X.M := by
    linarith
  have htipDist : X.T'.dist p.1 (X.T'.tip p) ≤ 1 := by
    exact (ObsTorus.dist_le X.T' (x := p.1) (y := X.T'.tip p)
      (z := unitStep p.2) (by simp [Periods.tip, Periods.step])).trans
      (by rw [ObsEnergy.unit_length])
  have ht := mul_le_mul_of_nonneg_left (ObsEnergy.dist_triangle X.T' Y p.1 (X.T'.tip p))
    hside.le
  rw [mul_add] at ht
  have htip' : (X.g.side : ℝ) * X.T'.dist Y (X.T'.tip p) ≤ 13 * X.M := by
    linarith [mul_le_mul_of_nonneg_left htipDist hside.le]
  have hsub : wide X.g X.T' X.M 13 (X.place l) ⊆ X.supp l := by
    unfold StepOn.supp
    apply wide_radius_mono X
    split <;> norm_num
  have h1 := hsub (wide_of_dist X hg hY (hbase'.trans (by
    linarith [Nat.cast_nonneg (α := ℝ) X.M] : 12 * (X.M : ℝ) ≤ 13 * X.M)))
  have h2 := hsub (wide_of_dist X hg hY htip')
  exact short_internal X hV hm hl (Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨h1, Finset.mem_univ _⟩, h2⟩)

end SigmaModel.ExpWeightSplit
