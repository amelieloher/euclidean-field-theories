module

public import SigmaModel.Proofs.Exp.Marginals.Rows
public import SigmaModel.Proofs.Exp.Marginals.Covariance

/-!
# RegionMarginals: equality of affine means
At L1505 only the rows through the local covariance windows contribute.
-/

public section

namespace SigmaModel.ExpMarginals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable (X : StepOn 𝕜 n G G')

private noncomputable def source (B : Finset G') (m : Finset (Mark G G'))
    (V : Config G' n) (q : Config G n) (y : G) : Amb n :=
  ∑ h ∈ X.rows B m, X.rowK h y • X.affine ⟨B,m,V,q⟩ h

private theorem source_eq (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (ha : X.O.avg = X.g.avg) {U S B : Finset G'} {x y : G}
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) (hB : S ⊆ B)
    (hU : wide X.g X.T' X.M 1 U ⊆ S) (hx : x ∈ X.sites U)
    (hy : X.T.dist x y ≤ X.range)
    (m : Finset (Mark G G')) (V : Config G' n) (q : Config G n)
    (hf : X.fixed B m = X.fixed S m) :
    source X B m V q y = source X S m V q y := by
  classical
  have hrow (h : RowOf G ⊕ G') (hn : X.rowK h y ≠ 0) :
      (h ∈ X.rows B m ↔ h ∈ X.rows S m) ∧
      X.affine ⟨B,m,V,q⟩ h = X.affine ⟨S,m,V,q⟩ h := by
    apply row_region_eq X hg hc hM hB hU hx _ m V q hf
    have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
    exact ((site_close X.T hy).trans (row_close X hg hc ha hn).symm).mono (by
      linarith [cut_le X,range_le X])
  unfold source
  calc
    _ = ∑ h ∈ X.rows S m, X.rowK h y • X.affine ⟨B,m,V,q⟩ h := by
      symm
      apply Finset.sum_subset (rows_mono X hB m)
      intro h hh hhs
      have hz : X.rowK h y = 0 := by
        by_contra hn
        exact hhs ((hrow h hn).1.mp hh)
      simp [hz]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      by_cases hz : X.rowK h y = 0
      · simp [hz]
      · rw [(hrow h hz).2]

private theorem mu_sum (B : Finset G') (m : Finset (Mark G G'))
    (V : Config G' n) (q : Config G n) {x : G} (hx : x ∈ X.free B m) :
    X.mu ⟨B,m,V,q⟩ x =
      -tang (X.parent V x : Amb n) (∑ y ∈ X.free B m,
        X.covK B m x y • tang (X.parent V y : Amb n) (source X B m V q y)) := by
  classical
  rw [StepOn.mu,dite_eq_left hx,tangentMean]
  simp only [StepOn.matC,StepOn.matD]
  congr 2
  rw [← Finset.sum_coe_sort (X.free B m)
    (fun y => X.covK B m x y • tang (X.parent V y : Amb n) (source X B m V q y))]
  apply Finset.sum_congr rfl
  intro y _
  unfold source
  rw [← Finset.sum_coe_sort (X.rows B m) (fun r => X.rowK r y • X.affine ⟨B,m,V,q⟩ r)]

theorem mu_local (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (ha : X.O.avg = X.g.avg) {U S B : Finset G'} {x : G}
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) (hB : S ⊆ B)
    (hU : wide X.g X.T' X.M 1 U ⊆ S) (hx : x ∈ X.sites U)
    (m : Finset (Mark G G')) (V : Config G' n) (q : Config G n)
    (hf : X.fixed B m = X.fixed S m) :
    X.mu ⟨B,m,V,q⟩ x = X.mu ⟨S,m,V,q⟩ x := by
  classical
  have hfree (z : G) (hz : X.T.dist x z ≤ 2 * X.range) :
      z ∈ X.free B m ↔ z ∈ X.free S m :=
    free_near X hg hc hM hB hU hx (by
      linarith [range_le X,Nat.cast_nonneg (α := ℝ) X.M]) m
  have hself : x ∈ X.free B m ↔ x ∈ X.free S m := hfree x (by
    have hd : X.T.dist x x ≤ 0 := by
      simpa [euclNorm] using ObsTorus.dist_le X.T (x := x) (y := x) (z := 0) (by simp)
    exact hd.trans (by positivity))
  by_cases hxB : x ∈ X.free B m
  · have hxS := hself.mp hxB
    let F (D : Finset G') (y : G) := X.covK D m x y •
      tang (X.parent V y : Amb n) (source X D m V q y)
    let W (D : Finset G') := (X.free D m).filter (fun y => X.T.dist x y ≤ X.range)
    have hW : W B = W S := by
      ext y
      simp only [W,Finset.mem_filter]
      by_cases hy : X.T.dist x y ≤ X.range
      · simp [hy,hfree y (by linarith [Nat.cast_nonneg (α := ℝ) X.range])]
      · simp [hy]
    have hsum (D : Finset G') :
        (∑ y ∈ X.free D m, F D y) = ∑ y ∈ W D, F D y := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro y hy hyn
      have hn : ¬ X.T.dist x y ≤ X.range := fun h => hyn (Finset.mem_filter.mpr ⟨hy,h⟩)
      simp [F,cov_far X D m hn]
    rw [mu_sum X B m V q hxB,mu_sum X S m V q hxS]
    change -tang (X.parent V x : Amb n) (∑ y ∈ X.free B m, F B y) =
      -tang (X.parent V x : Amb n) (∑ y ∈ X.free S m, F S y)
    rw [hsum B,hsum S]
    congr 2
    refine Finset.sum_congr hW fun y hy => ?_
    have hyd : X.T.dist x y ≤ X.range := (Finset.mem_filter.mp hy).2
    have he := cov_eq X m x y (fun z hz => hfree z (by
      rcases hz with hz | hz
      · rw [ObsEnergy.dist_symm X.T x z]
        linarith [Nat.cast_nonneg (α := ℝ) X.range]
      · rw [ObsEnergy.dist_symm X.T z y] at hz
        linarith [ObsEnergy.dist_triangle X.T x y z]))
    simp only [F,he,source_eq X hg hc ha hM hB hU hx hyd m V q hf]
  · have hxS : x ∉ X.free S m := fun h => hxB (hself.mpr h)
    simp [StepOn.mu,hxB,hxS]

end SigmaModel.ExpMarginals
