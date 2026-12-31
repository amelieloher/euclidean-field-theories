module

public import SigmaModel.Statements.Exp.Terms
public import SigmaModel.Proofs.Exp.MatrixTerms.Words
public import SigmaModel.Proofs.Exp.MatrixTerms.Grouping
public import SigmaModel.Proofs.Exp.MatrixTerms.Geometry
import SigmaModel.Proofs.Obs.TorusStep.SiteDist
import SigmaModel.Proofs.Obs.TorusStep.Distance
import SigmaModel.Proofs.Exp.CentreChords.AffineLocal

/-!
# Counting ordinary matrix walks (L1621–L1634)

The count is independent of the spins and marks. It includes all walks of the
specified length whose links lie in the precision range. The origin and visited
blocks determine the label uniquely.
-/

public section

namespace SigmaModel.ExpMatrixTerms

open Classical ObsLoads

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G')

@[expose] def WalkEligible {k : ℕ} (o : G') (P : Finset G') (v : Fin (k + 1) → G) : Prop :=
  X.T.blockOf X.g X.T' (v 0) = o ∧ visitedBlocks X v = P ∧
    ∀ i : Fin k, X.T.dist (v i.castSucc) (v i.succ) ≤ X.range

@[expose] noncomputable def walkCount (k : ℕ) (o : G') (P : Finset G') : ℝ :=
  ∑ v : Fin (k + 1) → X.sites P,
    if WalkEligible X o P (fun i => v i) then 1 else 0

theorem walkCount_nonneg (k : ℕ) (o : G') (P : Finset G') : 0 ≤ walkCount X k o P := by
  unfold walkCount
  exact Finset.sum_nonneg fun v _ => by split <;> norm_num

theorem walkCount_witness {k : ℕ} {o : G'} {P : Finset G'} (h : walkCount X k o P ≠ 0) :
    ∃ v : Fin (k + 1) → X.sites P, WalkEligible X o P (fun i => v i) := by
  by_contra! he
  apply h
  unfold walkCount
  exact Finset.sum_eq_zero fun v _ => ite_eq_right (he v)

theorem walkCount_geometry (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) (hM' : 0 < X.M')
    (hMM' : (X.M : ℝ) ≤ 2 * X.M') {k : ℕ} {o : G'} {P : Finset G'} (j : Fin 3)
    (h : walkCount X k o P ≠ 0) :
    let S := X.supp (.term (.mat j) o P 0)
    X.T'.Connected S ∧
      X.T'.load X.M' S ≤ (meshCost 100 + 100 + 1) * (k + 1) ∧
      ∀ y ∈ S, X.T'.graphDist o y ≤ 100 * X.M' * (k + 1) := by
  obtain ⟨v, ho, hP, hv⟩ := walkCount_witness X h
  have hgeom := support_geometry X hg hc hM hM' hMM' (fun i => v i) j hv
  simpa only [ho, hP] using hgeom

/-- The counting sum can be taken in any finite ambient set containing the label's sites. -/
theorem walkCount_superset (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (k : ℕ) (o : G') (P : Finset G') (S : Finset G) (hS : X.sites P ⊆ S) :
    walkCount X k o P =
      ∑ v : Fin (k + 1) → S, if WalkEligible X o P (fun i => v i) then 1 else 0 := by
  classical
  let f : (Fin (k + 1) → S) → ℝ := fun v =>
    if WalkEligible X o P (fun i => v i) then 1 else 0
  let e : (X.sites P : Type) ≃ {x : S // (x : G) ∈ X.sites P} :=
    { toFun := fun x => ⟨⟨x, hS x.property⟩, x.property⟩
      invFun := fun x => ⟨x.val, x.property⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext (Subtype.ext rfl) }
  unfold walkCount
  calc
    _ = ∑ v : Fin (k + 1) → {x : S // (x : G) ∈ X.sites P}, f (fun i => v i) := by
      exact Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ (fun _ => rfl)
    _ = ∑ v : {v : Fin (k + 1) → S // ∀ i, (v i : G) ∈ X.sites P}, f v := by
      exact Fintype.sum_equiv Equiv.subtypePiEquivPi.symm _ _ (fun _ => rfl)
    _ = ∑ v ∈ Finset.univ.filter (fun v => ∀ i, (v i : G) ∈ X.sites P), f v := by
      symm
      exact Finset.sum_subtype _ (by simp) f
    _ = ∑ v : Fin (k + 1) → S,
        if ∀ i, (v i : G) ∈ X.sites P then f v else 0 := Finset.sum_filter _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases he : WalkEligible X o P (fun i => v i)
      · have hm (i : Fin (k + 1)) : (v i : G) ∈ X.sites P := by
          apply (CentreChords.mem_sites_iff X hg hc P (v i : G)).mpr
          rw [← he.2.1]
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        simp [f, he, hm]
      · simp [f, he]

/-- A walk belongs to at most one label in a finite site sum. -/
theorem counts_le (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (k : ℕ) (Y : Finset (G' × Finset G')) (E : Finset G)
    (hE : ∀ p ∈ Y, X.sites p.2 ⊆ E) (O : Finset E)
    (ho : ∀ p ∈ Y, ∀ v : Fin (k + 1) → E,
      WalkEligible X p.1 p.2 (fun i => v i) → v 0 ∈ O) :
    (∑ p ∈ Y, walkCount X k p.1 p.2) ≤
      ∑ v : Fin (k + 1) → E,
        if v 0 ∈ O ∧ ∀ i : Fin k, X.T.dist (v i.castSucc) (v i.succ) ≤ X.range
        then 1 else 0 := by
  classical
  calc
    _ = ∑ p ∈ Y, ∑ v : Fin (k + 1) → E,
        if WalkEligible X p.1 p.2 (fun i => v i) then (1 : ℝ) else 0 := by
      exact Finset.sum_congr rfl fun p hp => walkCount_superset X hg hc k p.1 p.2 E (hE p hp)
    _ = ∑ v : Fin (k + 1) → E, ∑ p ∈ Y,
        if WalkEligible X p.1 p.2 (fun i => v i) then (1 : ℝ) else 0 := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro v _
      let a := (X.T.blockOf X.g X.T' (v 0), visitedBlocks X (fun i => v i))
      let b : ℝ :=
        if v 0 ∈ O ∧ ∀ i : Fin k, X.T.dist (v i.castSucc) (v i.succ) ≤ X.range
        then 1 else 0
      have hb : 0 ≤ b := by dsimp [b]; split <;> norm_num
      calc
        _ ≤ ∑ p ∈ Y, if p = a then b else 0 := by
          apply Finset.sum_le_sum
          intro p hp
          by_cases he : WalkEligible X p.1 p.2 (fun i => v i)
          · obtain ⟨h₁, h₂, h₃⟩ := he
            have ha : p = a := Prod.ext h₁.symm h₂.symm
            have hmem := ho p hp v ⟨h₁, h₂, h₃⟩
            simp [WalkEligible, h₁, h₂, h₃, hmem, ha, b]
          · rw [ite_eq_right he]
            split <;> positivity
        _ ≤ b := by
          rw [Finset.sum_ite_eq']
          split <;> linarith

private theorem row_count {D : ℝ} (hd : IsSiteDist X.T.dist D) (E : Finset G)
    (x : E) (r : ℝ) (hr : 0 ≤ r) :
    (∑ y : E, if X.T.dist x y ≤ r then (1 : ℝ) else 0) ≤ D * (1 + r) ^ 2 := by
  rw [Finset.sum_coe_sort E (fun y : G => if X.T.dist x y ≤ r then (1 : ℝ) else 0),
    ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  apply hd.growth x r _ hr
  intro y hy
  rw [hd.symm]
  exact (Finset.mem_filter.mp hy).2

private theorem origin_count {D : ℝ} (hd : IsSiteDist X.T'.dist D)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (E : Finset G) (y : G') (R : ℕ) :
    ((Finset.univ.filter (fun x : E => X.T'.graphDist
      (X.T.blockOf X.g X.T' x) y ≤ R)).card : ℝ) ≤
      D * (1 + (R : ℝ)) ^ 2 * X.g.block.card := by
  let O := Finset.univ.filter (fun x : E => X.T'.graphDist (X.T.blockOf X.g X.T' x) y ≤ R)
  let B := (E.image (X.T.blockOf X.g X.T')).filter fun z => X.T'.graphDist z y ≤ R
  have hO : O.card ≤ (X.sites B).card := by
    apply Finset.card_le_card_of_injOn (fun x : E => (x : G))
    · intro x hx
      apply (CentreChords.mem_sites_iff X hg hc B x).mpr
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, x.property, rfl⟩,
        (Finset.mem_filter.mp hx).2⟩
    · exact fun x _ z _ h => Subtype.ext h
  have hS : (X.sites B).card ≤ B.card * X.g.block.card :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun _ _ => Finset.card_image_le)
  have hB : (B.card : ℝ) ≤ D * (1 + (R : ℝ)) ^ 2 := by
    apply hd.growth y R B (Nat.cast_nonneg _)
    intro z hz
    obtain ⟨v, hv, hn⟩ := graphDist_witness X.T' z y
    have hdist := ObsTorus.dist_le X.T' hv
    exact hdist.trans ((euclNorm_le_stepNorm v).trans
      (by rw [hn]; exact_mod_cast (Finset.mem_filter.mp hz).2))
  calc
    _ ≤ (B.card : ℝ) * X.g.block.card := by exact_mod_cast hO.trans hS
    _ ≤ _ := mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _)

/-- The common unweighted site count is polynomial in the number of links, times a geometric
factor accounting for the choices at every link. -/
theorem site_count {D : ℝ} (hD : 0 ≤ D) (hd : IsSiteDist X.T.dist D)
    (hd' : IsSiteDist X.T'.dist D) (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) (hM' : 0 < X.M')
    (hMM' : (X.M : ℝ) ≤ 2 * X.M') (k : ℕ) (j : Fin 3) (y : G')
    (Y : Finset (G' × Finset G'))
    (hY : ∀ p ∈ Y, y ∈ X.supp (.term (.mat j) p.1 p.2 0)) :
    (∑ p ∈ Y, walkCount X k p.1 p.2) ≤
      D * (1 + (100 * X.M' * (k + 1) : ℕ)) ^ 2 * X.g.block.card *
        (D * (1 + (X.M : ℝ)) ^ 2) ^ k := by
  classical
  let E := Y.biUnion fun p => X.sites p.2
  let R := 100 * X.M' * (k + 1)
  let O : Finset E := Finset.univ.filter
    fun x => X.T'.graphDist (X.T.blockOf X.g X.T' x) y ≤ R
  let q := D * (1 + (X.M : ℝ)) ^ 2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hE (p : G' × Finset G') (hp : p ∈ Y) : X.sites p.2 ⊆ E :=
    fun x hx => Finset.mem_biUnion.mpr ⟨p, hp, hx⟩
  have ho (p : G' × Finset G') (hp : p ∈ Y) (v : Fin (k + 1) → E)
      (hv : WalkEligible X p.1 p.2 (fun i => v i)) : v 0 ∈ O := by
    have h := support_geometry X hg hc hM hM' hMM' (fun i => v i) j hv.2.2
    dsimp only at h
    rw [hv.1, hv.2.1] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hv.1]; exact h.2.2 y (hY p hp)⟩
  have hrows (x : E) :
      (∑ z : E, if X.T.dist x z ≤ X.range then (1 : ℝ) else 0) ≤ q := by
    refine (row_count X hd E x X.range (Nat.cast_nonneg _)).trans ?_
    dsimp [q]
    have hr : (X.range : ℝ) ≤ X.M := by exact_mod_cast Nat.div_le_self X.M (10 ^ 5)
    gcongr
  calc
    _ ≤ ∑ v : Fin (k + 1) → E,
        if v 0 ∈ O ∧ ∀ i : Fin k, X.T.dist (v i.castSucc) (v i.succ) ≤ X.range
        then 1 else 0 := counts_le X hg hc k Y E hE O ho
    _ ≤ (O.card : ℝ) * q ^ k :=
      count_walks k (fun x z : E => X.T.dist x z ≤ X.range) O q hq hrows
    _ ≤ _ := mul_le_mul_of_nonneg_right (origin_count X hd' hg hc E y R) (pow_nonneg hq _)

/-- The load weight adds just one fixed exponential factor per path vertex. -/
theorem weighted_site_count {D : ℝ} (hD : 0 ≤ D) (hd : IsSiteDist X.T.dist D)
    (hd' : IsSiteDist X.T'.dist D) (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 100 * (X.g.side : ℝ) ≤ X.M) (hM' : 0 < X.M')
    (hMM' : (X.M : ℝ) ≤ 2 * X.M') (k : ℕ) (j : Fin 3) (y : G') (t : ℝ) (ht : 0 ≤ t)
    (Y : Finset (G' × Finset G'))
    (hY : ∀ p ∈ Y, y ∈ X.supp (.term (.mat j) p.1 p.2 0)) :
    (∑ p ∈ Y, Real.exp (t * X.T'.load X.M' (X.supp (.term (.mat j) p.1 p.2 0))) *
      walkCount X k p.1 p.2) ≤
      Real.exp (t * (meshCost 100 + 100 + 1 : ℕ) * (k + 1)) *
        (D * (1 + (100 * X.M' * (k + 1) : ℕ)) ^ 2 * X.g.block.card *
          (D * (1 + (X.M : ℝ)) ^ 2) ^ k) := by
  let a := Real.exp (t * (meshCost 100 + 100 + 1 : ℕ) * (k + 1))
  have ha : 0 ≤ a := (Real.exp_pos _).le
  calc
    _ ≤ ∑ p ∈ Y, a * walkCount X k p.1 p.2 := by
      apply Finset.sum_le_sum
      intro p hp
      by_cases hz : walkCount X k p.1 p.2 = 0
      · simp [hz]
      · apply mul_le_mul_of_nonneg_right _ (walkCount_nonneg X k p.1 p.2)
        apply Real.exp_le_exp.mpr
        have hload := (walkCount_geometry X hg hc hM hM' hMM' j hz).2.1
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ ht
        exact_mod_cast hload
    _ = a * ∑ p ∈ Y, walkCount X k p.1 p.2 := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (site_count X hD hd hd' hg hc hM hM' hMM' k j y Y hY) ha

end SigmaModel.ExpMatrixTerms
