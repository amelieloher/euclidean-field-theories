module

public import SigmaModel.Proofs.Exp.BondTerms.PlaceGeometry
public import SigmaModel.Proofs.Obs.TorusStep.ParentSpread

/-!
# Unmarked neighbourhood and parent spread of an unassigned bond (L1412–L1416)
For BondTermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open ObsTorus
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (s : StepState n G G') (f : X.T'.bondsIn s.B)

@[expose] def liftBond : EdgeOf Lattice := (X.T'.lift f.val.1, f.val.2)

theorem liftBond_proj : projEdge X (liftBond X s f) = f.val := by
  simp [liftBond, projEdge, X.T'.proj_lift]

theorem near_tiny {a x : Lattice} {k : ℕ} (hn : NearBase X a k x) (hk : k ≤ 3)
    (hM : 1000 * (X.g.side : ℝ) ≤ X.M) :
    euclNorm (x - X.g.mat *ᵥ a) ≤ (X.M : ℝ) / 50 := by
  have hh := hn.mono X hk
  unfold NearBase hop at hh
  push_cast at hh
  have hs : 1000 * (cutRange X.M : ℝ) ≤ X.M := by
    have h : 1000 * cutRange X.M ≤ X.M := by unfold cutRange; norm_num; omega
    exact_mod_cast h
  linarith

variable (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
  (hM : 1000 * (X.g.side : ℝ) ≤ X.M) {a : Lattice} {o : G'}
  (ha : X.T'.proj a = o) (hf : NearBase X a 0 (X.g.mat *ᵥ (liftBond X s f).1))
  (hfar : ¬ X.Near s.m 5 (X.g.coarsePlace (liftBond X s f)))

include hg hc hM ha hf hfar in
theorem output_chord (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o})) (e : EdgeOf Lattice)
    (he : euclNorm (X.g.mat *ᵥ e.1 - X.g.mat *ᵥ a) ≤ X.M) :
    ‖X.T'.diff s.V (projEdge X e)‖ ≤ 4 * X.u' := by
  have hm := coarseEdge_mem X.T' hg ha e he _ Finset.Subset.rfl
  apply (hgood (projEdge X e) hm ?_).le
  intro hmark
  apply hfar
  refine ⟨Sum.inr (Sum.inr (projEdge X e)), hmark, ?_⟩
  have hdist := coarse_place_project_le X.T X.T' hc (liftBond X s f) e
  simp only [liftBond, X.T'.proj_lift] at hdist
  change X.T.placeDist (X.g.coarsePlace (liftBond X s f))
    (X.g.coarsePlace (X.T'.lift (X.T'.proj e.1), e.2)) ≤ 5 * (X.M : ℝ)
  apply hdist.trans
  have hbound := coarse_place_upper hg (liftBond X s f) e
  have htriangle := norm_sub_triangle (X.g.mat *ᵥ (liftBond X s f).1)
    (X.g.mat *ᵥ a) (X.g.mat *ᵥ e.1)
  rw [← neg_sub (X.g.mat *ᵥ e.1) (X.g.mat *ᵥ a), euclNorm_neg] at htriangle
  unfold NearBase at hf
  simp at hf
  simp only [liftBond] at hbound htriangle hf
  linarith [Nat.cast_nonneg (α := ℝ) X.g.side]

private theorem plane_coarse (g : StepGrid) :
    Periods.IsCoarse g Periods.plane Periods.plane := by
  intro x
  constructor
  · intro hx
    change x = 0 at hx
    subst x
    exact ⟨0, rfl, by simp⟩
  · rintro ⟨Y, hY, rfl⟩
    change Y = 0 at hY
    subst Y
    simp [Periods.plane]

private theorem plane_dist (x y : Lattice) : Periods.plane.dist x y = euclNorm (y - x) := by
  obtain ⟨z, hz, h⟩ := exists_shortest Periods.plane x y
  change z = y - x at hz
  simpa [hz] using h.symm

include hg hc hM ha hf hfar in
theorem parent_chord (hgood : X.IsGood s (wide X.g X.T' X.M 1 {o}))
    (hu : 0 ≤ X.u') (hu' : X.u' ≤ 2 * X.u) (Y : Lattice) {k : ℕ}
    (hnear : NearBase X a k (X.g.mat *ᵥ Y)) (hk : k ≤ 3) :
    ‖(s.V (X.T'.proj Y) : Amb n) - s.V o‖ ≤ 32 * (1 + X.M) * X.u := by
  have hdist := near_tiny X hnear hk hM
  let V : Config Lattice n := s.V ∘ X.T'.proj
  let r : ℝ := (X.M : ℝ) / 20
  have hxy : Periods.plane.dist (X.g.mat *ᵥ a) (X.g.mat *ᵥ Y) ≤ r := by
    rw [plane_dist]
    dsimp [r]
    linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have h := ParentSpread.proof X.g Lattice Lattice Periods.plane Periods.plane n V
    (X.g.mat *ᵥ a) (X.g.mat *ᵥ Y) r (4 * X.u') hg (plane_coarse X.g) hxy (fun e he => by
      change Periods.plane.dist (X.g.mat *ᵥ a) (X.g.mat *ᵥ e.1 + 0) ≤ _ at he
      rw [add_zero, plane_dist] at he
      have hb : euclNorm (X.g.mat *ᵥ e.1 - X.g.mat *ᵥ a) ≤ X.M := by
        dsimp [r] at he
        linarith
      simpa [Periods.diff, Periods.tip, Periods.step, Periods.plane, V, projEdge, map_add]
        using output_chord X s f hg hc hM ha hf hfar hgood e hb)
  have index_base (Z : Lattice) : X.g.index (X.g.mat *ᵥ Z) = Z := by
    simpa [hg.origin] using hg.index_add 0 Z
  change ‖(V (X.g.index (X.g.mat *ᵥ a)) : Amb n) -
    V (X.g.index (X.g.mat *ᵥ Y))‖ ≤ _ at h
  rw [index_base, index_base] at h
  dsimp [V] at h
  rw [ha, norm_sub_rev] at h
  have hl : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  have hr : r / X.g.side ≤ X.M := by
    dsimp [r]
    have h₁ := div_le_self (show 0 ≤ (X.M : ℝ) / 20 by positivity) hl
    linarith
  have hu₀ : 0 ≤ X.u := by linarith
  calc
    _ ≤ 4 * (1 + r / X.g.side) * (4 * X.u') := h
    _ ≤ 4 * (1 + (X.M : ℝ)) * (4 * (2 * X.u)) := by gcongr
    _ = _ := by ring

include hg hc hM ha hf hfar in
theorem fine_free (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B) (x : Lattice) {k : ℕ}
    (hx : NearBase X a k x) (hk : k ≤ 3) :
    X.T.proj x ∈ X.free s.B s.m ∧ X.T.blockOf X.g X.T' (X.T.proj x) ∈
      wide X.g X.T' X.M 1 {o} := by
  have hx' : euclNorm (x - X.g.mat *ᵥ a) ≤ X.M := by
    linarith [near_le X hx hk hg hM]
  have hp := parent_mem X.T' hg ha hx'
  have hm := site_mem_of_parent X.T X.T' hg hc x s.B (hB hp)
  refine ⟨?_, by rw [parent_project X.T X.T' hg hc]; exact hp⟩
  classical
  unfold StepOn.free
  refine Finset.mem_filter.mpr ⟨hm, ?_⟩
  intro hnear
  obtain ⟨m, hm, hmd⟩ := hnear
  apply hfar
  refine ⟨m, hm, ?_⟩
  have hdist := coarse_site_project_le X.T X.T' hc (liftBond X s f) x
  simp only [liftBond, X.T'.proj_lift] at hdist
  have hbd := coarse_site_upper hg (liftBond X s f) x
  have htri := norm_sub_triangle (X.g.mat *ᵥ (liftBond X s f).1) (X.g.mat *ᵥ a) x
  rw [← neg_sub x (X.g.mat *ᵥ a), euclNorm_neg] at htri
  unfold NearBase at hf
  simp at hf
  simp only [liftBond] at hbd htri hf
  have hd : X.T.placeDist (X.g.coarsePlace (liftBond X s f)) (X.T.sitePlace (X.T.proj x)) ≤
      2 * (X.M : ℝ) := hdist.trans (by linarith [Nat.cast_nonneg (α := ℝ) X.g.side])
  have ht := place_triangle X.T (X.g.coarsePlace (liftBond X s f))
    (X.T.sitePlace (X.T.proj x)) (markPlace X.g X.T X.T' m)
  change X.T.placeDist (X.T.sitePlace (X.T.proj x)) (markPlace X.g X.T X.T' m) ≤
    3 * (X.M : ℝ) at hmd
  change X.T.placeDist (X.g.coarsePlace (liftBond X s f)) (markPlace X.g X.T X.T' m) ≤
    5 * (X.M : ℝ)
  linarith

end SigmaModel.BondTerms
