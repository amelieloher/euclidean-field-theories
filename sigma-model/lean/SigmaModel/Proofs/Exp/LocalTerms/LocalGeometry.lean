module

public import SigmaModel.Proofs.Exp.LocalTerms.Supports
public import SigmaModel.Proofs.Exp.CentreMean.Geometry
public import SigmaModel.Proofs.Exp.LargeStep.IncidentGeometry

/-! # Geometry of the local rows (L1235, L1342–L1355, L1592–L1596). -/

public section

namespace SigmaModel.ExpLocalTerms

open scoped Matrix Classical
open ExpCentreMean

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (s : StepState n G G')

theorem wide_mono {a b : ℝ} (hab : a ≤ b) {P Q : Finset G'} (hPQ : P ⊆ Q) :
    wide X.g X.T' X.M a P ⊆ wide X.g X.T' X.M b Q := by
  intro y hy
  obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_biUnion.mpr ⟨x, hPQ hx, Finset.mem_image.mpr ⟨z,
    (mem_ball_iff _ _ _).mpr (((mem_ball_iff _ _ _).mp hz).trans (by gcongr)), rfl⟩⟩

theorem centres_wide (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') {a : ℝ} {o y : G'}
    (hy : y ∈ wide X.g X.T' X.M a {o}) :
    PlaceWithin X.T (a * X.M + 3 * X.g.side)
      (X.g.blockPlace (X.T'.lift y)) (X.g.blockPlace (X.T'.lift o)) := by
  obtain ⟨v, hv, hy⟩ := Finset.mem_biUnion.mp hy
  have he : v = o := Finset.mem_singleton.mp hv
  subst v
  obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hy
  have hp : X.T'.proj (z - X.T'.lift y) = 0 := by simp [hzy, X.T'.proj_lift]
  have hper := (hc _).mpr ⟨_, hp, rfl⟩
  refine ⟨X.g.mat *ᵥ (z - X.T'.lift y), hper, ?_⟩
  have hvec : X.g.blockPlace (X.T'.lift y) - X.g.blockPlace (X.T'.lift o) +
    2 • (X.g.mat *ᵥ (z - X.T'.lift y)) = 2 • (X.g.mat *ᵥ (z - X.T'.lift o)) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, nsmul_sub, nsmul_sub]
    ext i
    simp [StepGrid.blockPlace, two_mul]
  rw [hvec]
  have hh : euclNorm (2 • (X.g.mat *ᵥ (z - X.T'.lift o))) =
      2 * euclNorm (X.g.mat *ᵥ (z - X.T'.lift o)) := by
    unfold euclNorm
    simp only [two_nsmul, Pi.add_apply, Int.cast_add]
    rw [show ∀ a b : ℝ, (a + a)^2 + (b + b)^2 = 4 * (a^2 + b^2) by intros; ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show Real.sqrt (4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
  rw [hh]
  rw [ObsTorus.norm_mat hg]
  have hz' := (mem_ball_iff _ _ _).mp hz
  have hs : (0 : ℝ) < X.g.side := Nat.cast_pos.mpr hg.side_pos
  have hb := (le_div_iff₀ hs).mp (show euclNorm (z - X.T'.lift o) ≤
      (a * X.M + 3 * X.g.side) / X.g.side by
    rw [add_div, mul_div_cancel_right₀ _ hs.ne']
    exact hz')
  linarith

theorem row_centre (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {h : RowOf G ⊕ G'} {o : G'} (ho : X.IsRowAt h o) :
    PlaceWithin X.T (X.g.side + 1) (X.g.blockPlace (X.T'.lift o)) (affinePlace X h) := by
  cases h with
  | inr Y =>
      change Y = o at ho
      subst Y
      exact ⟨0, map_zero _, by simp [affinePlace, rowPlace, euclNorm]; positivity⟩
  | inl ρ =>
      change X.T.blockOf X.g X.T' ρ.2.1 = o ∨
        X.T.blockOf X.g X.T' (X.T.tip ρ.2) = o at ho
      rcases ho with ho | ho
      · have h₁ := site_parent_within hg hc ρ.2.1
        rw [ho] at h₁
        exact (h₁.symm.trans (fine_base_within (T := X.T) ρ.2)).mono (by linarith)
      · have h₁ := site_parent_within hg hc (X.T.tip ρ.2)
        rw [ho] at h₁
        exact (h₁.symm.trans (fine_tip_within (T := X.T) ρ.2)).mono (by linarith)

theorem not_near_of_within {a b : Lattice} {r v w : ℝ}
    (h : PlaceWithin X.T r a b) (hv : ¬ X.Near s.m v b) (hw : r + w * X.M ≤ v * X.M) :
    ¬ X.Near s.m w a := by
  intro hn
  obtain ⟨k, hk, hd⟩ := hn
  exact hv ⟨k, hk, (h.symm.trans (PlaceWithin.of_dist_le hd)).dist_le.trans (by linarith)⟩

theorem row_far_centre (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hlarge : 10 * (X.g.side + 1 : ℝ) ≤ X.M) {h : RowOf G ⊕ G'} {o : G'}
    (ho : X.IsRowAt h o) (hn : ¬ X.Near s.m 5 (affinePlace X h)) :
    ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)) :=
  not_near_of_within X s (row_centre X hg hc ho) hn (by linarith)

theorem fixed_absent (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hlarge : 10 * (X.g.side + 1 : ℝ) ≤ X.M) {o : G'} {h : RowOf G ⊕ G'}
    (ho : X.IsRowAt h o) (hn : ¬ X.Near s.m 5 (affinePlace X h)) {x : G}
    (hx : x ∈ X.fixed s.B s.m)
    (hy : X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 1 {o}) : False := by
  have h₁ := site_parent_within hg hc x
  have h₂ := centres_wide X hg hc hy
  have h₃ := row_centre X hg hc ho
  have h := (h₁.trans h₂).trans h₃
  have hnot := not_near_of_within X s h hn (w := 3) (by linarith)
  exact hnot (Finset.mem_filter.mp hx).2

theorem fine_row_mem (e : EdgeOf G) (he : e ∈ X.edges s.B) (i : Fin 2)
    (hn : ¬ X.Near s.m 5 (affinePlace X (.inl (i,e)))) :
    Sum.inl (i,e) ∈ X.rows s.B s.m := by
  refine Finset.mem_filter.mpr ⟨by simp [he], ?_⟩
  intro h
  obtain ⟨k,hk,hd⟩ := h
  exact hn ⟨k,hk,hd.trans (by gcongr; norm_num)⟩

theorem block_row_mem (o : G') (ho : o ∈ s.B)
    (hn : ¬ X.Near s.m 5 (affinePlace X (.inr o))) :
    Sum.inr o ∈ X.rows s.B s.m := by
  refine Finset.mem_filter.mpr ⟨by simp [ho], ?_⟩
  intro h
  obtain ⟨k,hk,hd⟩ := h
  exact hn ⟨k,hk,hd.trans (by gcongr; norm_num)⟩

end SigmaModel.ExpLocalTerms
