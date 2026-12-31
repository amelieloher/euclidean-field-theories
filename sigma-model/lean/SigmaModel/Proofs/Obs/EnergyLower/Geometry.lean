module

public import SigmaModel.Proofs.Obs.EnergyLower.Data
public import SigmaModel.Proofs.Exp.Energy.BallBudget

/-! Assignment geometry and cardinality for EnergyLower (L1228–L1236, L1277–L1289). -/

public section

open scoped Matrix

namespace SigmaModel.ObsEnergyLower

open Classical ObsEnergy

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
    {n : ℕ} {X : Data G G' n} {A : ℕ → ℝ}

omit [Fintype G] [Fintype G'] in
theorem near_mono {a b : ℝ} (h : a ≤ b) {x : G} (hx : X.Near a x) : X.Near b x := by
  obtain ⟨k, hk, hd⟩ := hx
  exact ⟨k, hk, hd.trans h⟩

omit [Fintype G] [Fintype G'] in
theorem near_transfer {a b r : ℝ} {x y : G}
    (hx : X.Near a x) (hd : X.T.dist y x ≤ b) (h : a + b ≤ r) : X.Near r y := by
  obtain ⟨k, hk, hn⟩ := hx
  exact ⟨k, hk, (dist_triangle X.T y x _).trans (by linarith)⟩

omit [Fintype G] [Fintype G'] in
theorem mark_near (a : Mark G G') (ha : a ∈ X.m) {r : ℝ} (hr : 0 ≤ r) :
    X.Near r (markSite X.g X.T X.T' a) := by
  refine ⟨a, ha, ?_⟩
  exact (dist_le X.T (z := 0) (by simp)).trans (by simpa [euclNorm] using hr)

omit [Fintype G] [Fintype G'] in
theorem side_pos (h : Valid X A) : 0 < (X.g.side : ℝ) := by
  exact_mod_cast h.grid.lawful.side_pos

omit [Fintype G] [Fintype G'] in
theorem M_pos (h : Valid X A) : 1 ≤ (X.M : ℝ) := by
  linarith [side_pos h, h.range]

theorem cut_le (M : ℕ) : (cutRange M : ℝ) ≤ M := by
  exact_mod_cast (show cutRange M ≤ M by unfold cutRange; omega)

omit [Fintype G'] in
theorem long_of_near (h : Valid X A) (e : EdgeOf G)
    (he : X.Near (14 * X.M) e.1) (hl : X.u < ‖X.T.diff X.q e‖) : e ∈ X.longs := by
  have hm : Sum.inl e ∈ X.m := by
    by_contra hn
    have := h.marking.fine' e hn he
    linarith [h.upos]
  simp [Data.longs, hm, hl]

omit [Fintype G'] in
theorem fine_mem_of_mark (e : EdgeOf G) (he : Sum.inl e ∈ X.m) : e ∈ X.fine := by
  simp only [Data.fine, Finset.mem_filter, Finset.mem_univ, true_and]
  exact mark_near (Sum.inl e) he (by positivity)

omit [Fintype G] in
theorem block_mem_of_mark (Y : G') (hY : Sum.inr (Sum.inl Y) ∈ X.m) : Y ∈ X.blocks := by
  simp only [Data.blocks, Finset.mem_filter, Finset.mem_univ, true_and]
  exact mark_near (Sum.inr (Sum.inl Y)) hY (by positivity)

omit [Fintype G] in
theorem coarse_mem_of_mark (f : EdgeOf G') (hf : Sum.inr (Sum.inr f) ∈ X.m) :
    f ∈ X.coarse := by
  simp only [Data.coarse, Finset.mem_filter, Finset.mem_univ, true_and]
  exact mark_near (Sum.inr (Sum.inr f)) hf (by positivity)

omit [Fintype G] [Fintype G'] in
theorem base_dist_le (h : Valid X A) (Y Z : G') :
    X.T.dist (X.base Y) (X.base Z) ≤ X.g.side * X.T'.dist Y Z := by
  obtain ⟨w, hw, hnorm⟩ := ObsTorus.exists_shortest X.T' Y Z
  have hZ : X.T'.proj (X.T'.lift Y + w) = Z := by
    rw [map_add, X.T'.proj_lift, hw]
    abel
  have hY : X.T'.proj (X.T'.lift Y) = Y := X.T'.proj_lift Y
  unfold Data.base Periods.blockBase
  rw [← hY, ObsTorus.base_project h.coarse, ← hZ, ObsTorus.base_project h.coarse]
  refine (ObsTorus.dist_sub_le X.T _ _).trans ?_
  rw [← Matrix.mulVec_sub, show X.T'.lift Y - (X.T'.lift Y + w) = -w by abel,
    ObsTorus.norm_mat h.grid.lawful, ObsTorus.euclNorm_neg, hnorm, hY, hZ]

omit [Fintype G] [Fintype G'] in
theorem offset_dist (h : Valid X A) (Y : G') {k : Lattice} (hk : k ∈ X.g.block) :
    X.T.dist (X.T.siteOf X.g X.T' Y k) (X.base Y) ≤ 2 * X.g.side := by
  have hi := (ObsGrid.mem_block_iff_index h.grid.lawful k).mp hk
  unfold Data.base Periods.blockBase Periods.siteOf
  refine (ObsTorus.dist_sub_le X.T _ _).trans ?_
  simp only [add_zero, add_sub_cancel_left]
  exact block_diameter h.grid.lawful hi

omit [Fintype G] [Fintype G'] in
theorem base_injective (h : Valid X A) : Function.Injective X.base := by
  intro Y Z he
  have hz : (0 : Lattice) ∈ X.g.block :=
    (ObsGrid.mem_block_iff_index h.grid.lawful 0).mpr h.grid.lawful.origin
  let E := blockSiteEquiv h.grid.lawful h.coarse
  have he' : E (Y, ⟨0, hz⟩) = E (Z, ⟨0, hz⟩) := by
    simpa only [E, blockSiteEquiv_apply, Data.base, Periods.blockBase] using he
  exact congrArg Prod.fst (E.injective he')

omit [Fintype G] in
/-- All coarse rows in the assigned region have cardinality at most a quadratic ball budget. -/
theorem coarse_count (h : Valid X A) {K : ℝ} (hK : 0 ≤ K)
    (hd : IsSiteDist X.T.dist K) :
    (X.coarse.card : ℝ) ≤ 72 * K * (X.M : ℝ) ^ 2 * X.m.card := by
  let F (a : Mark G G') := X.coarse.filter fun f =>
    X.T.dist (X.base f.1) (markSite X.g X.T X.T' a) ≤ 5 * X.M
  have hsub : X.coarse ⊆ X.m.biUnion F := by
    intro f hf
    obtain ⟨a, ha, hn⟩ := (Finset.mem_filter.mp hf).2
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨hf, hn⟩⟩
  have hball (a : Mark G G') : ((F a).card : ℝ) ≤ 72 * K * (X.M : ℝ) ^ 2 := by
    let Q := (F a).image fun f => X.base f.1
    have hcard : (F a).card ≤ (Q ×ˢ (Finset.univ : Finset (Fin 2))).card := by
      apply Finset.card_le_card_of_injOn (fun f : EdgeOf G' => (X.base f.1, f.2))
      · intro f hf
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hf, Finset.mem_univ _⟩
      · intro f _ j _ he
        exact Prod.ext (base_injective h (congrArg Prod.fst he))
          (congrArg (fun p : G × Fin 2 => p.2) he)
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard
    have hq := hd.growth (markSite X.g X.T X.T' a) (5 * X.M) Q (by positivity)
      (fun y hy => by
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp hf).2)
    have hc : ((F a).card : ℝ) ≤ 2 * Q.card := by
      exact_mod_cast (hcard.trans_eq (Nat.mul_comm _ _))
    have hp : (1 + 5 * (X.M : ℝ)) ^ 2 ≤ (6 * X.M) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [M_pos h]) 2
    nlinarith only [hc, hq, mul_le_mul_of_nonneg_left hp hK]
  calc
    _ ≤ ∑ a ∈ X.m, ((F a).card : ℝ) := by
      exact_mod_cast ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    _ ≤ ∑ _a ∈ X.m, 72 * K * (X.M : ℝ) ^ 2 := Finset.sum_le_sum fun a _ => hball a
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end SigmaModel.ObsEnergyLower

