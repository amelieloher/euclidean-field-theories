module

public import SigmaModel.Proofs.Exp.SmoothTerms.Values
public import SigmaModel.Proofs.Exp.TailTerms.Geometry
public import SigmaModel.Proofs.Exp.LargeStep.IncidentGeometry
public import SigmaModel.Proofs.Exp.PolynomialTerms.Load
public import SigmaModel.Proofs.Obs.Energy.BlockSites

/-! SmoothTerms, L1648–L1652: projected supports and bounds on possible anchors. -/

public section

namespace SigmaModel.ExpSmoothTerms

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

/-- Projection of a connected support to a lawful coarse grid is connected. -/
theorem blocks_connected (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {Q : Finset G} (hQ : X.T.Connected Q) :
    X.T'.Connected (blocksOf X.g X.T X.T' Q) := by
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  have h := hQ x hx y hy
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v h₁ huv ih =>
    have hab : X.T.blockOf X.g X.T' u = X.T.blockOf X.g X.T' v ∨
        X.T'.Adj (X.T.blockOf X.g X.T' u) (X.T.blockOf X.g X.T' v) := by
      obtain ⟨i, hi | hi⟩ := huv.2
      · rw [hi]
        exact Margins.parent_adj X hg hc (u,i)
      · rw [hi]
        rcases Margins.parent_adj X hg hc (v,i) with he | ⟨j, hj⟩
        · exact Or.inl he.symm
        · exact Or.inr ⟨j, hj.symm⟩
    have hu : u ∈ Q := by
      cases h₁ with
      | refl => exact hx
      | tail _ h => exact h.1
    have ih' := ih hu (Finset.mem_image_of_mem _ hu)
    rcases hab with he | he
    · rwa [← he]
    · exact ih'.tail ⟨Finset.mem_image_of_mem _ huv.1, he⟩

theorem anchor_eq (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {o : G'} {P : Finset G'} {k : InputKey G} (hk : k ∈ inputs X o P) :
    X.T.blockOf X.g X.T' k.1 = o := by
  have h := (Margins.mem_sites_iff_parent X hg hc {o} k.1).mp (input_data X hk).1
  exact Finset.mem_singleton.mp h

theorem support_eq {r : ℕ} {δ : ℝ}
    (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {o : G'} {P : Finset G'} {k : InputKey G} (hk : k ∈ inputs X o P) :
    X.supp (.term .smooth o P 0) = wide X.g X.T' X.M 20
      (blocksOf X.g X.T X.T' k.2.1) := by
  have hd := input_data X hk
  have hs := hF.supp _ _ _ hd.2.2
  have ho : o ∈ P := by
    rw [← hd.2.1, ← anchor_eq X hg hc hk]
    exact Finset.mem_image_of_mem _ (hs.2.1 hs.1)
  simp [StepOn.supp, StepOn.place, StepLabel.IsMark, hd.2.1, Finset.insert_eq_of_mem ho]

theorem input_disjoint (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {l l' : G' × Finset G'} (hne : l ≠ l') :
    Disjoint (inputs X l.1 l.2) (inputs X l'.1 l'.2) := by
  rw [Finset.disjoint_left]
  intro k hk hk'
  exact hne (Prod.ext ((anchor_eq X hg hc hk).symm.trans (anchor_eq X hg hc hk'))
    ((input_data X hk).2.1.symm.trans (input_data X hk').2.1))

theorem support_connected {r : ℕ} {δ : ℝ}
    (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {o : G'} {P : Finset G'} {k : InputKey G} (hk : k ∈ inputs X o P) :
    X.T'.Connected (X.supp (.term .smooth o P 0)) := by
  rw [support_eq X hF hg hc hk]
  exact ExpTail.wide_connected _ _ _ _ (blocks_connected X hg hc
    (hF.supp _ _ _ (input_data X hk).2.2).2.2)

theorem near_projected (hg : X.g.IsLawful) (hM' : 1 ≤ X.M')
    (hMM : X.M ≤ 2 * X.M') {Q : Finset G} {y : G'}
    (hy : y ∈ wide X.g X.T' X.M 20 (blocksOf X.g X.T X.T' Q)) :
    ∃ x ∈ Q, X.T'.graphDist (X.T.blockOf X.g X.T' x) y ≤ 86 * X.M' := by
  obtain ⟨Z, hZ, hd⟩ := ExpPolynomialTerms.mem_wide_distance hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hZ
  refine ⟨x, hx, ?_⟩
  have hs : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  have hm' : (1 : ℝ) ≤ X.M' := by exact_mod_cast hM'
  have hmm : (X.M : ℝ) ≤ 2 * X.M' := by exact_mod_cast hMM
  have hdiv : 20 * (X.M : ℝ) / X.g.side ≤ 40 * X.M' :=
    (div_le_self (by positivity) hs).trans (by linarith)
  exact_mod_cast (show (X.T'.graphDist (X.T.blockOf X.g X.T' x) y : ℝ) ≤
    86 * X.M' by linarith)

theorem anchor_mem_support (o : G') (P : Finset G') :
    o ∈ X.supp (.term .smooth o P 0) := by
  have h := ExpTail.wide_base_mem X.T' X.g X.M (insert o P)
    (Finset.mem_insert_self o P)
  simpa [StepOn.supp, StepOn.place, StepLabel.IsMark] using h

/-- A bound on the number of fine sites whose parents are in a coarse graph ball. -/
theorem sites_graphBox_card (D L : ℕ) (hg : X.g.IsLawful) (hside : X.g.side ≤ 5 * L)
    (y : G') :
    (X.sites (ExpTail.graphBox X.T' y D)).card ≤ (2 * D + 1)^2 * (20 * L + 1)^2 := by
  have hc : X.g.block.card ≤ (20 * L + 1)^2 := by
    have hb := ObsEnergy.block_card_le hg
    rw [Fintype.card_coe] at hb
    unfold ObsEnergy.blockBox at hb
    have he : (Finset.Icc (fun _ : Fin 2 => -(2 * (X.g.side : ℤ)))
        (fun _ => 2 * (X.g.side : ℤ))).card = (2 * (2 * X.g.side) + 1)^2 := by
      exact_mod_cast ObsLoads.card_lattice_box (2 * X.g.side)
    rw [he] at hb
    exact hb.trans (Nat.pow_le_pow_left (by omega) 2)
  unfold StepOn.sites sitesOf
  exact (Finset.card_biUnion_le_card_mul _ _ _ (fun o _ =>
    Finset.card_image_le.trans hc)).trans
      (Nat.mul_le_mul_right _ (ExpTail.graphBox_card X.T' y D))

end SigmaModel.ExpSmoothTerms
