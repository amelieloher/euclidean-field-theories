module

public import SigmaModel.Proofs.Exp.IntegralBase.Stencil
public import SigmaModel.Proofs.Exp.IntegralBase.ReadBuffers
import SigmaModel.Proofs.Obs.Energy.BlockSites

/-! The cost of the auxiliary draws in SelectionIntegralBase, L1566–L1577. -/

public section

namespace SigmaModel.IntegralBase

open scoped Matrix

private theorem planeBall_card_le (c : Lattice) (r : ℝ) :
    (planeBall c r).card ≤ (2 * ⌈r⌉₊ + 1)^2 := by
  classical
  refine (Finset.card_filter_le _ _).trans_eq ?_
  rw [Pi.card_Icc]
  have he (i : Fin 2) : (Finset.Icc (c i - (⌈r⌉₊ : ℤ)) (c i + (⌈r⌉₊ : ℤ))).card =
      2 * ⌈r⌉₊ + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

private theorem wide_card_le {G : Type} [AddCommGroup G] (g : StepGrid) (T : Periods G)
    (M : ℕ) (P : Finset G) (hs : 1 ≤ g.side) (hM : 1 ≤ M) :
    (wide g T M 30 P).card ≤ P.card * (67 * M)^2 := by
  classical
  have hR : (30 * (M : ℝ) / g.side + 3) ≤ 33 * (M : ℝ) := by
    have hg : (1 : ℝ) ≤ g.side := by exact_mod_cast hs
    have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hdiv : (30 * (M : ℝ)) / g.side ≤ 30 * (M : ℝ) :=
      div_le_self (by positivity) hg
    linarith
  have hceil : ⌈30 * (M : ℝ) / g.side + 3⌉₊ ≤ 33 * M :=
    Nat.ceil_le.mpr (by push_cast; exact hR)
  calc
    _ ≤ ∑ o ∈ P, ((planeBall (T.lift o) (30 * M / g.side + 3)).image T.proj).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ o ∈ P, (67*M)^2 := by
      apply Finset.sum_le_sum
      intro o ho
      refine Finset.card_image_le.trans ((planeBall_card_le _ _).trans ?_)
      gcongr
      omega
    _ = _ := by simp

theorem drawn_card_le {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (hM : X.g.side ≤ X.M)
    (B : Finset G') (m : Finset (Mark G G')) :
    (X.drawn B m).card ≤ 2 * (67 * X.M)^2 * m.card := by
  classical
  let k := 0 - X.g.mat *ᵥ X.g.index 0
  have hk : k ∈ X.g.block := ObsEnergy.offset_mem hg 0
  have hsub : X.drawn B m ⊆ m.biUnion (fun a => wide X.g X.T' X.M 30
      (X.place (StepOn.markLabel a))) := by
    intro Y hY
    obtain ⟨_,a,ha,hnear⟩ := Finset.mem_filter.mp hY
    let x := X.T.siteOf X.g X.T' Y k
    have hdist := site_block_distance X hg Y hk
    have hnear' : X.Near m 20 (X.T.sitePlace x) := by
      refine ⟨a,ha, (torus_place_triangle X.T _ (X.g.blockPlace (X.T'.lift Y)) _).trans ?_⟩
      rw [torus_place_symm X.T (X.T.sitePlace x) (X.g.blockPlace (X.T'.lift Y))]
      have hs : (X.g.side : ℝ) ≤ X.M := by exact_mod_cast hM
      linarith [Nat.cast_nonneg (α:=ℝ) X.M]
    obtain ⟨a',ha',hp⟩ := near_mark_parent X hg hc hM m x hnear'
    change X.T.blockOf X.g X.T' (X.T.siteOf X.g X.T' Y k) ∈ _ at hp
    rw [blockOf_siteOf X.g X.T X.T' hg hc Y hk] at hp
    exact Finset.mem_biUnion.mpr ⟨a',ha',hp⟩
  have hcard (a : Mark G G') : (X.place (StepOn.markLabel a)).card ≤ 2 := by
    rcases a with e | ⟨Y | f⟩
    · simp only [StepOn.markLabel,StepOn.place]
      exact (Finset.card_insert_le _ _).trans (by simp)
    · simp [StepOn.markLabel,StepOn.place]
    · simp only [StepOn.markLabel,StepOn.place]
      exact (Finset.card_insert_le _ _).trans (by simp)
  calc
    _ ≤ (m.biUnion (fun a => wide X.g X.T' X.M 30 (X.place (StepOn.markLabel a)))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ a ∈ m, (wide X.g X.T' X.M 30 (X.place (StepOn.markLabel a))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ a ∈ m, 2 * (67 * X.M)^2 := by
      apply Finset.sum_le_sum
      intro a ha
      exact (wide_card_le _ _ _ _ hg.side_pos (hg.side_pos.trans_le hM)).trans
        (Nat.mul_le_mul_right _ (hcard a))
    _ = _ := by simp [mul_comm]

end SigmaModel.IntegralBase


