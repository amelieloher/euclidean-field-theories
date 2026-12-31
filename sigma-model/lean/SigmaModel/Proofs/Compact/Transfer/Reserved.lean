module

public import SigmaModel.Statements.Compact.Tests
public import SigmaModel.Proofs.Compact.Transfer.Penalty
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import SigmaModel.Proofs.Cluster.Chains.Distance

/-! CompactReservedBonds, P2:L1477–1480, L1904–1908.

-/

public section

open SigmaModel.Compact
namespace SigmaModel
namespace CompactTransfer

private theorem near_card {R : ℕ} [NeZero R] (x : Site R R) (r : ℕ) :
    (Finset.univ.filter fun e : Bond R => bondDistance x e ≤ r).card ≤
      2 * (2 * (r + 1) + 1) ^ 2 := by
  classical
  let A := Finset.univ.filter fun z : Site R R => siteMaxDist x z ≤ r + 1
  have hsub : (Finset.univ.filter fun e : Bond R => bondDistance x e ≤ r) ⊆
      A ×ˢ (Finset.univ : Finset (Fin 2)) := by
    intro e he
    have h : bondDistance x e ≤ r := (Finset.mem_filter.mp he).2
    have hd : siteDist x e.1 ≤ r + 1 := by
      unfold bondDistance at h
      rcases min_le_iff.mp h with h | h
      · omega
      · have ht := Bg.PathGeometry.dist_triangle x e.tip e.1
        have hs := Bg.PathGeometry.dist_step_le e
        rw [Bg.PathGeometry.dist_comm e.tip e.1] at ht
        change siteDist e.1 e.tip ≤ 1 at hs
        omega
    have hm : siteMaxDist x e.1 ≤ siteDist x e.1 := by
      unfold siteMaxDist siteDist
      omega
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.trans hd⟩,
      Finset.mem_univ _⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product]
  have h : A.card ≤ (2 * (r + 1) + 1) ^ 2 := ScreenChains.ball_card x (r + 1)
  simp only [Finset.card_univ, Fintype.card_fin]
  omega

private theorem reverse_card {R : ℕ} [NeZero R] (e : Bond R) (r : ℕ) :
    (Finset.univ.filter fun x : Site R R => bondDistance x e ≤ r).card ≤
      2 * (2 * (r + 1) + 1) ^ 2 := by
  classical
  have hsub : (Finset.univ.filter fun x : Site R R => bondDistance x e ≤ r) ⊆
      (Finset.univ.filter fun x : Site R R => siteMaxDist e.1 x ≤ r + 1) := by
    intro x hx
    have h := (Finset.mem_filter.mp hx).2
    have ht : siteDist e.1 x ≤ r + 1 := by
      unfold bondDistance at h
      rw [Bg.PathGeometry.dist_comm x e.1, Bg.PathGeometry.dist_comm x e.tip] at h
      rcases min_le_iff.mp h with h | h
      · omega
      · have hd := Bg.PathGeometry.dist_triangle e.1 e.tip x
        have hs := Bg.PathGeometry.dist_step_le e
        change siteDist e.1 e.tip ≤ 1 at hs
        omega
    have hm : siteMaxDist e.1 x ≤ siteDist e.1 x := by
      unfold siteMaxDist siteDist
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.trans ht⟩
  exact (Finset.card_le_card hsub).trans
    ((ScreenChains.ball_card e.1 (r + 1)).trans (by omega))

private theorem cutoff_witness (d : Tests) {n R : ℕ} [NeZero R]
    (q : Config (Site R R) n) (x : Site R R) (hx : d.χ q x < 1) :
    ∃ e : Bond R, bondDistance x e ≤ d.rcut ∧ d.ε < chord q e := by
  classical
  by_contra hc
  push Not at hc
  have h0 : d.Ezero q x = 0 := by
    unfold Tests.Ezero
    refine Finset.sum_eq_zero fun e _ => ?_
    split_ifs with he
    · rw [d.chordCut.one _ (hc e he)]; ring
    · rfl
  unfold Tests.χ at hx
  rw [h0, zero_div, d.cut.one 0 (by norm_num)] at hx
  exact lt_irrefl _ hx

end CompactTransfer

theorem CompactReservedBonds.proof : CompactReservedBonds.Stmt := by
  classical
  intro d hd hpos
  let N : ℕ := 2 * (2 * (d.rcut + 1) + 1) ^ 2
  have hN : 0 < (N : ℝ) := by positivity
  have hδ : 0 < d.δ := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hε : 0 < d.ε := hd.2.2.2.2.2.2.2.2.2.2.2.1
  have hζ : 0 < d.ζ := hd.2.2.1
  have hB := hpos d.ε le_rfl
  refine ⟨N, d.ζ * d.B d.δ d.ε / (4 * N), hN, by positivity, ?_⟩
  intro n R _ _ _ q D hD
  dsimp only
  let E := Finset.univ.filter fun e : Bond R => ∃ x ∈ D, bondDistance x e ≤ d.rcut
  let F := E.filter fun e => d.ε < chord q e
  have hcard : E.card ≤ D.card * N := by
    have he : E = D.biUnion (fun x => Finset.univ.filter
        fun e : Bond R => bondDistance x e ≤ d.rcut) := by
      ext e
      simp [E]
    rw [he]
    exact Finset.card_biUnion_le_card_mul _ _ _ fun x _ =>
      CompactTransfer.near_card x d.rcut
  have hcover : D.card ≤ F.card * N := by
    have hsub : D ⊆ F.biUnion (fun e => Finset.univ.filter
        fun x : Site R R => bondDistance x e ≤ d.rcut) := by
      intro x hx
      obtain ⟨e, he, hc⟩ := CompactTransfer.cutoff_witness d q x (hD x hx)
      exact Finset.mem_biUnion.mpr ⟨e,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, he⟩, hc⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => CompactTransfer.reverse_card e d.rcut)
  change (E.card : ℝ) ≤ (N : ℝ) * D.card ∧ _
  constructor
  · rw [mul_comm]
    exact_mod_cast hcard
  intro b hb
  change (∏ e ∈ E, Real.exp (-b * d.ζ * d.B d.δ (chord q e) / 4)) ≤ _
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hsum : (F.card : ℝ) * d.B d.δ d.ε ≤ ∑ e ∈ E, d.B d.δ (chord q e) := by
    calc
      _ = ∑ _e ∈ F, d.B d.δ d.ε := by simp
      _ ≤ ∑ e ∈ F, d.B d.δ (chord q e) := by
        apply Finset.sum_le_sum
        intro e he
        exact d.penalty_monotone hδ hε.le (Finset.mem_filter.mp he).2.le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun e _ _ => d.penalty_nonneg hδ (norm_nonneg _)
  have hc : (D.card : ℝ) ≤ F.card * N := by exact_mod_cast hcover
  have hlow : (D.card : ℝ) * d.B d.δ d.ε / N ≤
      ∑ e ∈ E, d.B d.δ (chord q e) := by
    apply (div_le_iff₀ hN).mpr
    calc
      _ ≤ ((F.card : ℝ) * N) * d.B d.δ d.ε :=
        mul_le_mul_of_nonneg_right hc hB.le
      _ = ((F.card : ℝ) * d.B d.δ d.ε) * N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum hN.le
  simp only [← Finset.sum_div, ← Finset.mul_sum]
  have hs := mul_le_mul_of_nonneg_left hlow (show 0 ≤ b * d.ζ / 4 by positivity)
  calc
    _ = -(b * d.ζ / 4) * (∑ e ∈ E, d.B d.δ (chord q e)) := by ring
    _ ≤ -(b * d.ζ / 4) * ((D.card : ℝ) * d.B d.δ d.ε / N) := by linarith
    _ = _ := by ring

end SigmaModel
