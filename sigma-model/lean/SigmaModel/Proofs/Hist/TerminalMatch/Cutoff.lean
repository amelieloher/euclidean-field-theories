module

public import SigmaModel.Proofs.Hist.TerminalMatch.Translation

/-!
# The last cutoffs under a match between different grids, P2:L1463–1469

The cutoff `χ` at a centre reads the bonds within distance `rcut` of it. They are carried by the
translation, so `χ` agrees at matched centres once the square of radius `rcut + 1` lies inside
the neighbourhood on one side. Used for HistoryTerminalMatch.
-/

public section

open SigmaModel.Compact SigmaModel.FineMatch

namespace SigmaModel.HistoryTerminalMatch

private theorem mem_ball_of_dist {R : ℕ} [NeZero R] {x y : Site R R} {r : ℕ}
    (h : siteDist y x ≤ r) : y ∈ ball x r := by
  obtain ⟨v, hv, -, -, he⟩ := exists_offs y x
  exact (mem_ball_iff_offs _ _ _).mpr ⟨v, by omega, by omega, he⟩

/-- Both ends of a bond near a centre lie in the square of the next radius. -/
private theorem bond_mem_ball {R r : ℕ} [NeZero R] (hR : 3 ≤ R) {x : Site R R} {e : Bond R}
    (h : bondDistance x e ≤ r) : e.1 ∈ ball x (r + 1) ∧ e.tip ∈ ball x (r + 1) := by
  have hs : siteDist e.tip e.1 = 1 := by
    have ht : e.tip = e.1 + offs R (unit e.2) := by rw [offs_unit]; rfl
    rw [ht, siteDist_add_offs] <;> rcases Fin.exists_fin_two.mp ⟨e.2, rfl⟩ with h | h <;>
      simp [h, unit] <;> omega
  have t1 := CompactLocalCentres.siteDist_triangle e.tip e.1 x
  have t2 := CompactLocalCentres.siteDist_triangle e.1 e.tip x
  rw [Bg.PathGeometry.dist_comm e.1 e.tip] at t2
  unfold bondDistance at h
  rw [Bg.PathGeometry.dist_comm x e.1, Bg.PathGeometry.dist_comm x e.tip] at h
  exact ⟨mem_ball_of_dist (by omega), mem_ball_of_dist (by omega)⟩

/-- The squares about matched centres correspond, and so do the cutoffs there. -/
theorem cutoff_match {n R R' l : ℕ} [NeZero R] [NeZero R'] {A : Finset (Site R R)}
    {A' : Finset (Site R' R')} (m : Match A A' l) (hm : m.sameGrid = false) (t : Tests)
    (hR : 2 * (t.rcut + 1) + 3 ≤ R) (x : neighbourhood A l)
    (hb : ball x.val (t.rcut + 1) ⊆ neighbourhood A l ∨
      ball (m.equiv x).val (t.rcut + 1) ⊆ neighbourhood A' l) :
    ball x.val (t.rcut + 1) ⊆ neighbourhood A l ∧
    ball (m.equiv x).val (t.rcut + 1) ⊆ neighbourhood A' l ∧
    (∀ y : neighbourhood A l, y.val ∈ ball x.val (t.rcut + 1) ↔
      (m.equiv y).val ∈ ball (m.equiv x).val (t.rcut + 1)) ∧
    ∀ (q : Config (Site R R) n) (q' : Config (Site R' R') n),
      (∀ y : neighbourhood A l, q y.val = q' (m.equiv y).val) →
      t.χ q x.val = t.χ q' (m.equiv x).val := by
  have hRR := match_le m
  have copy := ball_copy m hm (by omega) x hb
  have h1 : ball x.val (t.rcut + 1) ⊆ neighbourhood A l := fun y hy => by
    obtain ⟨w, w1, w2, rfl⟩ := (mem_ball_iff_offs _ _ _).mp hy
    exact (copy w w1 w2).1
  -- offsets of the points of the two squares
  have src : ∀ y : neighbourhood A l, y.val ∈ ball x.val (t.rcut + 1) →
      ∃ w : ℤ × ℤ, w.1.natAbs ≤ t.rcut + 1 ∧ w.2.natAbs ≤ t.rcut + 1 ∧
        y.val = x.val + offs R w ∧ (m.equiv y).val = (m.equiv x).val + offs R' w := by
    intro y hy
    obtain ⟨w, w1, w2, he⟩ := (mem_ball_iff_offs _ _ _).mp hy
    obtain ⟨h, hw⟩ := copy w w1 w2
    have hy' : y = ⟨_, h⟩ := Subtype.ext he
    exact ⟨w, w1, w2, he, by rw [hy']; exact hw⟩
  have tgt : ∀ z ∈ ball (m.equiv x).val (t.rcut + 1),
      ∃ y : neighbourhood A l, y.val ∈ ball x.val (t.rcut + 1) ∧ (m.equiv y).val = z := by
    intro z hz
    obtain ⟨w, w1, w2, he⟩ := (mem_ball_iff_offs _ _ _).mp hz
    obtain ⟨h, hw⟩ := copy w w1 w2
    exact ⟨⟨_, h⟩, (mem_ball_iff_offs _ _ _).mpr ⟨w, w1, w2, rfl⟩, hw.trans he.symm⟩
  have h2 : ball (m.equiv x).val (t.rcut + 1) ⊆ neighbourhood A' l := fun z hz => by
    obtain ⟨y, -, rfl⟩ := tgt z hz
    exact (m.equiv y).property
  have hmem : ∀ y : neighbourhood A l, y.val ∈ ball x.val (t.rcut + 1) ↔
      (m.equiv y).val ∈ ball (m.equiv x).val (t.rcut + 1) := by
    intro y
    constructor
    · intro hy
      obtain ⟨w, w1, w2, -, hw⟩ := src y hy
      exact (mem_ball_iff_offs _ _ _).mpr ⟨w, w1, w2, hw⟩
    · intro hy
      obtain ⟨y₁, hy₁, he⟩ := tgt _ hy
      rw [← m.equiv.injective (Subtype.ext he)]
      exact hy₁
  refine ⟨h1, h2, hmem, fun q q' hq => ?_⟩
  have dist : ∀ y : neighbourhood A l, y.val ∈ ball x.val (t.rcut + 1) →
      siteDist x.val y.val = siteDist (m.equiv x).val (m.equiv y).val := by
    intro y hy
    obtain ⟨w, w1, w2, he, he'⟩ := src y hy
    rw [he, he', Bg.PathGeometry.dist_comm x.val, Bg.PathGeometry.dist_comm (m.equiv x).val,
      siteDist_add_offs _ _ (by omega) (by omega), siteDist_add_offs _ _ (by omega) (by omega)]
  -- a bond near the centre and its image
  have image : ∀ e : Bond R, bondDistance x.val e ≤ t.rcut →
      ∃ (he : e.1 ∈ neighbourhood A l),
        bondDistance (m.equiv x).val ((m.equiv ⟨e.1, he⟩).val, e.2) = bondDistance x.val e ∧
        chord q' ((m.equiv ⟨e.1, he⟩).val, e.2) = chord q e := by
    intro e he
    obtain ⟨b1, b2⟩ := bond_mem_ball (by omega) he
    have a1 := h1 b1
    have a2 := h1 b2
    have tip : Bond.tip ((m.equiv ⟨e.1, a1⟩).val, e.2) = (m.equiv ⟨e.tip, a2⟩).val :=
      (equiv_step m hm ⟨e.1, a1⟩ ⟨e.tip, a2⟩ e.2 rfl).symm
    refine ⟨a1, ?_, ?_⟩
    · unfold bondDistance
      rw [tip, dist ⟨e.1, a1⟩ b1, dist ⟨e.tip, a2⟩ b2]
    · unfold chord
      rw [tip, hq ⟨e.1, a1⟩, hq ⟨e.tip, a2⟩]
  have preimage : ∀ e' : Bond R', bondDistance (m.equiv x).val e' ≤ t.rcut →
      ∃ e : Bond R, ∃ he : e.1 ∈ neighbourhood A l, bondDistance x.val e ≤ t.rcut ∧
        ((m.equiv ⟨e.1, he⟩).val, e.2) = e' := by
    intro e' he'
    obtain ⟨b1, b2⟩ := bond_mem_ball (by omega) he'
    obtain ⟨y, hy, c1⟩ := tgt _ b1
    obtain ⟨z, hz, c2⟩ := tgt _ b2
    have hz' : z.val = y.val + step R R e'.2 :=
      step_of_equiv_step m hm (by omega) y z e'.2 (by rw [c1, c2]; rfl)
    have htip : Bond.tip (y.val, e'.2) = z.val := hz'.symm
    have hpair : ((m.equiv y).val, e'.2) = e' := Prod.ext c1 rfl
    refine ⟨(y.val, e'.2), y.property, ?_, hpair⟩
    have d1 := dist y hy
    have d2 := dist z hz
    rw [c1] at d1
    rw [c2] at d2
    unfold bondDistance at he' ⊢
    rw [htip, d1, d2]
    exact he'
  have energy : t.Ezero q x.val = t.Ezero q' (m.equiv x).val := by
    unfold Tests.Ezero
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun e he => ((m.equiv ⟨e.1,
      (image e (Finset.mem_filter.mp he).2).choose⟩).val, e.2)) ?_ ?_ ?_ ?_
    · intro e he
      obtain ⟨_, d1, -⟩ := image e (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d1.trans_le (Finset.mem_filter.mp he).2⟩
    · intro e _ f _ hef
      obtain ⟨g1, g2⟩ := Prod.ext_iff.mp hef
      have := m.equiv.injective (Subtype.ext g1)
      exact Prod.ext (congrArg Subtype.val this) g2
    · intro e' he'
      obtain ⟨e, _, d, hi⟩ := preimage e' (Finset.mem_filter.mp he').2
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d⟩, hi⟩
    · intro e he
      obtain ⟨_, d1, d2⟩ := image e (Finset.mem_filter.mp he).2
      simp only [d1, d2]
  unfold Tests.χ
  rw [energy]

end SigmaModel.HistoryTerminalMatch

end
