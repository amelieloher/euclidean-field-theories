module

public import SigmaModel.Proofs.Hist.ObservationMatch.Coefficients

/-!
# Rows and columns of the literal observation allocation

P2:L1136–1166 and P2:L1769. A reserve test reads the supported rows
of its column as well as the value at its own bond.
-/

public section

open SigmaModel.Compact SigmaModel.CompactPass SigmaModel.FineMatch
open SigmaModel.Bg.PathGeometry

namespace SigmaModel.HistoryObservationMatch

variable {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {l : ℕ} {m : Match A A' l}
  {P : RulePatchMap g.index id g'.index id m} {U : Finset g.Y} {U' : Finset g'.Y}
  {H : ReadPatch P U U'} (B : ReadBonds H)

/-- A guard contains the graph ball of its radius about each label endpoint. -/
theorem mem_guard_of_dist {j : g.TestLabel} {r : ℕ} {Z Y : g.Y}
    (hZ : Z ∈ g.testEnds j) (hY : siteDist Z Y ≤ r) : Y ∈ g.guardPatch r j :=
  Finset.mem_biUnion.mpr ⟨Z, hZ, ball_of_dist hY⟩

theorem a_row_guard (p : AllocationParams) (hg : g.Legal)
    (j : g.InputChord) (e : Bond g.coarse) (h : p.a g j e ≠ 0) :
    e.1 ∈ g.guardPatch p.radius (.inl j) ∧ e.tip ∈ g.guardPatch p.radius (.inl j) := by
  obtain ⟨h₁, h₂⟩ := a_row_support p hg j e h
  have hZ := testCentre_mem_ends g (.inl j)
  have hb : p.M + 2 ≤ p.radius := by unfold AllocationParams.radius passRadius; omega
  exact ⟨mem_guard_of_dist hZ (h₁.trans hb), mem_guard_of_dist hZ (h₂.trans hb)⟩

private theorem a_column_support (p : AllocationParams) (hg : g.Legal)
    (j : g.InputChord) (e : Bond g.coarse) (h : p.a g j e ≠ 0) :
    ∀ Y ∈ g.testEnds (.inl j), siteDist e.1 Y ≤ p.M + 2 := by
  have hd : g.inputDistance j e ≤ p.M := by
    by_contra hn
    exact h (by simp [AllocationParams.a, Grid.aCoeff, hn])
  have hclose (Z : g.Y) (hZ : bondDistance Z e ≤ p.M) (Y : g.Y)
      (hY : siteDist Z Y ≤ 1) : siteDist e.1 Y ≤ p.M + 2 := by
    have h₁ := (dist_to_bond_ends hZ).1
    rw [dist_comm Z e.1] at h₁
    have h₂ := dist_triangle e.1 Z Y
    omega
  intro Y hY
  rcases j with f | Z
  · have htip := index_tip_dist g hg f
    have hone : siteDist (g.index f.tip) (g.index f.1) ≤ 1 := by
      rwa [dist_comm]
    simp only [Grid.inputDistance, min_le_iff] at hd
    simp only [Grid.testEnds, Finset.mem_insert, Finset.mem_singleton] at hY
    rcases hd with hd | hd <;> rcases hY with rfl | rfl
    · exact hclose _ hd _ (by simp [siteDist])
    · exact hclose _ hd _ htip
    · exact hclose _ hd _ hone
    · exact hclose _ hd _ (by simp [siteDist])
  · simp only [Grid.testEnds, Finset.mem_singleton] at hY
    subst Y
    exact hclose _ hd _ (by simp [siteDist])

private theorem b_column_support (p : AllocationParams) (hg : g.Legal)
    (j : g.InputChord) (x : g.X) (h : p.b g j x ≠ 0) :
    ∀ Y ∈ g.testEnds (.inl j), siteDist (g.index x) Y ≤ 2 := by
  intro Y hY
  have h₁ := testEnds_dist g hg (.inl j) _ (index_mem_ends_of_bCoeff h)
  have h₂ := testEnds_dist g hg (.inl j) _ hY
  have h₃ := dist_triangle (g.index x) (g.testCentre (.inl j)) Y
  rw [dist_comm (g.testCentre (.inl j)) (g.index x)] at h₁
  omega

theorem ReadBonds.H_row (p : AllocationParams) (hL : g.L = g'.L) (j : LocalInputs U)
    (ha : ∀ e, p.a g j.val e ≠ 0 → e.1 ∈ U ∧ e.tip ∈ U)
    (ha' : ∀ e, p.a g' (B.input j).val e ≠ 0 → e.1 ∈ U' ∧ e.tip ∈ U')
    (F : Bond g.coarse → ℝ) (F' : Bond g'.coarse → ℝ)
    (hF : ∀ e : LocalCoarseBonds U, F e.val = F' (B.coarse e).val) :
    (∑ e, (p.alloc g).H j.val e * F e) =
      ∑ e, (p.alloc g').H (B.input j).val e * F' e := by
  classical
  rw [sum_supported (fun e : Bond g.coarse => e.1 ∈ U ∧ e.tip ∈ U),
    sum_supported (fun e : Bond g'.coarse => e.1 ∈ U' ∧ e.tip ∈ U'),
    ← Equiv.sum_comp B.coarse]
  · exact Finset.sum_congr rfl fun e _ => by rw [B.H_eq p hL j e (fun _ => ha) (fun _ => ha'), hF]
  · intro e he
    have h : p.a g' (B.input j).val e = 0 := not_ne_iff.mp fun hn => he (ha' e hn)
    simp [AllocationParams.alloc, Allocation.literal, h]
  · intro e he
    have h : p.a g j.val e = 0 := not_ne_iff.mp fun hn => he (ha e hn)
    simp [AllocationParams.alloc, Allocation.literal, h]

theorem ReadBonds.J_row (p : AllocationParams) (hg : g.Legal) (hg' : g'.Legal)
    (hP : P.GridOffsets) (hφ : IsBump p.bump) (j : LocalInputs U)
    (F : g.X → ℝ) (F' : g'.X → ℝ)
    (hF : ∀ x : {x : g.X // g.index x ∈ U}, g.index x.val ∈ g.testEnds (.inl j.val) →
      F x.val = F' (H.fine x).val) :
    (∑ x, (p.alloc g).J j.val x * F x) =
      ∑ x, (p.alloc g').J (B.input j).val x * F' x := by
  classical
  rw [sum_supported (fun x : g.X => g.index x ∈ U),
    sum_supported (fun x : g'.X => g'.index x ∈ U'),
    ← Equiv.sum_comp H.fine]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [← B.J_eq p hg hg' hP hφ j x]
    by_cases h : p.b g j.val x.val = 0
    · simp [AllocationParams.alloc, Allocation.literal, h]
    · rw [hF x (index_mem_ends_of_bCoeff h)]
  · intro x hx
    have h : p.b g' (B.input j).val x = 0 := not_ne_iff.mp fun hn =>
      hx ((B.input j).property _ (index_mem_ends_of_bCoeff hn))
    simp [AllocationParams.alloc, Allocation.literal, h]
  · intro x hx
    have h : p.b g j.val x = 0 := not_ne_iff.mp fun hn =>
      hx (j.property _ (index_mem_ends_of_bCoeff hn))
    simp [AllocationParams.alloc, Allocation.literal, h]

theorem ReadBonds.H_column (p : AllocationParams) (hg : g.Legal) (hg' : g'.Legal)
    (hL : g.L = g'.L) (e : LocalCoarseBonds U)
    (hU : ∀ Y, siteDist e.val.1 Y ≤ 2 * p.M + 4 → Y ∈ U)
    (hU' : ∀ Y, siteDist (B.coarse e).val.1 Y ≤ 2 * p.M + 4 → Y ∈ U') :
    (∑ j, (p.alloc g).H j e.val) = ∑ j, (p.alloc g').H j (B.coarse e).val := by
  classical
  have hs (j : g.InputChord) (h : p.a g j e.val ≠ 0) : ∀ Y ∈ g.testEnds (.inl j), Y ∈ U :=
    fun Y hy => hU Y ((a_column_support p hg j e.val h Y hy).trans (by omega))
  have hs' (j : g'.InputChord) (h : p.a g' j (B.coarse e).val ≠ 0) :
      ∀ Y ∈ g'.testEnds (.inl j), Y ∈ U' :=
    fun Y hy => hU' Y ((a_column_support p hg' j (B.coarse e).val h Y hy).trans (by omega))
  have row {k : Grid} (hk : k.Legal) (e : Bond k.coarse) (j : k.InputChord)
      (he : p.a k j e ≠ 0) (f : Bond k.coarse) (hf : p.a k j f ≠ 0) :
      siteDist e.1 f.1 ≤ 2 * p.M + 4 ∧ siteDist e.1 f.tip ≤ 2 * p.M + 4 := by
    have ha := a_column_support p hk j e he _ (testCentre_mem_ends k (.inl j))
    obtain ⟨h₁, h₂⟩ := a_row_support p hk j f hf
    have h₃ := dist_triangle e.1 (k.testCentre (.inl j)) f.1
    have h₄ := dist_triangle e.1 (k.testCentre (.inl j)) f.tip
    omega
  rw [sum_supported (fun j : g.InputChord => ∀ Y ∈ g.testEnds (.inl j), Y ∈ U),
    sum_supported (fun j : g'.InputChord => ∀ Y ∈ g'.testEnds (.inl j), Y ∈ U'),
    ← Equiv.sum_comp B.input]
  · refine Finset.sum_congr rfl fun j _ => B.H_eq p hL j e ?_ ?_
    · intro he f hf
      obtain ⟨h₁, h₂⟩ := row hg e.val j.val he f hf
      exact ⟨hU _ h₁, hU _ h₂⟩
    · intro he f hf
      obtain ⟨h₁, h₂⟩ := row hg' (B.coarse e).val (B.input j).val he f hf
      exact ⟨hU' _ h₁, hU' _ h₂⟩
  · intro j hj
    have h : p.a g' j (B.coarse e).val = 0 := not_ne_iff.mp fun hn => hj (hs' j hn)
    simp [AllocationParams.alloc, Allocation.literal, h]
  · intro j hj
    have h : p.a g j e.val = 0 := not_ne_iff.mp fun hn => hj (hs j hn)
    simp [AllocationParams.alloc, Allocation.literal, h]

include B in
theorem ReadBonds.J_column (p : AllocationParams) (hg : g.Legal) (hg' : g'.Legal)
    (hP : P.GridOffsets) (hφ : IsBump p.bump)
    (x : {x : g.X // g.index x ∈ U})
    (hU : ∀ Y, siteDist (g.index x.val) Y ≤ 2 → Y ∈ U)
    (hU' : ∀ Y, siteDist (g'.index (H.fine x).val) Y ≤ 2 → Y ∈ U') :
    (∑ j, (p.alloc g).J j x.val) = ∑ j, (p.alloc g').J j (H.fine x).val := by
  classical
  rw [sum_supported (fun j : g.InputChord => ∀ Y ∈ g.testEnds (.inl j), Y ∈ U),
    sum_supported (fun j : g'.InputChord => ∀ Y ∈ g'.testEnds (.inl j), Y ∈ U'),
    ← Equiv.sum_comp B.input]
  · exact Finset.sum_congr rfl fun j _ => B.J_eq p hg hg' hP hφ j x
  · intro j hj
    have h : p.b g' j (H.fine x).val = 0 := not_ne_iff.mp fun hn =>
      hj (fun Y hy => hU' Y (b_column_support p hg' j (H.fine x).val hn Y hy))
    simp [AllocationParams.alloc, Allocation.literal, h]
  · intro j hj
    have h : p.b g j x.val = 0 := not_ne_iff.mp fun hn =>
      hj (fun Y hy => hU Y (b_column_support p hg j x.val hn Y hy))
    simp [AllocationParams.alloc, Allocation.literal, h]

end SigmaModel.HistoryObservationMatch
