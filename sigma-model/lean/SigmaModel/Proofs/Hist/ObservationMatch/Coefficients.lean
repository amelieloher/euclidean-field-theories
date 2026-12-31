module

public import SigmaModel.Proofs.Hist.ObservationMatch.ReadPatch
public import SigmaModel.Proofs.Hist.ObservationMatch.FiniteSupport
public import SigmaModel.Proofs.Moves.FineMatch.Means

/-!
# Literal allocation coefficients on matching patches

P2:L1136–1138 and P2:L1769.
-/

public section

open SigmaModel.Compact SigmaModel.CompactPenaltyRegularity SigmaModel.FineMatch

namespace SigmaModel.HistoryObservationMatch

/-- Parameters shared by the two literal allocations. -/
structure AllocationParams where
  tests : Tests
  bump : ℝ → ℝ
  C : ℝ
  C₁ : ℝ
  c₁ : ℝ
  C₂ : ℝ
  c₂ : ℝ
  M : ℕ
  j₀ : ℕ

@[expose] noncomputable def AllocationParams.a (p : AllocationParams) (g : Grid) :=
  g.aCoeff p.C₁ p.c₁ p.C₂ p.c₂ p.tests.τ p.M

@[expose] noncomputable def AllocationParams.b (p : AllocationParams) (g : Grid) :=
  g.bCoeff p.bump p.C₂

@[expose] noncomputable def AllocationParams.alloc (p : AllocationParams) (g : Grid) :=
  Allocation.literal g p.tests p.C (p.a g) (p.b g)

@[expose] noncomputable def AllocationParams.radius (p : AllocationParams) :=
  passRadius p.M p.j₀ p.tests.rcut

variable {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {l : ℕ} {m : Match A A' l}
  {P : RulePatchMap g.index id g'.index id m} {U : Finset g.Y} {U' : Finset g'.Y}
  {H : ReadPatch P U U'} (B : ReadBonds H)

theorem ReadBonds.bond_dist (Y : U) (e : LocalCoarseBonds U) :
    bondDistance (H.coarse Y).val (B.coarse e).val = bondDistance Y.val e.val := by
  unfold bondDistance
  obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := B.coarse_joins e
  · rw [h₁, h₂, H.siteDist, H.siteDist]
  · rw [h₁, h₂, H.siteDist, H.siteDist, min_comm]

theorem ReadBonds.input_dist (j : LocalInputs U) (e : LocalCoarseBonds U) :
    g'.inputDistance (B.input j).val (B.coarse e).val = g.inputDistance j.val e.val := by
  obtain ⟨j, hj⟩ := j
  rcases j with f | Y
  · have h₁ := hj _ (Finset.mem_insert_self _ _)
    have h₂ := hj _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    let f₀ : LocalFineBonds U := ⟨f, h₁, h₂⟩
    rw [B.input_fine f₀ hj]
    simp only [Grid.inputDistance]
    obtain ⟨hh₁, hh₂⟩ | ⟨hh₁, hh₂⟩ := B.fine_joins f₀
    · rw [hh₁, hh₂, H.fine_block, H.fine_block, B.bond_dist, B.bond_dist]
    · rw [hh₁, hh₂, H.fine_block, H.fine_block, B.bond_dist, B.bond_dist, min_comm]
  · let Y₀ : U := ⟨Y, hj _ (Finset.mem_singleton_self _)⟩
    rw [B.input_noise Y₀ hj]
    exact B.bond_dist Y₀ e

theorem ReadBonds.input_scale (t : Tests) (j : LocalInputs U) :
    g'.inputScale t (B.input j).val = g.inputScale t j.val := by
  obtain ⟨j, hj⟩ := j
  rcases j with e | Y
  · let e₀ : LocalFineBonds U := ⟨e, hj _ (Finset.mem_insert_self _ _),
      hj _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    rw [B.input_fine e₀ hj]
    rfl
  · let Y₀ : U := ⟨Y, hj _ (Finset.mem_singleton_self _)⟩
    rw [B.input_noise Y₀ hj]
    rfl

theorem ReadBonds.aCoeff_eq (p : AllocationParams) (hL : g.L = g'.L)
    (j : LocalInputs U) (e : LocalCoarseBonds U) :
    p.a g j.val e.val = p.a g' (B.input j).val (B.coarse e).val := by
  have he := B.input_dist j e
  obtain ⟨j, hj⟩ := j
  rcases j with e₀ | Y
  · let f₀ : LocalFineBonds U := ⟨e₀, hj _ (Finset.mem_insert_self _ _),
      hj _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    rw [B.input_fine f₀ hj] at he ⊢
    simp only [AllocationParams.a, Grid.aCoeff, he, hL]
  · let Y₀ : U := ⟨Y, hj _ (Finset.mem_singleton_self _)⟩
    rw [B.input_noise Y₀ hj] at he ⊢
    simp only [AllocationParams.a, Grid.aCoeff, he]

theorem ReadBonds.bCoeff_eq (p : AllocationParams) (hg : g.Legal) (hg' : g'.Legal)
    (hP : P.GridOffsets) (hφ : IsBump p.bump)
    (j : LocalInputs U) (x : {x : g.X // g.index x ∈ U}) :
    p.b g j.val x.val = p.b g' (B.input j).val (H.fine x).val := by
  obtain ⟨j, hj⟩ := j
  rcases j with e | Y
  · let e₀ : LocalFineBonds U := ⟨e, hj _ (Finset.mem_insert_self _ _),
      hj _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    rw [B.input_fine e₀ hj]
    have he (y : {x : g.X // g.index x ∈ U}) :
        (H.fine x).val = (H.fine y).val ↔ x.val = y.val :=
      ⟨fun h => congrArg Subtype.val (H.fine.injective (Subtype.ext h)),
        fun h => congrArg (fun y => (H.fine y).val) (Subtype.ext h)⟩
    obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := B.fine_joins e₀
    · simp only [AllocationParams.b, Grid.bCoeff, h₁, h₂, he]
      rfl
    · simp only [AllocationParams.b, Grid.bCoeff, h₁, h₂, he, or_comm]
      rfl
  · let Y₀ : U := ⟨Y, hj _ (Finset.mem_singleton_self _)⟩
    rw [B.input_noise Y₀ hj]
    have he := match_Q hg hg' hP hφ ⟨Y, H.sets.left _ Y₀.property⟩
      ⟨x.val, H.sets.left _ x.property⟩
    exact congrArg (p.C₂ * ·) he

theorem a_row_support (p : AllocationParams) (hg : g.Legal)
    (j : g.InputChord) (e : Bond g.coarse) (h : p.a g j e ≠ 0) :
    siteDist (g.testCentre (.inl j)) e.1 ≤ p.M + 2 ∧
      siteDist (g.testCentre (.inl j)) e.tip ≤ p.M + 2 := by
  apply CompactPass.inputDistance_support g hg
  by_contra! hn
  exact h (by simp [AllocationParams.a, Grid.aCoeff, show ¬g.inputDistance j e ≤ p.M by omega])

theorem ReadBonds.a_sum_eq (p : AllocationParams) (hL : g.L = g'.L)
    (j : LocalInputs U)
    (ha : ∀ e, p.a g j.val e ≠ 0 → e.1 ∈ U ∧ e.tip ∈ U)
    (ha' : ∀ e, p.a g' (B.input j).val e ≠ 0 → e.1 ∈ U' ∧ e.tip ∈ U') :
    (∑ e, p.a g j.val e) = ∑ e, p.a g' (B.input j).val e := by
  classical
  rw [sum_supported (fun e : Bond g.coarse => e.1 ∈ U ∧ e.tip ∈ U)
        (p.a g j.val) (fun e he => not_ne_iff.mp fun hn => he (ha e hn)),
      sum_supported (fun e : Bond g'.coarse => e.1 ∈ U' ∧ e.tip ∈ U')
        (p.a g' (B.input j).val) (fun e he => not_ne_iff.mp fun hn => he (ha' e hn)),
      ← Equiv.sum_comp B.coarse]
  exact Finset.sum_congr rfl fun e _ => B.aCoeff_eq p hL j e

theorem ReadBonds.b_sum_eq (p : AllocationParams) (hg : g.Legal) (hg' : g'.Legal)
    (hP : P.GridOffsets) (hφ : IsBump p.bump) (j : LocalInputs U) :
    (∑ x, p.b g j.val x) = ∑ x, p.b g' (B.input j).val x := by
  classical
  rw [sum_supported (fun x : g.X => g.index x ∈ U) (p.b g j.val)
        (fun x he => not_ne_iff.mp fun hn => he (j.property _ (index_mem_ends_of_bCoeff hn))),
      sum_supported (fun x : g'.X => g'.index x ∈ U') (p.b g' (B.input j).val)
        (fun x he => not_ne_iff.mp fun hn =>
          he ((B.input j).property _ (index_mem_ends_of_bCoeff hn))),
      ← Equiv.sum_comp H.fine]
  exact Finset.sum_congr rfl fun x _ => B.bCoeff_eq p hg hg' hP hφ j x

theorem ReadBonds.H_eq (p : AllocationParams) (hL : g.L = g'.L)
    (j : LocalInputs U) (e : LocalCoarseBonds U)
    (ha : p.a g j.val e.val ≠ 0 → ∀ f, p.a g j.val f ≠ 0 → f.1 ∈ U ∧ f.tip ∈ U)
    (ha' : p.a g' (B.input j).val (B.coarse e).val ≠ 0 →
      ∀ f, p.a g' (B.input j).val f ≠ 0 → f.1 ∈ U' ∧ f.tip ∈ U') :
    (p.alloc g).H j.val e.val = (p.alloc g').H (B.input j).val (B.coarse e).val := by
  have he := B.aCoeff_eq p hL j e
  by_cases h : p.a g j.val e.val = 0
  · simp only [AllocationParams.alloc, Allocation.literal, ← he, h, mul_zero]
  · have hs := B.a_sum_eq p hL j (ha h) (ha' (by rwa [← he]))
    simp only [AllocationParams.alloc, Allocation.literal, he, hs, B.input_scale p.tests j]

theorem ReadBonds.J_eq (p : AllocationParams) (hg : g.Legal) (hg' : g'.Legal)
    (hP : P.GridOffsets) (hφ : IsBump p.bump) (j : LocalInputs U)
    (x : {x : g.X // g.index x ∈ U}) :
    (p.alloc g).J j.val x.val = (p.alloc g').J (B.input j).val (H.fine x).val := by
  simp only [AllocationParams.alloc, Allocation.literal, B.input_scale p.tests j,
    B.b_sum_eq p hg hg' hP hφ j, B.bCoeff_eq p hg hg' hP hφ j x]

end SigmaModel.HistoryObservationMatch
