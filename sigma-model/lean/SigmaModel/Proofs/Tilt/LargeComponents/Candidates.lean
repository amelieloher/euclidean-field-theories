module

public import SigmaModel.Defs.Tilt.Paths
public import SigmaModel.Proofs.Tilt.LargeComponents.Records
public import SigmaModel.Statements.Tilt.FailRuns
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import SigmaModel.Proofs.Hist.WordCount.Lattice
public import SigmaModel.Proofs.Stiff.ClusterIncrement.Geometry

/-!
# The candidate sets of `TiltLargeComponents` (P2:L5695–5711)

The connected sets of `m+1` labels which touch a block are counted by their child sites, two
anchors whose sets meet are close, and the average over the anchors of the probability that one
candidate set fails is bounded by `TiltFailRuns`, with the anchors which have that candidate.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory SigmaModel.Compact SigmaModel.Stiff
open SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel.TiltLargeComponents

private theorem subset_neighbourhood {X Y B J : Type} [DecidableEq B] [Fintype J]
    [LinearOrder J] {n : ℕ} {block : X → B} {obs : Y → B}
    (rules : J → MoveRule X Y B block obs n) (A : Finset J) :
    A ⊆ Hist.neighbourhood rules A := fun k hk =>
  Finset.mem_biUnion.mpr ⟨k, hk, HistoryRunLaw.self_mem_neighbours k⟩

section Grid

variable {g : Grid} {n : ℕ} [LinearOrder g.TestLabel]
  (d : Hist.StepData g.X g.Y g.Y g.TestLabel n)

theorem exists_child (hg : g.Legal) {A : Finset g.TestLabel} {lab : g.TestLabel}
    (hlab : lab ∈ A) {w : g.Y} (hw : w ∈ (d.rules lab).patch) :
    ∃ z ∈ componentChildren d A, g.index z = w := by
  obtain ⟨z, hz⟩ := ClusterIncrement.block_nonempty g hg w
  refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hz⟩
  unfold componentPatch
  rw [Finset.mem_biUnion]
  refine ⟨lab, ?_, hz ▸ hw⟩
  exact subset_neighbourhood d.rules A hlab

/-- The number of connected sets of a given size which touch a block. -/
theorem card_touching_le (hg : g.Legal) (hpatch : ∀ j, (d.rules j).patch.Nonempty) (y : g.Y)
    (a : ℕ) :
    ((connectedTouching d y).filter fun A => A.card = a).card ≤
      ∑ A ∈ (connectedTouching d y).filter (fun A => A.card = a),
        (componentChildren d A).card := by
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun A hA => ?_
  have h := (Finset.mem_filter.mp hA).1
  simp only [connectedTouching, Finset.mem_filter] at h
  obtain ⟨-, -, lab, hlab, -⟩ := h
  obtain ⟨w, hw⟩ := hpatch lab
  obtain ⟨z, hz, -⟩ := exists_child d hg hlab hw
  exact Finset.card_pos.mpr ⟨z, hz⟩

/-- Two blocks touched by connected sets with a common label are close. -/
theorem dist_of_common_label (hg : g.Legal) (hpatch : ∀ j, (d.rules j).patch.Nonempty) (M : ℕ)
    (hM : ∀ y, ∀ A ∈ connectedTouching d y, ∀ z ∈ componentChildren d A,
      siteDist (g.index z) y ≤ M*A.card)
    {y y' : g.Y} {A A' : Finset g.TestLabel} (hA : A ∈ connectedTouching d y)
    (hA' : A' ∈ connectedTouching d y') (h : ∃ lab, lab ∈ A ∧ lab ∈ A') :
    siteDist y y' ≤ M*A.card + M*A'.card := by
  obtain ⟨lab, h1, h2⟩ := h
  obtain ⟨w, hw⟩ := hpatch lab
  obtain ⟨z, hz, hzw⟩ := exists_child d hg h1 hw
  obtain ⟨z', hz', hzw'⟩ := exists_child d hg h2 hw
  have e1 := hM y A hA z hz
  have e2 := hM y' A' hA' z' hz'
  rw [hzw] at e1
  rw [hzw'] at e2
  refine (Bg.PathGeometry.dist_triangle y w y').trans (add_le_add ?_ e2)
  rwa [Bg.PathGeometry.dist_comm]

end Grid

/-- Few anchors have their placed offset within a given distance of a block. -/
theorem card_near {R R' L k : ℕ} [NeZero R] [NeZero R'] (h : R' = R * L^k) (hL : 0 < L)
    (a : Site 0 0) (G : Finset (Site R R)) (w : Site R' R') (ρ : ℕ) :
    (G.filter fun x => siteDist w (placed L k x a : Site R' R') ≤ ρ).card ≤ (2*ρ+1)^2 := by
  have key : ∀ u v : ZMod R, ((L^k * u.val : ℕ) : ZMod R') = ((L^k * v.val : ℕ) : ZMod R') →
      u = v := by
    intro u v huv
    rw [ZMod.natCast_eq_natCast_iff, h, mul_comm R] at huv
    have h1 := Nat.ModEq.mul_left_cancel' (pow_ne_zero k hL.ne') huv
    exact ZMod.val_injective R (Nat.ModEq.eq_of_lt_of_lt h1 (ZMod.val_lt u) (ZMod.val_lt v))
  have hinj : Function.Injective fun x : Site R R => (placed L k x a : Site R' R') := by
    intro x x' hxx
    have e := Prod.mk.inj hxx
    exact Prod.ext (key _ _ (add_right_cancel e.1)) (key _ _ (add_right_cancel e.2))
  refine le_trans (Finset.card_le_card_of_injOn (fun x => (placed L k x a : Site R' R'))
    (fun x hx => ?_) hinj.injOn) (HistoryWordCount.card_siteDist_le w ρ)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

/-- The event that all labels of a set fail at one step of a descent. -/
@[expose] def failsAt (D : Chain s hs) (l : Fin s.J)
    (B : Finset (s.grid hs true l).TestLabel) : Set (DescentSample D) :=
  {ω | letI := (D.steps true l).order
    B ⊆ drawFailures (D.steps true l).data (ω.2 l)}

/-- The average over the anchors of the probability that one candidate set fails, from the
conclusion of `TiltFailRuns` for the recorded runs from the level `k`. -/
theorem family_bound {α : Type} [Fintype α] [DecidableEq α] (b : Fin s.J → ℝ) (c ε KL : ℝ)
    (k : Fin (s.J+1)) (l : Fin s.J) (hl : k ≤ l.castSucc) (m dd : ℕ)
    (π : α → Measure (RecordsFrom D k × RecordsFrom D k))
    (Q : α → Measure (DescentSample D))
    (hfail : ∀ (A : Type) [Fintype A] [DecidableEq A], 0 < Fintype.card A →
      ∀ (prescr : A → ∀ t : {t : Fin s.J // k ≤ t.castSucc},
          Finset (s.grid hs true t.val).TestLabel)
        (N : {t : Fin s.J // k ≤ t.castSucc} → ℕ) (d : ℕ) (p : A → α),
        (∀ x t, (prescr x t).card = N t) →
        (∀ x, (Finset.univ.filter fun y : A =>
          x ≠ y ∧ ∃ t, (prescr x t ∩ prescr y t).Nonempty).card ≤ d) →
        Function.Injective p →
        (∑ x, (π (p x)).real {z | ∀ t, prescr x t ⊆
            recordFailures D t.val (z.1 t) ∪ recordFailures D t.val (z.2 t)}) /
            Fintype.card A ≤
          Real.exp (-c * ∑ t, b t.val*N t) +
            2^(∑ t, N t)*Real.sqrt ((1+(d : ℝ))*KL / Fintype.card A))
    (hπ : ∀ (x : α) (B : Finset (s.grid hs true l).TestLabel),
      π x {z | ∀ t : {t : Fin s.J // k ≤ t.castSucc},
          Function.update (β := fun t => Finset (s.grid hs true t).TestLabel)
            (fun _ => ∅) l B t.val ⊆
          recordFailures D t.val (z.1 t) ∪ recordFailures D t.val (z.2 t)} =
        Q x (failsAt D l B))
    (hKL0 : 0 ≤ KL) (hε : 0 ≤ ε) (hKL : KL ≤ ε * Fintype.card α)
    (G : Finset α) (B : α → Finset (s.grid hs true l).TestLabel)
    (hB : ∀ x ∈ G, (B x).card = m+1)
    (hdeg : ∀ x ∈ G, ∀ F ⊆ G, (∀ y ∈ F, ∃ lab, lab ∈ B x ∧ lab ∈ B y) → F.card ≤ dd) :
    ∑ x ∈ G, (Q x).real (failsAt D l (B x)) ≤
      Fintype.card α * (Real.exp (-c * (b l * (m+1))) +
        2^(m+1) * Real.sqrt ((1+(dd : ℝ))*ε)) := by
  classical
  let := (D.steps true l).order
  rcases G.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.sum_empty]
    positivity
  have hcard : Fintype.card G = G.card := Fintype.card_coe G
  have hpos : 0 < G.card := Finset.card_pos.mpr hne
  let prescr : G → ∀ t : {t : Fin s.J // k ≤ t.castSucc},
      Finset (s.grid hs true t.val).TestLabel := fun x t =>
    Function.update (β := fun t => Finset (s.grid hs true t).TestLabel)
      (fun _ => ∅) l (B x.val) t.val
  let N : {t : Fin s.J // k ≤ t.castSucc} → ℕ := fun t => if t.val = l then m+1 else 0
  have hN : ∀ (x : G) t, (prescr x t).card = N t := by
    intro x t
    obtain ⟨t, ht⟩ := t
    by_cases h : t = l
    · subst h
      simp only [prescr, N, Function.update_self, ite_true]
      exact hB _ x.2
    · simp only [prescr, N, Function.update_of_ne h, ite_eq_right h, Finset.card_empty]
  have hD : ∀ x : G, (Finset.univ.filter fun y : G =>
      x ≠ y ∧ ∃ t, (prescr x t ∩ prescr y t).Nonempty).card ≤ dd := by
    intro x
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    refine hdeg x.val x.2 _ (fun y hy => ?_) fun y hy => ?_
    · obtain ⟨y', -, rfl⟩ := Finset.mem_image.mp hy
      exact y'.2
    · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨-, -, ⟨t, ht⟩, lab, hlab⟩ := Finset.mem_filter.mp hy'
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hlab
      by_cases h : t = l
      · subst h
        simp only [prescr, Function.update_self] at h1 h2
        exact ⟨lab, h1, h2⟩
      · simp only [prescr, Function.update_of_ne h] at h1
        exact absurd h1 (Finset.notMem_empty lab)
  have h := hfail G (by rw [hcard]; exact hpos) prescr N dd Subtype.val hN hD
    Subtype.val_injective
  have hsum1 : ∑ t, N t = m+1 := by
    rw [Finset.sum_eq_single (⟨l, hl⟩ : {t : Fin s.J // k ≤ t.castSucc})]
    · simp [N]
    · intro t _ ht
      exact ite_eq_right fun h => ht (Subtype.ext h)
    · exact fun h => absurd (Finset.mem_univ _) h
  have hsum2 : ∑ t, b t.val*(N t : ℝ) = b l * (m+1) := by
    rw [Finset.sum_eq_single (⟨l, hl⟩ : {t : Fin s.J // k ≤ t.castSucc})]
    · simp [N]
    · intro t _ ht
      have : N t = 0 := ite_eq_right fun h => ht (Subtype.ext h)
      rw [this, Nat.cast_zero, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hev : ∀ x : G, (π x.val).real {z | ∀ t, prescr x t ⊆
        recordFailures D t.val (z.1 t) ∪ recordFailures D t.val (z.2 t)} =
      (Q x.val).real (failsAt D l (B x.val)) := fun x =>
    congrArg ENNReal.toReal (hπ x.val (B x.val))
  simp only [hev] at h
  rw [hsum1, hsum2, hcard, Finset.sum_coe_sort G fun x => (Q x).real (failsAt D l (B x)),
    div_le_iff₀ (by exact_mod_cast hpos)] at h
  refine h.trans ?_
  set a : ℝ := (G.card : ℝ) with ha
  set W : ℝ := (Fintype.card α : ℝ) with hW
  have ha0 : 0 < a := by rw [ha]; exact_mod_cast hpos
  have haW : a ≤ W := by
    rw [ha, hW]; exact_mod_cast Finset.card_le_univ G
  have hW0 : 0 ≤ W := ha0.le.trans haW
  have hsq : Real.sqrt ((1+(dd : ℝ))*KL / a) * a ≤ W * Real.sqrt ((1+(dd : ℝ))*ε) := by
    have e1 : Real.sqrt ((1+(dd : ℝ))*KL / a) * a = Real.sqrt ((1+(dd : ℝ))*KL * a) := by
      conv_lhs => arg 2; rw [← Real.sqrt_mul_self ha0.le]
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
    have e2 : W * Real.sqrt ((1+(dd : ℝ))*ε) = Real.sqrt ((1+(dd : ℝ))*ε * (W*W)) := by
      rw [Real.sqrt_mul (show 0 ≤ (1+(dd : ℝ))*ε by positivity), Real.sqrt_mul_self hW0,
        mul_comm]
    rw [e1, e2]
    refine Real.sqrt_le_sqrt ?_
    have h1 : KL * a ≤ (ε * W) * W := mul_le_mul hKL haW ha0.le (mul_nonneg hε hW0)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1+(dd : ℝ) by positivity)
    calc (1+(dd : ℝ))*KL * a = (1+(dd : ℝ)) * (KL * a) := by ring
      _ ≤ (1+(dd : ℝ)) * ((ε * W) * W) := h2
      _ = _ := by ring
  have he := Real.exp_nonneg (-c * (b l * (m+1)))
  calc (Real.exp (-c * (b l * (m+1))) + 2^(m+1) * Real.sqrt ((1+(dd : ℝ))*KL / a)) * a
      = Real.exp (-c * (b l * (m+1))) * a +
          2^(m+1) * (Real.sqrt ((1+(dd : ℝ))*KL / a) * a) := by ring
    _ ≤ Real.exp (-c * (b l * (m+1))) * W +
          2^(m+1) * (W * Real.sqrt ((1+(dd : ℝ))*ε)) := by gcongr
    _ = _ := by ring

end SigmaModel.TiltLargeComponents
