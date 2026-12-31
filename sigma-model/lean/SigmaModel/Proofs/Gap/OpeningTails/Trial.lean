module

public import SigmaModel.Proofs.Gap.OpeningTails.Geometry
public import SigmaModel.Statements.Gap.OpeningParts
import Mathlib.Tactic.Positivity

/-!
# The sets of one trial (towards `GapOpeningTails`)

P2:L5922–5945. From `t` revealed rows: the four boxes ahead, and for a cut at depth `k` the sites
ahead of and behind it. The sites behind both interaction sums form one box around the core, with
depth `u + t + 3g - k - b` below `D` and `u + t + k` above it. In the lower boxes the depth of the
cut, counted outwards, is `3g - k - b`.
-/

public section

namespace SigmaModel.GapOpeningTails

open Gap GapRingEntropyStep

variable {w : ℕ}

/-- The left ends of the four boxes: left, right, left, right. -/
@[expose] def boxX (D : Rectangle w) (u g : ℕ) : Fin 4 → ℤ :=
  ![-((u + g : ℕ) : ℤ), (D.width : ℤ) + u, -((u + g : ℕ) : ℤ), (D.width : ℤ) + u]

/-- The lower ends of the four boxes: two above `D`, two below. -/
@[expose] def boxY (D : Rectangle w) (u g t : ℕ) : Fin 4 → ℤ :=
  ![(D.height : ℤ) + u + t, (D.height : ℤ) + u + t, -(u : ℤ) - t - 3 * g, -(u : ℤ) - t - 3 * g]

/-- The four boxes ahead of `t` revealed rows. -/
@[expose] def boxes (D : Rectangle w) (u g t : ℕ) (i : Fin 4) : Rectangle w :=
  ⟨emb D.origin (boxX D u g i, boxY D u g t i), g, 3 * g⟩

private theorem boxes_sites (D : Rectangle w) (u g t : ℕ) (i : Fin 4) :
    (boxes D u g t i).sites =
      (box (boxX D u g i) (boxX D u g i + g) (boxY D u g t i)
        (boxY D u g t i + 3 * g)).image (emb D.origin) := by
  rw [boxes, rectangle_sites_emb]
  push_cast
  rfl

/-- The cut in integer coordinates. -/
private def cutBox (D : Rectangle w) (u g t k b : ℕ) : Finset (ℤ × ℤ) :=
  Finset.univ.biUnion fun i => box (boxX D u g i) (boxX D u g i + g)
    (boxY D u g t i + k) (boxY D u g t i + k + b)

private theorem cutSet_boxes (D : Rectangle w) (u g t k b : ℕ) :
    cutSet (boxes D u g t) (fun _ => false) k b =
      (cutBox D u g t k b).image (emb D.origin) := by
  rw [cutSet, cutBox, Finset.biUnion_image]
  refine Finset.biUnion_congr rfl fun i _ => ?_
  have e : (boxes D u g t i).slice false k b =
      Rectangle.mk (emb D.origin (boxX D u g i, boxY D u g t i + k)) g b := by
    simp only [boxes, Rectangle.slice, Bool.false_eq_true, ite_false]
    congr 1
    simp only [emb, add_assoc, Prod.mk_add_mk, add_zero, Int.cast_add, Int.cast_natCast]
  rw [e, rectangle_sites_emb]

private theorem mem_cutBox (D : Rectangle w) (u g t k b : ℕ) (π : ℤ × ℤ) :
    π ∈ cutBox D u g t k b ↔ Column D u g π.1 ∧
      (((D.height : ℤ) + u + t + k ≤ π.2 ∧ π.2 < (D.height : ℤ) + u + t + k + b) ∨
        (-(u : ℤ) - t - 3 * g + k ≤ π.2 ∧ π.2 < -(u : ℤ) - t - 3 * g + k + b)) := by
  simp only [cutBox, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ,
    IsEmpty.exists_iff, or_false, boxX, boxY, Matrix.cons_val_zero, Matrix.cons_val_succ,
    mem_box, Column]
  omega

private theorem disjoint_image_emb {o : Site w w} {z : ℕ} {s s' : Finset (ℤ × ℤ)}
    (hs : s ⊆ window w z) (hs' : s' ⊆ window w z) (h : Disjoint s s') :
    Disjoint (s.image (emb o)) (s'.image (emb o)) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.disjoint_left.mp h hπ ((emb_mem_image hs' (hs hπ)).mp hx')

/-- The boxes have the shape of cuts and avoid the revealed set. -/
theorem boxes_spec (D : Rectangle w) {u z g t : ℕ} (hg : 1 ≤ g)
    (hW : D.width + 2 * z ≤ w) (hH : D.height + 2 * z ≤ w) (hugz : u + g ≤ z)
    (ht : u + t + 3 * g ≤ z) :
    cutGeometry (boxes D u g t) (fun _ => false) g ∧
      ∀ i, Disjoint (openingFront D u z g t) (boxes D u g t i).sites := by
  have hwin : ∀ i, box (boxX D u g i) (boxX D u g i + g) (boxY D u g t i)
      (boxY D u g t i + 3 * g) ⊆ window w z := by
    intro i π hπ
    rw [mem_box] at hπ
    rw [window, mem_box]
    fin_cases i <;> simp [boxX, boxY] at hπ <;> omega
  refine ⟨⟨fun i => ⟨?_, rfl, rfl⟩, fun i j hij => ?_⟩, fun i => ?_⟩
  · refine ⟨show 0 < g by omega, show 0 < 3 * g by omega, ?_⟩
    change max g (3 * g) ≤ w
    omega
  · rw [boxes_sites, boxes_sites]
    refine disjoint_image_emb (hwin i) (hwin j) (Finset.disjoint_left.mpr fun π hπ hπ' => ?_)
    rw [mem_box] at hπ hπ'
    fin_cases i <;> fin_cases j <;> simp [boxX, boxY] at hij hπ hπ' <;> omega
  · have hsub : ∀ a a' : ℕ, a ≤ z → a' ≤ z →
        box (-(a : ℤ)) (D.width + a) (-(a' : ℤ)) (D.height + a') ⊆ window w z := by
      intro a a' ha ha' π hπ
      rw [mem_box] at hπ
      rw [window, mem_box]
      omega
    have h : ∀ a a' : ℕ, a ≤ z → a' ≤ z → ∀ π ∈ box (boxX D u g i) (boxX D u g i + g)
        (boxY D u g t i) (boxY D u g t i + 3 * g),
        emb D.origin π ∈ (D.expandAxes a a').sites ↔
          π ∈ box (-(a : ℤ)) (D.width + a) (-(a' : ℤ)) (D.height + a') := by
      intro a a' ha ha' π hπ
      rw [expandAxes_sites]
      exact emb_mem_image (hsub a a' ha ha') (hwin i hπ)
    rw [boxes_sites, Finset.disjoint_right]
    intro x hx
    obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hx
    simp only [openingFront, openingWalls, Rectangle.expand, Finset.mem_union, Finset.mem_sdiff]
    change ¬((_ ∧ emb D.origin π ∉ (D.expandAxes u u).sites ∨
      emb D.origin π ∈ (D.expandAxes z z).sites ∧ _) ∨ _)
    rw [h u z (by omega) le_rfl π hπ, h u u (by omega) (by omega) π hπ, h z z le_rfl le_rfl π hπ,
      h (u + g) z hugz le_rfl π hπ, h (u + g) (u + t) hugz (by omega) π hπ]
    rw [mem_box] at hπ
    simp only [mem_box]
    fin_cases i <;> simp [boxX, boxY] at hπ ⊢ <;> omega

/-- The sets of the trial from `t` revealed rows with the cut at depth `k`, with the two
interaction sums. `N` is the number of sites of the box around the core. -/
theorem trial [NeZero w] {C c ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hρc : 2 * ρ ≤ c)
    (D : Rectangle w) {u z g b t step k : ℕ} (hW : D.width + 2 * z ≤ w)
    (hH : D.height + 3 * z ≤ w) (hugz : u + g ≤ z) (h3g : 3 * g ≤ step)
    (ht : u + t + step ≤ z) (hk : g ≤ k) (hkb : k + b ≤ 2 * g) :
    let S := openingFront D u z g
    let Q := Finset.univ \ (D.expand z).sites
    let T₁ := cutSet (boxes D u g t) (fun _ => false) k b
    let L := step - 2 * g
    let K := C * (2 * (4 / ρ) ^ 2)
    let G := (1 - Real.exp (-ρ))⁻¹
    ∃ N : ℕ, N ≤ (D.longest + 2 * z) ^ 2 ∧
      ∃ (t' : ℕ) (T₂ A₂ B₁ B₂ : Finset (Site w w)), t' ≤ t + step ∧ S t ⊆ S t' ∧
        (Disjoint (S t) T₁ ∧ Disjoint (S t) T₂ ∧ Disjoint T₁ T₂ ∧ T₁ ⊆ S t' ∧ T₂ ⊆ S t') ∧
        (Disjoint A₂ B₁ ∧ Disjoint A₂ (S t ∪ T₁) ∧ A₂ ∪ B₁ ∪ (S t ∪ T₁) = Finset.univ ∧
          T₂ ⊆ A₂ ∧ (∀ x ∈ S t ∪ T₁, x ∉ B₁ → x ∈ openingWalls D u z g ∨ x ∈ T₁) ∧
          interaction C c A₂ B₁ ≤
            K * (N * Real.exp (-ρ * L) + 4 * g * Real.exp (-ρ * b) * G)) ∧
        Q ⊆ Finset.univ \ S t' ∧ Disjoint (Finset.univ \ S t') B₂ ∧
        (∀ x ∈ S t', x ∉ B₂ → x ∈ openingWalls D u z g ∨ x ∈ T₁ ∨ x ∈ T₂) ∧
        interaction C c (Finset.univ \ S t') B₂ ≤
          K * (N * Real.exp (-ρ * L) + 4 * g * Real.exp (-ρ * L) * G) := by
  intro S Q T₁ L K G
  set p := u + t + 3 * g - k - b with hp
  set q := u + t + k with hq
  set B := (coreBox D u g p q).image (emb D.origin) with hB
  set E := (D.expandAxes (u + g) (u + (t + step))).sites with hE
  set T₂ := E \ (B ∪ openingWalls D u z g ∪ T₁) with hT₂
  set A₂ := Finset.univ \ (B ∪ S t ∪ T₁) with hA₂
  have hsub : ∀ a a' : ℕ, a ≤ z → a' ≤ z →
      box (-(a : ℤ)) (D.width + a) (-(a' : ℤ)) (D.height + a') ⊆ window w z := by
    intro a a' ha ha' π hπ
    rw [mem_box] at hπ
    rw [window, mem_box]
    omega
  have hBsub : coreBox D u g p q ⊆ window w z := by
    intro π hπ
    rw [coreBox, mem_box] at hπ
    rw [window, mem_box]
    omega
  have hTsub : cutBox D u g t k b ⊆ window w z := by
    intro π hπ
    rw [mem_cutBox, Column] at hπ
    rw [window, mem_box]
    omega
  -- membership in coordinates
  have mE : ∀ π ∈ window w z, ∀ a a' : ℕ, a ≤ z → a' ≤ z →
      (emb D.origin π ∈ (D.expandAxes a a').sites ↔
        (-(a : ℤ) ≤ π.1 ∧ π.1 < D.width + a) ∧ (-(a' : ℤ) ≤ π.2 ∧ π.2 < D.height + a')) := by
    intro π hπ a a' ha ha'
    rw [expandAxes_sites, emb_mem_image (hsub a a' ha ha') hπ, mem_box]
  have mW : ∀ π ∈ window w z, (emb D.origin π ∈ openingWalls D u z g ↔
      (((-(u : ℤ) ≤ π.1 ∧ π.1 < D.width + u) ∧ (-(z : ℤ) ≤ π.2 ∧ π.2 < D.height + z)) ∧
          ¬((-(u : ℤ) ≤ π.1 ∧ π.1 < D.width + u) ∧
            (-(u : ℤ) ≤ π.2 ∧ π.2 < D.height + u))) ∨
        (((-(z : ℤ) ≤ π.1 ∧ π.1 < D.width + z) ∧ (-(z : ℤ) ≤ π.2 ∧ π.2 < D.height + z)) ∧
          ¬((-((u + g : ℕ) : ℤ) ≤ π.1 ∧ π.1 < D.width + (u + g : ℕ)) ∧
            (-(z : ℤ) ≤ π.2 ∧ π.2 < D.height + z)))) := by
    intro π hπ
    have hex : ∀ a : ℕ, D.expand a = D.expandAxes a a := fun _ => rfl
    rw [openingWalls, Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff, hex u, hex z,
      mE π hπ u z (by omega) le_rfl, mE π hπ u u (by omega) (by omega),
      mE π hπ z z le_rfl le_rfl, mE π hπ (u + g) z hugz le_rfl]
  have mS : ∀ π ∈ window w z, ∀ s : ℕ, u + s ≤ z → (emb D.origin π ∈ S s ↔
      emb D.origin π ∈ openingWalls D u z g ∨
        (-((u + g : ℕ) : ℤ) ≤ π.1 ∧ π.1 < D.width + (u + g : ℕ)) ∧
          (-((u + s : ℕ) : ℤ) ≤ π.2 ∧ π.2 < D.height + (u + s : ℕ))) := by
    intro π hπ s hs
    change emb D.origin π ∈ openingWalls D u z g ∪ _ ↔ _
    rw [Finset.mem_union, mE π hπ (u + g) (u + s) hugz hs]
  have mB : ∀ π ∈ window w z, (emb D.origin π ∈ B ↔
      (-((u + g : ℕ) : ℤ) ≤ π.1 ∧ π.1 < D.width + (u + g : ℕ)) ∧
        (-(p : ℤ) ≤ π.2 ∧ π.2 < D.height + q)) := by
    intro π hπ
    rw [hB, emb_mem_image hBsub hπ, coreBox, mem_box]
  have mT : ∀ π ∈ window w z, (emb D.origin π ∈ T₁ ↔ π ∈ cutBox D u g t k b) := by
    intro π hπ
    simp only [T₁]
    rw [cutSet_boxes, emb_mem_image hTsub hπ]
  have rep : ∀ x : Site w w, ∃ π ∈ window w z, emb D.origin π = x := exists_rep D.origin z
  have hut : u + t ≤ z := by omega
  have hut' : u + (t + step) ≤ z := by omega
  -- inclusions
  have hSt : S t ⊆ B ∪ openingWalls D u z g := by
    intro x hx
    obtain ⟨π, hπ, rfl⟩ := rep x
    rw [mS π hπ t hut] at hx
    rw [Finset.mem_union, mB π hπ]
    rcases hx with hx | hx
    · exact Or.inr hx
    · exact Or.inl (by omega)
  have hmono : S t ⊆ S (t + step) := by
    intro x hx
    obtain ⟨π, hπ, rfl⟩ := rep x
    rw [mS π hπ t hut] at hx
    rw [mS π hπ _ hut']
    exact hx.imp_right fun h => by omega
  have hT₁S : T₁ ⊆ S (t + step) := by
    intro x hx
    obtain ⟨π, hπ, rfl⟩ := rep x
    rw [mT π hπ, mem_cutBox, Column] at hx
    rw [mS π hπ _ hut']
    exact Or.inr (by omega)
  have hBS : B ⊆ S (t + step) := by
    intro x hx
    obtain ⟨π, hπ, rfl⟩ := rep x
    rw [mB π hπ] at hx
    rw [mS π hπ _ hut']
    exact Or.inr (by omega)
  have hT₂S : T₂ ⊆ S (t + step) := Finset.sdiff_subset.trans Finset.subset_union_right
  have hStT₁ : Disjoint (S t) T₁ := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨π, hπ, rfl⟩ := rep x
    rw [mS π hπ t hut, mW π hπ] at hx
    rw [mT π hπ, mem_cutBox, Column] at hx'
    omega
  have hStT₂ : Disjoint (S t) T₂ := by
    refine Finset.disjoint_sdiff.mono_left (hSt.trans ?_)
    exact Finset.subset_union_left
  have hT₁T₂ : Disjoint T₁ T₂ := Finset.disjoint_sdiff.mono_left Finset.subset_union_right
  have hSexp : S (t + step) ⊆ (D.expand z).sites := by
    intro x hx
    obtain ⟨π, hπ, rfl⟩ := rep x
    rw [mS π hπ _ hut', mW π hπ] at hx
    change emb D.origin π ∈ (D.expandAxes z z).sites
    rw [mE π hπ z z le_rfl le_rfl]
    omega
  have hcard : B.card ≤ (D.longest + 2 * z) ^ 2 := by
    have hsub' : coreBox D u g p q ⊆
        box (-(z : ℤ)) (D.width + z) (-(z : ℤ)) (D.height + z) := by
      intro π hπ
      rw [coreBox, mem_box] at hπ
      rw [mem_box]
      omega
    refine Finset.card_image_le.trans ((Finset.card_le_card hsub').trans ?_)
    have hw1 : D.width ≤ D.longest := le_max_left _ _
    have hh1 : D.height ≤ D.longest := le_max_right _ _
    rw [box, Finset.card_product, Int.card_Ico, Int.card_Ico, sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hfar : u + g + L ≤ z := by omega
  have hpL : p + L ≤ z := by omega
  have hqL : q + L ≤ z := by omega
  refine ⟨B.card, hcard, t + step, T₂, A₂, B, B, le_rfl, hmono,
    ⟨hStT₁, hStT₂, hT₁T₂, hT₁S, hT₂S⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact Finset.sdiff_disjoint.mono_right
      (Finset.subset_union_left.trans Finset.subset_union_left)
  · refine Finset.sdiff_disjoint.mono_right (Finset.union_subset ?_ Finset.subset_union_right)
    exact Finset.subset_union_right.trans Finset.subset_union_left
  · rw [Finset.union_assoc, ← Finset.union_assoc B, hA₂]
    exact Finset.sdiff_union_of_subset (Finset.subset_univ _)
  · intro x hx
    rw [hT₂, Finset.mem_sdiff, Finset.mem_union, Finset.mem_union, not_or, not_or] at hx
    rw [hA₂, Finset.mem_sdiff, Finset.mem_union, Finset.mem_union, not_or, not_or]
    refine ⟨Finset.mem_univ _, ⟨hx.2.1.1, fun h => ?_⟩, hx.2.2⟩
    rcases Finset.mem_union.mp (hSt h) with h | h
    exacts [hx.2.1.1 h, hx.2.1.2 h]
  · intro x hx hxB
    rcases Finset.mem_union.mp hx with h | h
    · exact Or.inl ((Finset.mem_union.mp (hSt h)).resolve_left hxB)
    · exact Or.inr h
  · refine interaction_openings (n := b) (L := L) hC hρ hρ1 hρc D hH hfar hpL hqL A₂
      fun x hx => ?_
    obtain ⟨π, hπ, rfl⟩ := rep x
    refine ⟨π, hπ, rfl, fun hin => ?_⟩
    rw [hA₂, Finset.mem_sdiff, Finset.mem_union, Finset.mem_union, not_or, not_or,
      mB π hπ, mS π hπ t hut, mW π hπ, mT π hπ, mem_cutBox] at hx
    rw [mem_box] at hin
    unfold Column at hx ⊢
    refine ⟨?_, ?_⟩ <;> omega
  · exact Finset.sdiff_subset_sdiff Finset.Subset.rfl hSexp
  · exact Finset.sdiff_disjoint.mono_right hBS
  · intro x hx hxB
    by_cases hW' : x ∈ openingWalls D u z g
    · exact Or.inl hW'
    by_cases hT : x ∈ T₁
    · exact Or.inr (Or.inl hT)
    refine Or.inr (Or.inr ?_)
    rw [hT₂, Finset.mem_sdiff, Finset.mem_union, Finset.mem_union, not_or, not_or]
    exact ⟨(Finset.mem_union.mp hx).resolve_left hW', ⟨hxB, hW'⟩, hT⟩
  · refine interaction_openings (n := L) (L := L) hC hρ hρ1 hρc D hH hfar hpL hqL _
      fun x hx => ?_
    obtain ⟨π, hπ, rfl⟩ := rep x
    refine ⟨π, hπ, rfl, fun hin => ?_⟩
    rw [Finset.mem_sdiff, mS π hπ _ hut', mW π hπ] at hx
    rw [mem_box] at hin
    unfold Column
    refine ⟨?_, ?_⟩ <;> omega

end SigmaModel.GapOpeningTails
