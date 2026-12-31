module

public import SigmaModel.Statements.Gap.StripParts
import SigmaModel.Proofs.Gap.CutDensity.CutDensity
import SigmaModel.Proofs.Gap.CutDensity.PieceInteraction
import SigmaModel.Proofs.Gap.DirectInfluence.BoundarySum
import SigmaModel.Proofs.Gap.StripDensity.Coordinates

/-!
# `GapStripDensity` (`u.gap.strip`), P2:L5849–5858

The factorised density of a subdivided strip system. The pieces of a strip cover it, and the boxes
of the pieces cover the box of the strip, so `GapCutDensity` applies with one box for each piece.
The corner term is charged to the boundary of `V` by `GapBoundarySum`, and each nonempty piece to
its two ends and its two long sides by `GapPieceInteraction`.
-/

namespace SigmaModel.GapStripDensity

open Gap

variable {w K b M : ℕ} {O : Finset (Site w w)} {R : Fin M → Rectangle w} {axis : Fin M → Bool}
  {V : Finset (Site w w)}

private theorem length_le (h : StripSystem O K b R axis V) (σ : Fin M) :
    (R σ).axisLength (!axis σ) ≤ w := by
  have hh := (h.valid σ).1.2.2
  unfold Rectangle.axisLength
  unfold Rectangle.longest at hh
  split <;> omega

private theorem normalBox_mono (D : Rectangle w) (ax : Bool) {k k' : ℕ} (h : k ≤ k') :
    (D.normalBox ax k).sites ⊆ (D.normalBox ax k').sites := by
  intro x hx
  obtain ⟨u, hu, hj⟩ := (mem_normalBox D ax k x).mp hx
  exact (mem_normalBox D ax k' x).mpr ⟨u, by omega, hj⟩

/-- The piece with index `p` of the strip system. -/
private abbrev piece (R : Fin M → Rectangle w) (axis : Fin M → Bool) (l a : ℕ) {m : ℕ}
    (p : Fin M × Fin m) : Rectangle w :=
  (R p.1).piece (axis p.1) l a p.2

variable {l a m : ℕ}

private theorem piece_subset_box (k : ℕ) (p : Fin M × Fin m) :
    (piece R axis l a p).sites ⊆ ((piece R axis l a p).normalBox (axis p.1) k).sites := by
  intro x hx
  obtain ⟨u, hu, hj⟩ := (mem_piece _ _ _ _ _ x).mp hx
  exact (mem_piece_normalBox _ _ _ _ _ k x).mpr ⟨u, by omega, hj⟩

private theorem box_subset (ha : a < l) (hm : ∀ σ, (R σ).axisLength (!axis σ) + a ≤ m * l)
    (k : ℕ) (p : Fin M × Fin m) :
    ((piece R axis l a p).normalBox (axis p.1) k).sites ⊆
      ((R p.1).normalBox (axis p.1) k).sites := by
  intro x hx
  obtain ⟨u, hu, j, hj, rfl⟩ := (mem_piece_normalBox _ _ _ _ _ k x).mp hx
  exact (mem_normalBox _ _ k _).mpr
    ⟨u, hu, j, (pieceRange_cover ha (hm p.1)).mp ⟨p.2, hj⟩, rfl⟩

private theorem biUnion_box (ha : a < l) (hm : ∀ σ, (R σ).axisLength (!axis σ) + a ≤ m * l)
    (k : ℕ) :
    (Finset.univ.biUnion fun p : Fin M × Fin m =>
        ((piece R axis l a p).normalBox (axis p.1) k).sites) =
      Finset.univ.biUnion fun σ => ((R σ).normalBox (axis σ) k).sites := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.1, box_subset ha hm k p hp⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨u, hu, j, hj, rfl⟩ := (mem_normalBox _ _ k x).mp hσ
    obtain ⟨i, hi⟩ := (pieceRange_cover ha (hm σ)).mpr hj
    exact ⟨(σ, i), (mem_piece_normalBox _ _ _ _ _ k _).mpr ⟨u, hu, j, hi, rfl⟩⟩

private theorem biUnion_piece (ha : a < l)
    (hm : ∀ σ, (R σ).axisLength (!axis σ) + a ≤ m * l) :
    (Finset.univ.biUnion fun p : Fin M × Fin m => (piece R axis l a p).sites) =
      Finset.univ.biUnion fun σ => (R σ).sites := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨u, hu, j, hj, rfl⟩ := (mem_piece _ _ _ _ _ x).mp hp
    exact ⟨p.1, (mem_sites_iff_int _ (axis p.1) _).mpr
      ⟨u, hu, j, (pieceRange_cover ha (hm p.1)).mp ⟨p.2, hj⟩, rfl⟩⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨u, hu, j, hj, rfl⟩ := (mem_sites_iff_int _ (axis σ) x).mp hσ
    obtain ⟨i, hi⟩ := (pieceRange_cover ha (hm σ)).mpr hj
    exact ⟨(σ, i), (mem_piece _ _ _ _ _ _).mpr ⟨u, hu, j, hi, rfl⟩⟩

private theorem box_disjoint [NeZero w] (h : StripSystem O K b R axis V) (ha : a < l)
    (hm : ∀ σ, (R σ).axisLength (!axis σ) + a ≤ m * l) {p p' : Fin M × Fin m} (hp : p ≠ p') :
    Disjoint ((piece R axis l a p).normalBox (axis p.1) K).sites
      ((piece R axis l a p').normalBox (axis p'.1) K).sites := by
  by_cases hσ : p.1 = p'.1
  swap
  · exact (h.apart p.1 p'.1 hσ).mono
      ((box_subset ha hm K p).trans (normalBox_mono _ _ (by omega)))
      ((box_subset ha hm K p').trans (normalBox_mono _ _ (by omega)))
  obtain ⟨σ, i⟩ := p
  obtain ⟨σ', i'⟩ := p'
  obtain rfl : σ = σ' := hσ
  have hi : (i : ℕ) ≠ i' := fun e => hp (by rw [Fin.ext e])
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨u, hu, j, hj, rfl⟩ := (mem_piece_normalBox _ _ _ _ _ K x).mp hx
  obtain ⟨u', hu', j', hj', e⟩ := (mem_piece_normalBox _ _ _ _ _ K _).mp hx'
  have hn := (h.valid σ).2.1
  have hw := (h.valid σ).2.2
  have hjL := (pieceRange_cover ha (hm σ)).mp ⟨i, hj⟩
  have hjL' := (pieceRange_cover ha (hm σ)).mp ⟨i', hj'⟩
  have hL := length_le h σ
  dsimp only at hu hu' hj hj' e hjL hjL' ⊢
  obtain ⟨-, rfl⟩ := point_injective_of_lt _ _ (lo := -(K : ℤ)) (u := u) (u' := u')
    (by omega) (by omega) (by omega) (by omega) e
  exact Finset.disjoint_left.mp (pieceRange_disjoint hi) hj hj'

private theorem outer_subset (ha : a < l) (hm : ∀ σ, (R σ).axisLength (!axis σ) + a ≤ m * l)
    (p : Fin M × Fin m) :
    (piece R axis l a p).outerStrips (axis p.1) K ⊆
      ((R p.1).normalBox (axis p.1) (2 * K)).sites := by
  intro x hx
  obtain ⟨u, hu, j, hj, rfl⟩ := (mem_piece_outerStrips _ _ _ _ _ K x).mp hx
  exact (mem_normalBox _ _ _ _).mpr
    ⟨u, by omega, j, (pieceRange_cover ha (hm p.1)).mp ⟨p.2, hj⟩, rfl⟩

private theorem outer_disjoint_box [NeZero w] (h : StripSystem O K b R axis V) (ha : a < l)
    (hm : ∀ σ, (R σ).axisLength (!axis σ) + a ≤ m * l) (p : Fin M × Fin m) (τ : Fin M) :
    Disjoint ((piece R axis l a p).outerStrips (axis p.1) K)
      ((R τ).normalBox (axis τ) K).sites := by
  by_cases hτ : p.1 = τ
  swap
  · exact (h.apart p.1 τ hτ).mono (outer_subset ha hm p) (normalBox_mono _ _ (by omega))
  subst hτ
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨u, hu, j, hj, rfl⟩ := (mem_piece_outerStrips _ _ _ _ _ K x).mp hx
  obtain ⟨u', hu', j', hj', e⟩ := (mem_normalBox _ _ K _).mp hx'
  have hn := (h.valid p.1).2.1
  have hw := (h.valid p.1).2.2
  have hjL := (pieceRange_cover ha (hm p.1)).mp ⟨p.2, hj⟩
  have hL := length_le h p.1
  obtain ⟨rfl, -⟩ := point_injective_of_lt _ _ (lo := -(2 * K : ℤ)) (u := u) (u' := u')
    (by omega) (by omega) (by omega) (by omega) e
  omega

/-- The interaction of one piece, including the empty pieces beyond the end of the strip. -/
private theorem piece_interaction_le [NeZero w] {C c C₂ c₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (h3 : 3 ≤ w)
    (hpiece : ∀ w : ℕ, 3 ≤ w → ∀ [NeZero w], ∀ (D : Rectangle w) (axis : Bool) (k : ℕ),
      D.valid → 1 ≤ k → D.axisLength axis ≤ k → D.axisLength axis + 4 * k ≤ w →
      interaction C c (D.normalBox axis k).sites
        (Finset.univ \ ((D.normalBox axis k).sites ∪ D.outerStrips axis k)) ≤
      C₂ * (k + (D.axisLength (!axis) : ℝ) * Real.exp (-c₂ * k)))
    (h : StripSystem O K b R axis V) (hb : 1 ≤ b) (hbK : b ≤ K) (p : Fin M × Fin m) :
    interaction C c ((piece R axis l a p).normalBox (axis p.1) K).sites
        (Finset.univ \ (((piece R axis l a p).normalBox (axis p.1) K).sites ∪
          (piece R axis l a p).outerStrips (axis p.1) K)) ≤
      C₂ * (K + ((pieceRange l a p.2 ((R p.1).axisLength (!axis p.1))).card : ℝ) *
        Real.exp (-c₂ * K)) := by
  set T := pieceRange l a p.2 ((R p.1).axisLength (!axis p.1)) with hT
  rcases T.eq_empty_or_nonempty with he | hne
  · have hbox : ((piece R axis l a p).normalBox (axis p.1) K).sites = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨-, -, j, hj, -⟩ := (mem_piece_normalBox _ _ _ _ _ K x).mp hx
      rw [← hT, he] at hj
      exact Finset.notMem_empty _ hj
    rw [hbox, interaction, Finset.sum_empty, mul_zero]
    positivity
  have hn : (piece R axis l a p).axisLength (axis p.1) = b := by
    rw [piece_axisLength]
    exact (h.valid p.1).2.1
  have ht : (piece R axis l a p).axisLength (!axis p.1) = T.card :=
    piece_axisLength_not _ _ _ _ _
  have hw := (h.valid p.1).2.2
  have hTw : T.card ≤ w := by
    obtain ⟨j, hj⟩ := hne
    have hj' := Finset.mem_Ico.mp hj
    have := length_le h p.1
    rw [hT, pieceRange, Nat.card_Ico]
    omega
  have hpos := hne.card_pos
  have hD : (piece R axis l a p).valid := by
    unfold Rectangle.valid Rectangle.longest
    unfold Rectangle.axisLength at hn ht
    cases hax : axis p.1 <;>
      simp only [hax, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true,
        ite_false] at hn ht ⊢ <;>
      omega
  rw [← ht]
  exact hpiece w h3 _ _ K hD (by omega) (by omega) (by omega)

end SigmaModel.GapStripDensity

public section

namespace SigmaModel

open Gap GapStripDensity

/-- `u.gap.strip`, the factorised density, P2:L5853–5858. -/
theorem GapStripDensity.proof : GapStripDensity.Stmt := by
  intro C c hC hc
  obtain ⟨C₁, c₁, hC₁, -, hcorner⟩ := GapBoundarySum.proof C c hC hc
  obtain ⟨C₂, c₂, hC₂, hc₂, hpiece⟩ := GapPieceInteraction.proof C c hC hc
  refine ⟨C₁ + C₂, c₂, add_pos hC₁ hC₂, hc₂, ?_⟩
  intro X _ v h3 hinc K b M R axis V hb hbK h l a m ha hm U Y U₀
  set B := fun p : Fin M × Fin m =>
    (((R p.1).piece (axis p.1) l a p.2).normalBox (axis p.1) K).sites with hB
  have hYB (p) : Y p ⊆ B p := piece_subset_box K p
  have hBbox (p) : B p ⊆ ((R p.1).normalBox (axis p.1) (2 * K)).sites :=
    (box_subset ha hm K p).trans (normalBox_mono _ _ (by omega))
  have hVB (p) : Disjoint V (B p) := (h.corner p.1).mono_right (hBbox p)
  have hBB (p p') (hp : p ≠ p') : Disjoint (B p) (B p') := box_disjoint h ha hm hp
  have hUB : U = Finset.univ \ (V ∪ Finset.univ.biUnion B) := by
    rw [hB, biUnion_box ha hm K]
  have hstrip : stripSites R V = V ∪ Finset.univ.biUnion Y := by
    rw [stripSites, ← biUnion_piece ha hm]
  have hU₀ (p) : U₀ p ⊆ U := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hx' => ?_⟩
    rcases Finset.mem_union.mp hx' with hV | hbox
    · exact Finset.disjoint_left.mp (h.corner p.1) hV (outer_subset ha hm p hx)
    · obtain ⟨τ, -, hτ⟩ := Finset.mem_biUnion.mp hbox
      exact Finset.disjoint_left.mp (outer_disjoint_box h ha hm p τ) hx hτ
  have hVY : Disjoint V (Finset.univ.biUnion Y) :=
    (Finset.disjoint_biUnion_right _ _ _).mpr fun p _ => (hVB p).mono_right (hYB p)
  have hstripU : Disjoint (stripSites R V) U := by
    rw [hstrip, hUB]
    refine Finset.disjoint_sdiff.mono_left (Finset.union_subset_union_right ?_)
    exact Finset.biUnion_mono fun p _ => hYB p
  refine ⟨⟨hVY, hstrip, hstripU, hU₀, fun p p' hp => (hBB p p' hp).mono (hYB p) (hYB p')⟩,
    fun z => ?_⟩
  -- the density bound with one box for each piece
  let e : Fin (M * m) ≃ Fin M × Fin m := finProdFinEquiv.symm
  have hunion (f : Fin M × Fin m → v.Sites) :
      (Finset.univ.biUnion fun i => f (e i)) = Finset.univ.biUnion f := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact e.exists_congr_left.trans (by simp)
  have hcut := GapCutDensity.proof X v C c hC hc hinc (M * m) (fun i => B (e i))
    (fun i => Y (e i)) (fun i => U₀ (e i)) V (fun i => ⟨hYB _, hVB _⟩)
    (fun i j hij => hBB _ _ (e.injective.ne hij))
  simp only [hunion] at hcut
  rw [← hUB] at hcut
  have hcut' := hcut (fun i => hU₀ _) z
  rw [← hstrip, Equiv.prod_comp e (fun p => v.conditionalDensity (Y p) (U₀ p) z),
    Equiv.sum_comp e (fun p => interaction C c (B p) (Finset.univ \ (B p ∪ U₀ p)))] at hcut'
  refine hcut'.trans ?_
  -- the corner term
  have hV : interaction C c V (Finset.univ \ V) ≤ C₁ * (boundary V).card := by
    have := hcorner v.w h3 V (Finset.univ \ V) Finset.disjoint_sdiff 0 (fun _ _ _ _ => by omega)
    simpa using this
  -- the pieces
  set L := fun σ => (R σ).axisLength (!axis σ) with hL
  have hsum : ∑ p : Fin M × Fin m, interaction C c (B p) (Finset.univ \ (B p ∪ U₀ p)) ≤
      C₂ * (K * (M * m) + Real.exp (-c₂ * K) * ∑ σ, (L σ : ℝ)) := by
    refine (Finset.sum_le_sum fun p _ =>
      piece_interaction_le hC₂.le h3 hpiece h hb hbK p).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add (le_of_eq ?_) ?_) hC₂.le
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      ring
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun σ _ => ?_
      exact_mod_cast sum_card_pieceRange_le l a m (L σ)
  refine (add_le_add hV hsum).trans ?_
  have h₁ : (0 : ℝ) ≤ (boundary V).card := by positivity
  have h₂ : (0 : ℝ) ≤ K * (M * m) + Real.exp (-c₂ * K) * ∑ σ, (L σ : ℝ) := by positivity
  nlinarith only [mul_nonneg hC₁.le h₂, mul_nonneg hC₂.le h₁]

end SigmaModel
