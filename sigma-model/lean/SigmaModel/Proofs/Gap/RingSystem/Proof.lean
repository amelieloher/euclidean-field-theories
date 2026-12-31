module

public import SigmaModel.Statements.Gap.StripParts
public import SigmaModel.Proofs.Gap.RingSystem.Sides
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# `GapRingSystem`: two rings as eight strips and eight corners, P2:L5847–5849

The strip `σ` is the side `σ % 4` of the ring at radius `s` (`σ < 4`) or `t` (`4 ≤ σ`). All sets
are images of integer boxes inside `D_r`, on which the torus coordinates are unique. The boundary
of the corners lies on six coordinate lines of each corner, so `Λ = 192`.
-/

public section

namespace SigmaModel

open Gap

namespace GapRingSystem

variable {w : ℕ} {D : Rectangle w} {r b K s t : ℕ}

/-- The radius of the strip `σ`. -/
private def radius (s t : ℕ) (σ : Fin 8) : ℕ := if σ.val < 4 then s else t

/-- The side of the strip `σ`. -/
private def sideIndex (σ : Fin 8) : Fin 4 := ⟨σ.val % 4, Nat.mod_lt _ (by norm_num)⟩

private theorem ringStrips_eq (σ : Fin 8) :
    D.ringStrips s t b K σ = D.ringSide (radius s t σ) b K (sideIndex σ) := by
  unfold Rectangle.ringStrips radius sideIndex
  split_ifs with h
  · congr 1
    exact Fin.ext (by simp; omega)
  · congr 1
    exact Fin.ext (by simp; omega)

/-- The two radii are admissible and far apart. -/
private structure Pair (w W H r b K s t : ℕ) : Prop where
  inner : Good w W H r b K s
  outer : Good w W H r b K t
  gap : s+b+4*K ≤ t

private theorem Pair.good {W H : ℕ} (g : Pair w W H r b K s t) {u : ℕ} (h : u = s ∨ u = t) :
    Good w W H r b K u := by
  rcases h with rfl | rfl
  exacts [g.inner, g.outer]

private theorem radius_cases (σ : Fin 8) : radius s t σ = s ∨ radius s t σ = t := by
  unfold radius
  split_ifs
  exacts [Or.inl rfl, Or.inr rfl]

private theorem normalBox_strip (g : Pair w D.width D.height r b K s t) (σ : Fin 8) (k : ℕ) :
    ((D.ringStrips s t b K σ).normalBox (ringAxis σ) k).sites =
      side D (radius s t σ) b K (sideIndex σ) k := by
  have h := g.good (radius_cases σ)
  have := h.low
  have := h.thick
  rw [ringStrips_eq]
  exact normalBox_ringSide D (by omega) (by omega) (by omega) (sideIndex σ) k

private theorem sites_strip (g : Pair w D.width D.height r b K s t) (σ : Fin 8) :
    (D.ringStrips s t b K σ).sites = side D (radius s t σ) b K (sideIndex σ) 0 := by
  rw [← normalBox_strip g, normalBox_zero]

private theorem exists_strip (hst : s ≠ t) {u : ℕ} (h : u = s ∨ u = t) (j : Fin 4) :
    ∃ σ : Fin 8, radius s t σ = u ∧ sideIndex σ = j := by
  have := j.isLt
  rcases h with rfl | rfl
  · refine ⟨⟨j.val, by omega⟩, ?_, Fin.ext ?_⟩
    · simp [radius]
    · simp [sideIndex]
  · refine ⟨⟨j.val+4, by omega⟩, ?_, Fin.ext ?_⟩
    · simp [radius]
    · simp [sideIndex, Nat.mod_eq_of_lt this]

/-- The corner sites are the sites of a ring outside its four sides. -/
private theorem mem_corners (g : Pair w D.width D.height r b K s t) (x : Site w w) :
    x ∈ D.ringCorners s t b K ↔
      ∃ u, (u = s ∨ u = t) ∧ x ∈ D.ring u b ∧ ∀ j, x ∉ side D u b K j 0 := by
  have hgap := g.gap
  have := g.inner.thick
  unfold Rectangle.ringCorners
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    not_exists, sites_strip g]
  constructor
  · rintro ⟨hx, hs⟩
    obtain ⟨u, hu, hx⟩ : ∃ u, (u = s ∨ u = t) ∧ x ∈ D.ring u b := by
      rcases hx with hx | hx
      exacts [⟨s, Or.inl rfl, hx⟩, ⟨t, Or.inr rfl, hx⟩]
    refine ⟨u, hu, hx, fun j => ?_⟩
    obtain ⟨σ, h1, h2⟩ := exists_strip (s := s) (t := t) (by omega) hu j
    exact h1 ▸ h2 ▸ hs σ
  · rintro ⟨u, hu, hx, hs⟩
    refine ⟨?_, fun σ hσ => ?_⟩
    · rcases hu with rfl | rfl
      exacts [Or.inl hx, Or.inr hx]
    · by_cases h : radius s t σ = u
      · exact hs _ (h ▸ hσ)
      · refine ring_other (g.good (radius_cases σ)) (Nat.zero_le _) ?_ hx hσ
        rcases radius_cases (s := s) (t := t) σ with e | e <;> omega

private theorem corner_disjoint (g : Pair w D.width D.height r b K s t) (σ : Fin 8) :
    Disjoint (D.ringCorners s t b K) (side D (radius s t σ) b K (sideIndex σ) (2*K)) := by
  have hgap := g.gap
  rw [Finset.disjoint_left]
  intro x hx hσ
  obtain ⟨u, hu, hx, hs⟩ := (mem_corners g x).1 hx
  by_cases h : radius s t σ = u
  · rw [h] at hσ
    exact hs _ (mem_side_zero (g.good hu) hx hσ)
  · refine ring_other (g.good (radius_cases σ)) le_rfl ?_ hx hσ
    rcases radius_cases (s := s) (t := t) σ with e | e <;> omega

private theorem boxes_apart (g : Pair w D.width D.height r b K s t) {σ τ : Fin 8} (h : σ ≠ τ) :
    Disjoint (side D (radius s t σ) b K (sideIndex σ) (2*K))
      (side D (radius s t τ) b K (sideIndex τ) (2*K)) := by
  have hgap := g.gap
  have := g.inner.thick
  by_cases hr : radius s t σ = radius s t τ
  · rw [hr]
    refine side_apart (g.good (radius_cases τ)) (fun hj => h (Fin.ext ?_)) le_rfl
    have hj' : σ.val % 4 = τ.val % 4 := congrArg Fin.val hj
    have := σ.isLt
    have := τ.isLt
    unfold radius at hr
    split_ifs at hr <;> omega
  · rw [Finset.disjoint_left]
    intro x hx hx'
    have mono : ∀ ρ : Fin 8, x ∈ side D (radius s t ρ) b K (sideIndex ρ) (2*K) →
        radius s t ρ = s → ∀ υ : Fin 8, x ∈ side D (radius s t υ) b K (sideIndex υ) (2*K) →
        radius s t υ = t → False := by
      intro ρ hρ es υ hυ et
      rw [es] at hρ
      rw [et] at hυ
      refine Finset.disjoint_left.1 (side_disjoint_expand g.outer (sideIndex υ) le_rfl) hυ
        (expand_mono D ?_ (side_subset g.inner (sideIndex ρ) (2*K) hρ))
      omega
    rcases radius_cases (s := s) (t := t) σ with e | e <;>
      rcases radius_cases (s := s) (t := t) τ with e' | e'
    · exact hr (e.trans e'.symm)
    · exact mono σ hx e τ hx' e'
    · exact mono τ hx' e' σ hx e
    · exact hr (e.trans e'.symm)

/-- A ring lies in `D_r \ D`. -/
private theorem ring_subset_annulus {u : ℕ} (g : Good w D.width D.height r b K u) :
    D.ring u b ⊆ (D.expand r).sites \ D.sites := by
  intro x hx
  have := g.thick
  have := g.low
  have := g.high
  obtain ⟨hout, hin⟩ := Finset.mem_sdiff.1 hx
  refine Finset.mem_sdiff.2 ⟨expand_mono D (by omega) hout, fun h => hin ?_⟩
  have e : D.expand 0 = D := by simp [Rectangle.expand, Prod.mk_zero_zero]
  exact expand_mono D (Nat.zero_le _) (by rwa [e])

private theorem box_subset_annulus {u : ℕ} (g : Good w D.width D.height r b K u) (j : Fin 4) :
    side D u b K j K ⊆ (D.expand r).sites \ D.sites := by
  intro x hx
  have := g.thick
  have := g.low
  have := g.high
  refine Finset.mem_sdiff.2 ⟨expand_mono D (by omega) (side_subset g j K hx), fun h => ?_⟩
  have e : D.expand 0 = D := by simp [Rectangle.expand, Prod.mk_zero_zero]
  exact Finset.disjoint_left.1 (side_disjoint_expand g j (by omega)) hx
    (expand_mono D (Nat.zero_le _) (by rwa [e]))

private theorem system [NeZero w] (g : Pair w D.width D.height r b K s t) :
    StripSystem (Finset.univ \ ((D.expand r).sites \ D.sites)) K b
      (D.ringStrips s t b K) ringAxis (D.ringCorners s t b K) := by
  refine ⟨fun σ => ?_, fun σ => ?_, fun σ τ h => ?_, ?_⟩
  · have h := g.good (radius_cases (s := s) (t := t) σ)
    obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _⟩ := h
    have key : ∀ j : Fin 4, ∀ u, 50*K ≤ u → u+b+50*K ≤ r →
        (D.ringSide u b K j).valid ∧
          (D.ringSide u b K j).axisLength (decide (2 ≤ j.val)) = b := by
      intro j u hu hu'
      fin_cases j <;>
        simp [Rectangle.ringSide, Rectangle.valid, Rectangle.longest, Rectangle.axisLength] <;>
        omega
    rw [ringStrips_eq]
    obtain ⟨h1, h2⟩ := key (sideIndex σ) _ (by assumption) (by assumption)
    exact ⟨h1, h2, by omega⟩
  · rw [normalBox_strip g]
    exact corner_disjoint g σ
  · rw [normalBox_strip g, normalBox_strip g]
    exact boxes_apart g h
  · refine Disjoint.mono_right (c := (D.expand r).sites \ D.sites) ?_ Finset.sdiff_disjoint
    refine Finset.union_subset (fun x hx => ?_) (Finset.biUnion_subset.2 fun σ _ => ?_)
    · obtain ⟨u, hu, hx, -⟩ := (mem_corners g x).1 hx
      exact ring_subset_annulus (g.good hu) hx
    · rw [normalBox_strip g]
      exact box_subset_annulus (g.good (radius_cases σ)) _

private theorem sites_eq [NeZero w] (g : Pair w D.width D.height r b K s t) :
    stripSites (D.ringStrips s t b K) (D.ringCorners s t b K) = D.ring s b ∪ D.ring t b := by
  refine Finset.sdiff_union_of_subset (Finset.biUnion_subset.2 fun σ _ => ?_)
  rw [sites_strip g]
  refine (side_zero_subset_ring (g.good (radius_cases σ)) _).trans ?_
  rcases radius_cases (s := s) (t := t) σ with e | e <;> rw [e]
  exacts [Finset.subset_union_left, Finset.subset_union_right]

/-- The six edge lines of each coordinate, cut to the corners. -/
private def lines (D : Rectangle w) (u b K : ℕ) : Finset (Site w w) :=
  (edges D.width u b K ×ˢ cornerRange D.height u b K ∪
    cornerRange D.width u b K ×ˢ edges D.height u b K).image fun z => pt D.origin z.1 z.2

private theorem card_lines {u : ℕ} (hb : 1 ≤ b) (hbK : b ≤ K) :
    (lines D u b K).card ≤ 96*K := by
  refine Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_product, Finset.card_product]
  refine (Nat.add_le_add
    (Nat.mul_le_mul (card_edges D.width u b K) (card_cornerRange hb hbK))
    (Nat.mul_le_mul (card_cornerRange hb hbK) (card_edges D.height u b K))).trans ?_
  omega

private theorem mem_lines (D : Rectangle w) (u b K : ℕ) {p q : ℤ}
    (h : (p, q) ∈ edges D.width u b K ×ˢ cornerRange D.height u b K ∪
      cornerRange D.width u b K ×ˢ edges D.height u b K) :
    pt D.origin p q ∈ lines D u b K :=
  Finset.mem_image_of_mem (fun z : ℤ × ℤ => pt D.origin z.1 z.2) h

private theorem mem_boundary {S : Finset (Site w w)} {x : Site w w} (h : x ∈ boundary S) :
    x ∈ S ∧ ∃ y, y ∉ S ∧ siteDist x y = 1 := by
  unfold boundary at h
  classical
  exact Finset.mem_filter.1 h

private theorem boundary_subset (g : Pair w D.width D.height r b K s t) :
    boundary (D.ringCorners s t b K) ⊆ lines D s b K ∪ lines D t b K := by
  intro x hx
  obtain ⟨hx, y, hy, hxy⟩ := mem_boundary hx
  obtain ⟨u, hu, hxr, hs⟩ := (mem_corners g x).1 hx
  have hxl : x ∈ lines D u b K := by
    obtain ⟨p, q, e, hp, hq, hin⟩ := corner_coords (g.good hu) hxr hs
    rw [e] at hxy ⊢
    by_contra hl
    have hpe : p ∉ edges D.width u b K := fun h => hl (mem_lines D u b K
      (Finset.mem_union_left _ (Finset.mk_mem_product h hq)))
    have hqe : q ∉ edges D.height u b K := fun h => hl (mem_lines D u b K
      (Finset.mem_union_right _ (Finset.mk_mem_product hp h)))
    obtain ⟨p', q', rfl, h⟩ := neighbour_coords hxy
    have inside : p' ∈ cornerRange D.width u b K ∧ q' ∈ cornerRange D.height u b K ∧
        ¬((-u+1 ≤ p' ∧ p' < D.width+u-1) ∧ (-u+1 ≤ q' ∧ q' < D.height+u-1)) := by
      rcases h with ⟨h, rfl⟩ | ⟨rfl, h⟩
      · obtain ⟨h1, h2⟩ := cornerRange_step hp hpe h
        exact ⟨h1, hq, fun c => hin ⟨h2 c.1, c.2⟩⟩
      · obtain ⟨h1, h2⟩ := cornerRange_step hq hqe h
        exact ⟨hp, h1, fun c => hin ⟨c.1, h2 c.2⟩⟩
    obtain ⟨h1, h2⟩ := corner_mem (g.good hu) inside.1 inside.2.1 inside.2.2
    exact hy ((mem_corners g _).2 ⟨u, hu, h1, h2⟩)
  rw [Finset.mem_union]
  rcases hu with e | e
  · exact Or.inl (e ▸ hxl)
  · exact Or.inr (e ▸ hxl)

private theorem card_boundary (g : Pair w D.width D.height r b K s t) :
    (boundary (D.ringCorners s t b K)).card ≤ 192*K := by
  have h := g.inner.thick
  refine (Finset.card_le_card (boundary_subset g)).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 := card_lines (D := D) (u := s) h.1 h.2
  have h2 := card_lines (D := D) (u := t) h.1 h.2
  omega

private theorem length_le (g : Pair w D.width D.height r b K s t) (σ : Fin 8) :
    (D.ringStrips s t b K σ).axisLength (!ringAxis σ) ≤ D.longest+2*r := by
  have h := g.good (radius_cases (s := s) (t := t) σ)
  have := h.high
  have key : ∀ j : Fin 4, ∀ u ≤ r,
      (D.ringSide u b K j).axisLength (!decide (2 ≤ j.val)) ≤ D.longest+2*r := by
    intro j u hu
    have h1 : D.width ≤ D.longest := le_max_left _ _
    have h2 : D.height ≤ D.longest := le_max_right _ _
    fin_cases j <;> simp [Rectangle.ringSide, Rectangle.axisLength] <;> omega
  rw [ringStrips_eq]
  exact key (sideIndex σ) _ (by omega)

end GapRingSystem

open GapRingSystem in
/-- Two rings as eight strips and eight corners, P2:L5847–5849. -/
theorem GapRingSystem.proof : GapRingSystem.Stmt := by
  refine ⟨192, by omega, ?_⟩
  intro w _ _ D r b K s t hD hw hb hbK hr hrs hst htr
  obtain ⟨hW, hH, -⟩ := hD
  have h1 : D.width ≤ D.longest := le_max_left _ _
  have h2 : D.height ≤ D.longest := le_max_right _ _
  have g : Pair w D.width D.height r b K s t :=
    { inner := ⟨⟨hW, by omega⟩, ⟨hH, by omega⟩, ⟨hb, hbK⟩, by omega, by omega⟩
      outer := ⟨⟨hW, by omega⟩, ⟨hH, by omega⟩, ⟨hb, hbK⟩, by omega, by omega⟩
      gap := by omega }
  exact ⟨system g, sites_eq g, card_boundary g, length_le g⟩

end SigmaModel
