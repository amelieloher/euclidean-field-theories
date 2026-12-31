module

public import SigmaModel.Proofs.Exp.MarkedValue.Geometry
public import SigmaModel.Proofs.Obs.Grid.Geometry

/-!
# Cardinal bounds on assigned sets for MarkedValue (L1566, L1572)
-/

public section

namespace SigmaModel.MarkedValue

open Classical Finset

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {s : StepState n G G'}

private theorem mark_site_bound (hg : X.g.IsLawful) (k : Mark G G') :
    X.T.placeDist (markPlace X.g X.T X.T' k)
      (X.T.sitePlace (markSite X.g X.T X.T' k)) ≤ 2 * X.g.side := by
  have hside : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  rcases k with e | Y | f
  · exact (bond_base_bound X.T e).trans (by linarith)
  · have h := block_base_bound (T := X.T) (T' := X.T') hg Y
    rw [place_symm] at h
    exact h.trans (by linarith)
  · change X.T.placeDist (X.g.coarsePlace (X.T'.lift f.1, f.2))
      (X.T.sitePlace (X.T.blockBase X.g X.T' f.1)) ≤ _
    have h := block_base_bound (T := X.T) (T' := X.T') hg f.1
    rw [place_symm] at h
    exact (place_triangle X.T _ (X.g.blockPlace (X.T'.lift f.1)) _).trans
      (by linarith [coarse_base_bound (T := X.T) (T' := X.T') hg f])

theorem near_count {D : ℝ} (hd : IsSiteDist X.T.dist D) (hD : 0 ≤ D)
    (hg : X.g.IsLawful) (hM : (X.g.side : ℝ) ≤ X.M)
    {α : Type} {d : ℕ} (S : Finset α) (loc : α → Lattice) (f : α → G × Fin d)
    (hinj : Function.Injective f)
    (hloc : ∀ a ∈ S, X.T.placeDist (X.T.sitePlace (f a).1) (loc a) ≤ X.M)
    {t : ℝ} (ht : t ≤ 20) :
    ((S.filter fun a => X.Near s.m t (loc a)).card : ℝ) ≤
      d * D * 24 ^ 2 * (X.M : ℝ) ^ 2 * s.m.card := by
  classical
  have hM' : (1 : ℝ) ≤ X.M := (by exact_mod_cast hg.side_pos : (1 : ℝ) ≤ X.g.side).trans hM
  let P := fun k : Mark G G' => S.filter fun a =>
    X.T.dist (f a).1 (markSite X.g X.T X.T' k) ≤ 23 * X.M
  have hsub : S.filter (fun a => X.Near s.m t (loc a)) ⊆ s.m.biUnion P := by
    intro a ha
    obtain ⟨ha, k, hk, hnear⟩ := mem_filter.mp ha
    refine mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨ha, ?_⟩⟩
    rw [← site_place_dist]
    have h₁ := place_triangle X.T (X.T.sitePlace (f a).1) (loc a)
      (markPlace X.g X.T X.T' k)
    have h₂ := place_triangle X.T (X.T.sitePlace (f a).1) (markPlace X.g X.T X.T' k)
      (X.T.sitePlace (markSite X.g X.T X.T' k))
    linarith [hloc a ha, mark_site_bound hg k,
      mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) X.M)]
  have hcard (k : Mark G G') : ((P k).card : ℝ) ≤ d * D * 24 ^ 2 * (X.M : ℝ) ^ 2 := by
    let B := (P k).image fun a => (f a).1
    have hB := hd.growth (markSite X.g X.T X.T' k) (23 * X.M) B (by positivity) (by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp ha).2)
    have hI : (P k).card ≤ (B ×ˢ (univ : Finset (Fin d))).card :=
      card_le_card_of_injOn f (by
        intro a ha
        exact mem_product.mpr ⟨mem_image.mpr ⟨a, ha, rfl⟩, mem_univ _⟩) hinj.injOn
    rw [card_product, card_univ, Fintype.card_fin] at hI
    have hh : ((P k).card : ℝ) ≤ (B.card : ℝ) * d := by exact_mod_cast hI
    have hq : (1 + 23 * (X.M : ℝ)) ^ 2 ≤ (24 * X.M) ^ 2 :=
      (sq_le_sq₀ (by positivity) (by positivity)).2 (by linarith)
    calc
      _ ≤ _ := hh
      _ ≤ (D * (1 + 23 * X.M) ^ 2) * d :=
        mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _)
      _ ≤ (D * (24 * X.M) ^ 2) * d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hD) (Nat.cast_nonneg _)
      _ = _ := by ring
  have h₁ := card_le_card hsub
  have h₂ : (s.m.biUnion P).card ≤ ∑ k ∈ s.m, (P k).card := card_biUnion_le
  calc
    _ ≤ ∑ k ∈ s.m, ((P k).card : ℝ) := by exact_mod_cast h₁.trans h₂
    _ ≤ ∑ k ∈ s.m, (d * D * 24 ^ 2 * (X.M : ℝ) ^ 2) :=
      sum_le_sum fun k _ => hcard k
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem site_count {D : ℝ} (hd : IsSiteDist X.T.dist D) (hD : 0 ≤ D)
    (hg : X.g.IsLawful) (hM : (X.g.side : ℝ) ≤ X.M)
    (S : Finset G) {t : ℝ} (ht : t ≤ 20) :
    ((S.filter fun x => X.Near s.m t (X.T.sitePlace x)).card : ℝ) ≤
      D * 24 ^ 2 * (X.M : ℝ) ^ 2 * s.m.card := by
  have h := near_count (s := s) hd hD hg hM S X.T.sitePlace (fun x => (x, (0 : Fin 1)))
    (fun _ _ h => congrArg Prod.fst h) (fun x _ => by
      rw [site_place_dist, hd.self]
      positivity) ht
  simpa using h

theorem edge_count {D : ℝ} (hd : IsSiteDist X.T.dist D) (hD : 0 ≤ D)
    (hg : X.g.IsLawful) (hM : (X.g.side : ℝ) ≤ X.M)
    (S : Finset (EdgeOf G)) {t : ℝ} (ht : t ≤ 20) :
    ((S.filter fun e => X.Near s.m t (X.T.bondPlace e)).card : ℝ) ≤
      2 * D * 24 ^ 2 * (X.M : ℝ) ^ 2 * s.m.card := by
  have hside : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  have h := near_count (s := s) hd hD hg hM S X.T.bondPlace id Function.injective_id
    (fun e _ => by
      have hh := bond_base_bound X.T e
      rw [place_symm] at hh
      exact hh.trans (by linarith)) ht
  simpa using h

theorem block_count {D : ℝ} (hd : IsSiteDist X.T.dist D) (hD : 0 ≤ D)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (hM : (X.g.side : ℝ) ≤ X.M)
    (S : Finset G') {t : ℝ} (ht : t ≤ 20) :
    ((S.filter fun Y => X.Near s.m t (X.g.blockPlace (X.T'.lift Y))).card : ℝ) ≤
      D * 24 ^ 2 * (X.M : ℝ) ^ 2 * s.m.card := by
  have hi : Function.Injective (X.T.blockBase X.g X.T') := by
    intro a b h
    have hk : (0 : Lattice) ∈ X.g.block :=
      (ObsGrid.mem_block_iff_index hg _).2 hg.origin
    have ha := LiftFlatScore.blockOf_siteOf hg X.T X.T' hc a hk
    have hb := LiftFlatScore.blockOf_siteOf hg X.T X.T' hc b hk
    change X.T.siteOf X.g X.T' a 0 = X.T.siteOf X.g X.T' b 0 at h
    rw [h, hb] at ha
    exact ha.symm
  have h := near_count (s := s) hd hD hg hM S (fun Y => X.g.blockPlace (X.T'.lift Y))
    (fun Y => (X.T.blockBase X.g X.T' Y, (0 : Fin 1)))
    (fun _ _ h => hi (congrArg Prod.fst h))
    (fun Y _ => (block_base_bound hg Y).trans hM) ht
  simpa using h

end SigmaModel.MarkedValue
