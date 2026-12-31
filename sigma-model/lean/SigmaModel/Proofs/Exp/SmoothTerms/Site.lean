module

public import SigmaModel.Proofs.Exp.SmoothTerms.Geometry
public import SigmaModel.Proofs.Loc.SiteSums.Geometry
public import Mathlib.Analysis.SpecificLimits.Normed

/-! SmoothTerms, L1648–L1652: summation over fine anchors at each load. -/

public section

namespace SigmaModel.ExpSmoothTerms

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

private noncomputable def key (k : InputKey G) : G' × Finset G' :=
  (X.T.blockOf X.g X.T' k.1, blocksOf X.g X.T X.T' k.2.1)

private theorem key_eq (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    {l : G' × Finset G'} {k : InputKey G} (hk : k ∈ inputs X l.1 l.2) :
    key X k = l :=
  Prod.ext (anchor_eq X hg hc hk) (input_data X hk).2.1

private noncomputable def support (k : InputKey G) : Finset G' :=
  X.supp (.term .smooth (key X k).1 (key X k).2 0)

private theorem grouped_sum (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (N : G → Finset G → Finset (EdgeOf G) → ℝ) (t : ℝ) (Y : Finset (G' × Finset G')) :
    ∑ l ∈ Y, Real.exp (t * X.T'.load X.M' (X.supp (.term .smooth l.1 l.2 0))) *
      envelope X N l.1 l.2 =
    ∑ k ∈ Y.biUnion (fun l => inputs X l.1 l.2),
      Real.exp (t * X.T'.load X.M' (support X k)) * N k.1 k.2.1 k.2.2 := by
  rw [Finset.sum_biUnion (fun l _ l' _ hne => input_disjoint X hg hc hne)]
  apply Finset.sum_congr rfl
  intro l hl
  rw [envelope, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [support, key_eq X hg hc hk]

/-- Geometric information used in the sum over input keys. -/
structure ProjectedBounds (C : ℕ) (r : ℕ) (δ : ℝ) : Prop where
  lawful : X.g.IsLawful
  coarse : X.T.IsCoarse X.g X.T'
  smooth : X.F.IsRegular X.T r X.M X.u 32 δ
  scale : 1 ≤ X.M'
  projection : ∀ Q : Finset G, (X.T'.load X.M'
      (wide X.g X.T' X.M 20 (blocksOf X.g X.T X.T' Q)) : ℝ) ≤
      (C : ℝ) * (1 + X.T.load X.M Q / X.g.side)

private theorem input_load {C r : ℕ} {δ : ℝ} (B : ProjectedBounds X C r δ)
    {Y : Finset (G' × Finset G')} {k : InputKey G}
    (hk : k ∈ Y.biUnion (fun l => inputs X l.1 l.2)) :
    (X.T'.load X.M' (support X k) : ℝ) ≤
      (C : ℝ) * (1 + X.T.load X.M k.2.1 / X.g.side) := by
  obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp hk
  rw [support, key_eq X B.lawful B.coarse hl, support_eq X B.smooth B.lawful B.coarse hl]
  exact B.projection _

private theorem anchor_distance {C r : ℕ} {δ : ℝ} (B : ProjectedBounds X C r δ)
    {Y : Finset (G' × Finset G')} {y : G'}
    (hy : ∀ l ∈ Y, y ∈ X.supp (.term .smooth l.1 l.2 0))
    {k : InputKey G} (hk : k ∈ Y.biUnion (fun l => inputs X l.1 l.2)) :
    X.T'.graphDist y (key X k).1 ≤ 3 * X.M' * C * (1 + X.T.load X.M k.2.1) := by
  have hp : y ∈ support X k := by
    obtain ⟨l, hl, hi⟩ := Finset.mem_biUnion.mp hk
    rw [support, key_eq X B.lawful B.coarse hi]
    exact hy l hl
  have hanchor : (key X k).1 ∈ support X k := anchor_mem_support X _ _
  have hdist := LocSiteSums.graphDist_le_of_load X.T'
    (ObsLoads.load_eligible B.scale (support X k)).1 rfl hp hanchor
  have hside : (1 : ℝ) ≤ X.g.side := by exact_mod_cast B.lawful.side_pos
  have hdiv : (X.T.load X.M k.2.1 : ℝ) / X.g.side ≤ X.T.load X.M k.2.1 :=
    div_le_self (Nat.cast_nonneg _) hside
  have hload := (input_load X B hk).trans
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hdiv) (Nat.cast_nonneg C))
  have hload' : X.T'.load X.M' (support X k) ≤ C * (1 + X.T.load X.M k.2.1) := by
    exact_mod_cast hload
  calc
    _ ≤ 3 * (X.M' * X.T'.load X.M' (support X k)) := hdist
    _ ≤ 3 * (X.M' * (C * (1 + X.T.load X.M k.2.1))) := by gcongr
    _ = _ := by ring

private theorem load_price {C r : ℕ} {δ t : ℝ} (B : ProjectedBounds X C r δ)
    (ht : 0 ≤ t) (hC : t * C ≤ 16 * X.g.side)
    {Y : Finset (G' × Finset G')} {k : InputKey G}
    (hk : k ∈ Y.biUnion (fun l => inputs X l.1 l.2)) :
    Real.exp (t * X.T'.load X.M' (support X k)) ≤
      Real.exp (t * C + 16 * X.T.load X.M k.2.1) := by
  apply Real.exp_le_exp.mpr
  have hs : (0 : ℝ) < X.g.side := by exact_mod_cast B.lawful.side_pos
  have hd : t * C / X.g.side ≤ 16 := (div_le_iff₀ hs).mpr hC
  calc
    _ ≤ t * ((C : ℝ) * (1 + X.T.load X.M k.2.1 / X.g.side)) :=
      mul_le_mul_of_nonneg_left (input_load X B hk) ht
    _ = t * C + (t * C / X.g.side) * X.T.load X.M k.2.1 := by ring
    _ ≤ _ := by gcongr

private theorem count_bound {C L : ℕ} (hside : X.g.side ≤ 5 * L)
    (hg : X.g.IsLawful) (hM' : 1 ≤ X.M') (h : ℕ) (y : G') :
    ((X.sites (ExpTail.graphBox X.T' y (3 * X.M' * C * (1 + h)))).card : ℝ) ≤
      ((6 * (C : ℝ) + 1)^2 * (20 * (L : ℝ) + 1)^2) * (X.M' : ℝ)^2 * (1 + h)^2 := by
  have hc := sites_graphBox_card X (3 * X.M' * C * (1 + h)) L hg hside y
  have hb : 1 ≤ (X.M' : ℝ) * (1 + h) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hM')
      (by linarith [Nat.cast_nonneg (α := ℝ) h])
  have he : 2 * (3 * (X.M' : ℝ) * C * (1 + h)) + 1 ≤
      (6 * (C : ℝ) + 1) * X.M' * (1 + h) := by nlinarith
  calc
    _ ≤ (2 * (3 * (X.M' : ℝ) * C * (1 + h)) + 1)^2 * (20 * (L : ℝ) + 1)^2 := by
      exact_mod_cast hc
    _ ≤ ((6 * (C : ℝ) + 1) * X.M' * (1 + h))^2 * (20 * (L : ℝ) + 1)^2 := by
      gcongr
    _ = _ := by ring

/-- The load-dependent factor remaining after the loss of half the input exponential weight. -/
noncomputable def loadSeries : ℝ := ∑' h : ℕ, (1 + (h : ℝ))^2 * Real.exp (-16 * h)

theorem loadSeries_summable :
    Summable (fun h : ℕ => (1 + (h : ℝ))^2 * Real.exp (-16 * h)) := by
  have hh : ‖Real.exp (-16)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    norm_num
  have h0 := summable_pow_mul_geometric_of_norm_lt_one 0 hh
  have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hh).mul_left (2 : ℝ)
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hh
  convert (h0.add h1).add h2 using 1
  ext h
  rw [mul_comm (-16 : ℝ), Real.exp_nat_mul]
  simp only [pow_zero, one_mul, pow_one]
  ring

private theorem layer_weight {C L r : ℕ} {δ t : ℝ}
    (B : ProjectedBounds X C r δ) (ht : 0 ≤ t) (hC : t * C ≤ 16 * X.g.side)
    (hside : X.g.side ≤ 5 * L) (hδ : 0 ≤ δ)
    (N : G → Finset G → Finset (EdgeOf G) → ℝ)
    (hN : ∀ x Q E, 0 ≤ N x Q E) (hb : AnchorBound X.T X.M N δ)
    (Y : Finset (G' × Finset G')) (y : G')
    (hy : ∀ l ∈ Y, y ∈ X.supp (.term .smooth l.1 l.2 0)) (h : ℕ) :
    ∑ k ∈ (Y.biUnion (fun l => inputs X l.1 l.2)).filter
        (fun k => X.T.load X.M k.2.1 = h),
      Real.exp (t * X.T'.load X.M' (support X k)) * N k.1 k.2.1 k.2.2 ≤
    Real.exp (t * C) * ((6 * (C : ℝ) + 1)^2 * (20 * (L : ℝ) + 1)^2) *
      (X.M' : ℝ)^2 * δ * ((1 + (h : ℝ))^2 * Real.exp (-16 * h)) := by
  let S := (Y.biUnion (fun l => inputs X l.1 l.2)).filter
    (fun k => X.T.load X.M k.2.1 = h)
  let A := X.sites (ExpTail.graphBox X.T' y (3 * X.M' * C * (1 + h)))
  have hx (k : InputKey G) (hk : k ∈ S) : k.1 ∈ A := by
    obtain ⟨hk, hh⟩ := Finset.mem_filter.mp hk
    have hd := anchor_distance X B hy hk
    rw [hh] at hd
    apply (Margins.mem_sites_iff_parent X B.lawful B.coarse _ _).mpr
    exact ExpTail.mem_graphBox _ _ _ _ hd
  have hsum := layer_sum X.T X.M N hb S A h hx
    (fun k hk => (Finset.mem_filter.mp hk).2)
  change ∑ k ∈ S, _ ≤ _
  calc
    _ ≤ ∑ k ∈ S, Real.exp (t * C + 16 * h) * N k.1 k.2.1 k.2.2 := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hk, hh⟩ := Finset.mem_filter.mp hk
      have he := load_price X B ht hC hk
      rw [hh] at he
      exact mul_le_mul_of_nonneg_right he (hN _ _ _)
    _ = Real.exp (t * C + 16 * h) * ∑ k ∈ S, N k.1 k.2.1 k.2.2 := by
      rw [Finset.mul_sum]
    _ ≤ Real.exp (t * C + 16 * h) * (A.card * (Real.exp (-32 * h) * δ)) :=
      mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ ≤ Real.exp (t * C + 16 * h) *
        ((((6 * (C : ℝ) + 1)^2 * (20 * (L : ℝ) + 1)^2) * (X.M' : ℝ)^2 *
          (1 + h)^2) * (Real.exp (-32 * h) * δ)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right (count_bound X hside B.lawful B.scale h y)
        (by positivity)
    _ = _ := by
      rw [Real.exp_add, show Real.exp (-16 * (h : ℝ)) =
        Real.exp (16 * h) * Real.exp (-32 * h) by rw [← Real.exp_add]; ring_nf]
      ring

theorem site_bound {C L r : ℕ} {δ t : ℝ}
    (B : ProjectedBounds X C r δ) (ht : 0 ≤ t) (hC : t * C ≤ 16 * X.g.side)
    (hside : X.g.side ≤ 5 * L) (hδ : 0 ≤ δ)
    (N : G → Finset G → Finset (EdgeOf G) → ℝ)
    (hN : ∀ x Q E, 0 ≤ N x Q E) (hb : AnchorBound X.T X.M N δ) :
    SiteLe X.T' X.M' t (fun l : G' × Finset G' => X.supp (.term .smooth l.1 l.2 0))
      (fun l => envelope X N l.1 l.2)
      (Real.exp (t * C) * ((6 * (C : ℝ) + 1)^2 * (20 * (L : ℝ) + 1)^2) *
        (X.M' : ℝ)^2 * δ * loadSeries) := by
  intro y Y hy
  rw [grouped_sum X B.lawful B.coarse N t Y]
  let S := Y.biUnion (fun l => inputs X l.1 l.2)
  let F := S.image (fun k => X.T.load X.M k.2.1)
  let A := Real.exp (t * C) * ((6 * (C : ℝ) + 1)^2 * (20 * (L : ℝ) + 1)^2) *
    (X.M' : ℝ)^2 * δ
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun k hk => Finset.mem_image_of_mem (fun k => X.T.load X.M k.2.1) hk)
    (fun k => Real.exp (t * X.T'.load X.M' (support X k)) * N k.1 k.2.1 k.2.2)]
  calc
    _ ≤ ∑ h ∈ F, A * ((1 + (h : ℝ))^2 * Real.exp (-16 * h)) :=
      Finset.sum_le_sum fun h _ => layer_weight X B ht hC hside hδ N hN hb Y y hy h
    _ = A * ∑ h ∈ F, (1 + (h : ℝ))^2 * Real.exp (-16 * h) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (loadSeries_summable.sum_le_tsum _
      (fun h _ => by positivity)) (by dsimp [A]; positivity)

end SigmaModel.ExpSmoothTerms
