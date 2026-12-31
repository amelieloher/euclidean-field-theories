module

public import SigmaModel.Proofs.Exp.MarkedValue.Geometry
public import SigmaModel.Proofs.Exp.MarkedValue.Tests
public import SigmaModel.Proofs.Lift.FlatScore.BlockMean
public import SigmaModel.Proofs.Loc.Score.GoodGeometry
public import SigmaModel.Proofs.Obs.EdgeLift.Forms

/-!
# Tests inside the buffers for MarkedValue (L1235–L1237, L1566)
-/

public section

namespace SigmaModel.MarkedValue

open Classical Finset
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {X : StepOn 𝕜 n G G'} {s : StepState n G G'}
variable {act : Finset (EdgeOf G)} {A : G' → Option Lattice}

theorem fine_in_region (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : (X.g.side : ℝ) ≤ X.M) (hp : X.IsPlaced s) {e : EdgeOf G}
    (hn : X.Near s.m 14 (X.T.bondPlace e)) : e ∈ X.edges s.B := by
  have hside : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
  have h (x : G) (hd : X.T.placeDist (X.T.bondPlace e) (X.T.sitePlace x) ≤ 1 / 2) :
      x ∈ X.sites s.B := by
    apply site_in_region X s hg hc
    apply block_near_mem X s hg hc hM hp
    obtain ⟨k, hk, hnear⟩ := hn
    refine ⟨k, hk, ?_⟩
    have h₁ := site_parent_bound hg hc x
    have h₂ := place_triangle X.T (X.g.blockPlace (X.T'.lift (X.T.blockOf X.g X.T' x)))
      (X.T.sitePlace x) (markPlace X.g X.T X.T' k)
    have h₃ := place_triangle X.T (X.T.sitePlace x) (X.T.bondPlace e)
      (markPlace X.g X.T X.T' k)
    rw [place_symm X.T (X.T.sitePlace x)] at h₁
    rw [place_symm X.T (X.T.bondPlace e)] at hd
    linarith
  exact mem_filter.mpr ⟨mem_product.mpr ⟨h e.1 (bond_base_bound X.T e), mem_univ _⟩,
    h (X.T.tip e) (bond_tip_bound X.T e)⟩

theorem coarse_in_support (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : (X.g.side : ℝ) ≤ X.M) {k : Mark G G'} {f : EdgeOf G'}
    (hn : X.T.placeDist (X.g.coarsePlace (X.T'.lift f.1, f.2))
      (markPlace X.g X.T X.T' k) ≤ 14 * X.M) :
    f ∈ X.T'.bondsIn (X.supp (StepOn.markLabel k)) := by
  apply mem_filter.mpr
  have h (Y : G') (hd : X.T.placeDist (X.g.coarsePlace (X.T'.lift f.1, f.2))
      (X.g.blockPlace (X.T'.lift Y)) ≤ X.g.side) :
      Y ∈ X.supp (StepOn.markLabel k) := by
    apply block_in_support X hg hc hM
    have h₁ := place_triangle X.T (X.g.blockPlace (X.T'.lift Y))
      (X.g.coarsePlace (X.T'.lift f.1, f.2)) (markPlace X.g X.T X.T' k)
    rw [place_symm X.T (X.g.coarsePlace (X.T'.lift f.1, f.2))] at hd
    linarith
  exact ⟨mem_product.mpr ⟨h f.1 (coarse_base_bound hg f), mem_univ _⟩,
    h (X.T'.tip f) (coarse_tip_bound hg hc f)⟩

theorem is_marked {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀) (hc : X.T.IsCoarse X.g X.T')
    (hM : (X.g.side : ℝ) ≤ X.M) (hu : 0 < X.u) (hWu : 0 < X.W * X.u)
    (hA : ∀ Y k, A Y = some k → k ∈ X.g.block) (hp : X.IsPlaced s)
    (hgood : X.IsGoodAtMarks s)
    (hout : hasOutput s.m → ∀ k ∈ s.m, X.IsTested s (X.supp (StepOn.markLabel k)))
    (ht : X.markTests s act A ≠ 0) : X.IsMarked s A := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e hm
    have hn : X.Near s.m 14 (X.T.bondPlace e) := mark_near X s _ hm 14 (by norm_num)
    exact (fine_test ht hu (fine_in_region hg.lawful hc hM hp hn) hn).1 hm
  · exact fun e he hm hn => (fine_test ht hu he hn).2 hm
  · intro Y hm
    have hn : X.Near s.m 14 (X.g.blockPlace (X.T'.lift Y)) :=
      mark_near X s _ hm 14 (by norm_num)
    have hY := block_near_mem X s hg.lawful hc hM hp (near_mono X s (by norm_num) hn)
    exact (block_test ht hWu hY hn).2.1 hm
  · exact fun Y hY hm hn => (block_test ht hWu hY hn).2.2 hm
  · exact fun Y hY hn => chosen_direction hg hA (block_test ht hWu hY hn).1
  · intro f hf hn
    obtain ⟨k, hk, hd⟩ := hn
    have hloc := coarse_in_support hg.lawful hc hM hd
    split_ifs with h
    · exact hout h k hk f hloc
    · exact (hgood k hk f hloc (fun hm => h ⟨f, hm⟩)).le

theorem near_transfer {a b : Lattice} {r t : ℝ}
    (h : X.Near s.m r a) (hd : X.T.placeDist b a ≤ (t - r) * X.M) :
    X.Near s.m t b := by
  obtain ⟨k, hk, hr⟩ := h
  refine ⟨k, hk, ?_⟩
  have htri := place_triangle X.T b a (markPlace X.g X.T X.T' k)
  linarith

theorem near_site_block (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (Y : G')
    {j : Lattice} (hj : j ∈ X.g.block) :
    X.T.placeDist (X.T.sitePlace (X.T.siteOf X.g X.T' Y j))
      (X.g.blockPlace (X.T'.lift Y)) ≤ X.g.side := by
  simpa only [LiftFlatScore.blockOf_siteOf hg X.T X.T' hc Y hj] using
    site_parent_bound hg hc (X.T.siteOf X.g X.T' Y j)

theorem block_fine_bound (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (Y : G')
    {j : Lattice} (hj : j ∈ X.g.block) (i : Fin 2) :
    X.T.placeDist (X.T.bondPlace (X.T.siteOf X.g X.T' Y j, i))
      (X.g.blockPlace (X.T'.lift Y)) ≤ X.g.side + 1 / 2 := by
  have h := place_triangle X.T (X.T.bondPlace (X.T.siteOf X.g X.T' Y j, i))
    (X.T.sitePlace (X.T.siteOf X.g X.T' Y j)) (X.g.blockPlace (X.T'.lift Y))
  linarith [near_site_block hg hc Y hj, bond_base_bound X.T (X.T.siteOf X.g X.T' Y j, i)]

private theorem block_diameter {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀)
    (Y : G') (hu : 0 ≤ X.u)
    (hshort : ∀ a ∈ X.g.block, ∀ i, a + unitStep i ∈ X.g.block →
      ‖X.T.diff s.q (X.T.siteOf X.g X.T' Y a, i)‖ ≤ X.u)
    {j k : Lattice} (hj : j ∈ X.g.block) (hk : k ∈ X.g.block) :
    ‖(s.q (X.T.siteOf X.g X.T' Y j) : Amb n) - s.q (X.T.siteOf X.g X.T' Y k)‖ ≤
      A₀ 0 * X.g.side * X.u := by
  let f : Lattice → Amb n := fun a => s.q (X.T.siteOf X.g X.T' Y a)
  obtain ⟨m, v, hm, h₀, h₁, hv, hs⟩ := hg.path k hk j hj
  have hforward (a b : Lattice) (ha : a ∈ X.g.block) (hb : b ∈ X.g.block)
      (i : Fin 2) (h : b - a = unitStep i) : ‖f b - f a‖ ≤ X.u := by
    have e : a + unitStep i = b := by rw [← h]; abel
    have ht : X.T.tip (X.T.siteOf X.g X.T' Y a, i) = X.T.siteOf X.g X.T' Y b := by
      change X.T.proj (X.g.mat *ᵥ X.T'.lift Y + a) + X.T.proj (unitStep i) = _
      rw [← map_add, add_assoc, e]
      rfl
    have hh := hshort a ha i (e.symm ▸ hb)
    change ‖(s.q (X.T.tip (X.T.siteOf X.g X.T' Y a, i)) : Amb n) -
      s.q (X.T.siteOf X.g X.T' Y a)‖ ≤ _ at hh
    rw [ht] at hh
    exact hh
  have hback (a b : Lattice) (ha : a ∈ X.g.block) (hb : b ∈ X.g.block)
      (i : Fin 2) (h : b - a = -unitStep i) : ‖f b - f a‖ ≤ X.u := by
    rw [norm_sub_rev]
    exact hforward b a hb ha i (by rw [← neg_sub, h, neg_neg])
  have hstep (r : ℕ) (hr : r < m) : dist (f (v r)) (f (v (r + 1))) ≤ X.u := by
    rw [dist_eq_norm_sub, norm_sub_rev]
    have ha := hv r hr.le
    have hb := hv (r + 1) hr
    rcases (ObsEdgeLift.stepNorm_eq_one _).mp (hs r hr) with h | h | h | h
    · exact hforward _ _ ha hb 0 h
    · exact hback _ _ ha hb 0 h
    · exact hforward _ _ ha hb 1 h
    · exact hback _ _ ha hb 1 h
  have ht := dist_le_range_sum_dist (f ∘ v) m
  simp only [Function.comp_apply, h₀, h₁, dist_eq_norm_sub] at ht
  rw [norm_sub_rev] at ht
  refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hm hu))
  calc
    _ ≤ ∑ _r ∈ Finset.range m, X.u := by
      apply Finset.sum_le_sum
      intro r hr
      simpa only [dist_eq_norm_sub] using hstep r (Finset.mem_range.mp hr)
    _ = _ := by simp

private theorem mean_near {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀) (Y : G')
    (k : Lattice) {D : ℝ} (hD : D ≤ 1 / 4)
    (hdiam : ∀ j ∈ X.g.block, ‖(s.q (X.T.siteOf X.g X.T' Y j) : Amb n) -
      s.q (X.T.siteOf X.g X.T' Y k)‖ ≤ D) :
    let v := X.g.mean fun j => (s.q (X.T.siteOf X.g X.T' Y j) : Amb n)
    3 / 4 ≤ ‖v‖ ∧ ‖‖v‖⁻¹ • v - s.q (X.T.siteOf X.g X.T' Y k)‖ ≤ 2 * D := by
  dsimp only
  let v := X.g.mean fun j => (s.q (X.T.siteOf X.g X.T' Y j) : Amb n)
  let z : Amb n := s.q (X.T.siteOf X.g X.T' Y k)
  have hz : ‖z‖ = 1 := by simp [z]
  have hv : ‖v - z‖ ≤ D := LocScore.blockMean_distance_bound X.g hg _ _ hdiam
  have ha := abs_norm_sub_norm_le v z
  rw [hz] at ha
  have hlow : 3 / 4 ≤ ‖v‖ := by linarith [(abs_le.mp ha).1]
  have hpos : 0 < ‖v‖ := by linarith
  have hdiff : ‖‖v‖⁻¹ • v - v‖ = |‖v‖ - 1| := by
    rw [show ‖v‖⁻¹ • v - v = (‖v‖⁻¹ - 1) • v by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs]
    calc
      _ = |‖v‖⁻¹ - 1| * |‖v‖| := by rw [abs_of_nonneg hpos.le]
      _ = _ := by rw [← abs_mul, sub_mul, inv_mul_cancel₀ hpos.ne', one_mul, abs_sub_comm]
  refine ⟨hlow, ?_⟩
  have h := norm_add_le (‖v‖⁻¹ • v - v) (v - z)
  rw [sub_add_sub_cancel, hdiff] at h
  linarith

theorem block_parent_small {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀)
    (hM : (X.g.side : ℝ) ≤ X.M) (hc : X.T.IsCoarse X.g X.T')
    (hu : 0 < X.u) (hWu : 0 < X.W * X.u) {C : ℝ} (hC : A₀ 0 * X.g.side ≤ C)
    (hD : C * X.u ≤ 1 / 4) (ht : X.markTests s act A ≠ 0)
    (hp : X.IsPlaced s) (Y : G') (hn : X.Near s.m 10 (X.g.blockPlace (X.T'.lift Y)))
    (hfar : ¬ X.Near s.m 1 (X.g.blockPlace (X.T'.lift Y))) (hM' : 4 * (X.g.side : ℝ) ≤ X.M) :
    A Y = none ∧ ∀ k ∈ X.g.block,
      ‖(s.q (X.T.siteOf X.g X.T' Y k) : Amb n) - s.V Y‖ ≤ (2 * C + 2 * X.W) * X.u := by
  have hm : Sum.inr (Sum.inl Y) ∉ s.m := fun h =>
    hfar (mark_near X s _ h 1 (by norm_num))
  have hshort (a : Lattice) (ha : a ∈ X.g.block) (i : Fin 2)
      (_hb : a + unitStep i ∈ X.g.block) :
      ‖X.T.diff s.q (X.T.siteOf X.g X.T' Y a, i)‖ ≤ X.u := by
    let e := (X.T.siteOf X.g X.T' Y a, i)
    have hb := block_fine_bound hg.lawful hc Y ha i
    have hside : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.lawful.side_pos
    have hne : X.Near s.m 14 (X.T.bondPlace e) := near_transfer hn (by dsimp [e]; linarith)
    have hme : Sum.inl e ∉ s.m := by
      intro h
      apply hfar
      have hzero : X.Near s.m 0 (X.T.bondPlace e) := mark_near X s _ h 0 le_rfl
      have hb' := hb
      rw [place_symm] at hb'
      exact near_transfer hzero (by dsimp [e]; linarith)
    exact ((fine_test ht hu (fine_in_region hg.lawful hc hM hp hne) hne).2 hme).trans
      (by linarith)
  have hdiam (j k : Lattice) (hj : j ∈ X.g.block) (hk : k ∈ X.g.block) :=
    (block_diameter hg Y hu.le hshort hj hk).trans (mul_le_mul_of_nonneg_right hC hu.le)
  have h0 : (0 : Lattice) ∈ X.g.block := (ObsGrid.mem_block_iff_index hg.lawful _).2
    hg.lawful.origin
  have hmean := (mean_near hg Y 0 hD (fun j hj => hdiam j 0 hj h0)).1
  have hn' := near_mono X s (show (10 : ℝ) ≤ 14 by norm_num) hn
  have hY := block_near_mem X s hg.lawful hc hM hp (near_mono X s (by norm_num) hn')
  have ht' := block_test ht hWu hY hn'
  have hchoice : A Y = none := by
    cases he : A Y with
    | none => rfl
    | some k =>
      exfalso
      apply ht'.1
      have hsel : selector ‖X.g.mean (fun j => (s.q (X.T.siteOf X.g X.T' Y j) : Amb n))‖ = 1 := by
        unfold selector
        rw [ite_eq_right (by linarith : ¬ ‖X.g.mean (fun j =>
          (s.q (X.T.siteOf X.g X.T' Y j) : Amb n))‖ ≤ 1 / 2), ite_eq_left hmean]
      simp [StepOn.choiceWeight, he, hsel]
  refine ⟨hchoice, fun k hk => ?_⟩
  have h := (mean_near hg Y k hD (fun j hj => hdiam j k hj hk)).2
  have hobs := ht'.2.2 hm
  rw [StepOn.chosen, hchoice] at hobs
  have ht := norm_sub_le
    ((s.q (X.T.siteOf X.g X.T' Y k) : Amb n) -
      ‖X.g.mean (fun j => (s.q (X.T.siteOf X.g X.T' Y j) : Amb n))‖⁻¹ •
        X.g.mean (fun j => (s.q (X.T.siteOf X.g X.T' Y j) : Amb n)))
    ((s.V Y : Amb n) - ‖X.g.mean (fun j => (s.q (X.T.siteOf X.g X.T' Y j) : Amb n))‖⁻¹ •
        X.g.mean (fun j => (s.q (X.T.siteOf X.g X.T' Y j) : Amb n)))
  rw [sub_sub_sub_cancel_right] at ht
  rw [norm_sub_rev] at h
  change ‖(s.V Y : Amb n) - ‖X.g.mean (fun j =>
    (s.q (X.T.siteOf X.g X.T' Y j) : Amb n))‖⁻¹ •
      X.g.mean (fun j => (s.q (X.T.siteOf X.g X.T' Y j) : Amb n))‖ ≤ _ at hobs
  calc
    _ ≤ _ := ht
    _ ≤ _ := add_le_add h hobs
    _ = _ := by ring

def rowBlock (X : StepOn 𝕜 n G G') : RowOf G ⊕ G' → G' :=
  Sum.elim (fun h => X.T.blockOf X.g X.T' h.2.1) id

abbrev rowPos (X : StepOn 𝕜 n G G') (h : RowOf G ⊕ G') :=
  rowPlace X.g X.T X.T' (Sum.map Prod.snd id h)

theorem row_at (h : RowOf G ⊕ G') : X.IsRowAt h (rowBlock X h) := by
  cases h <;> simp [rowBlock, StepOn.IsRowAt]

theorem row_block_bound (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (h : RowOf G ⊕ G') :
    X.T.placeDist (X.g.blockPlace (X.T'.lift (rowBlock X h))) (rowPos X h) ≤
      2 * X.g.side := by
  cases h with
  | inl h =>
    change X.T.placeDist (X.g.blockPlace (X.T'.lift (X.T.blockOf X.g X.T' h.2.1)))
      (X.T.bondPlace h.2) ≤ _
    refine (place_triangle X.T _ (X.T.sitePlace h.2.1) _).trans ?_
    have h₁ := site_parent_bound hg hc h.2.1
    rw [place_symm X.T (X.T.sitePlace h.2.1)] at h₁
    have h₂ := bond_base_bound X.T h.2
    rw [place_symm X.T (X.T.bondPlace h.2)] at h₂
    have hside : (1 : ℝ) ≤ X.g.side := by exact_mod_cast hg.side_pos
    linarith
  | inr Y =>
    change X.T.placeDist (X.g.blockPlace (X.T'.lift Y)) (X.g.blockPlace (X.T'.lift Y)) ≤ _
    refine (place_bound_zero X.T _ _).trans ?_
    simp [euclNorm]

theorem row_far {h : RowOf G ⊕ G'} (hh : h ∈ X.rows s.B s.m) :
    ¬ X.Near s.m (5 / 2) (rowPos X h) := (mem_filter.mp hh).2

theorem row_near_blocks (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 20 * (X.g.side : ℝ) ≤ X.M) (h : RowOf G ⊕ G')
    (hh : h ∈ X.rows s.B s.m) (hn : X.Near s.m 5 (rowPos X h))
    {Y : G'} (hY : Y ∈ wide X.g X.T' X.M 1 {rowBlock X h}) :
    X.Near s.m 10 (X.g.blockPlace (X.T'.lift Y)) ∧
      ¬ X.Near s.m 1 (X.g.blockPlace (X.T'.lift Y)) := by
  have hb := (wide_mem_iff hg hc X.M 1 (by norm_num) Y (rowBlock X h)).mp hY
  have hd := row_block_bound hg hc h
  have hd' := place_triangle X.T (X.g.blockPlace (X.T'.lift Y))
    (X.g.blockPlace (X.T'.lift (rowBlock X h))) (rowPos X h)
  refine ⟨near_transfer hn (by linarith), fun hf => row_far hh ?_⟩
  rw [place_symm X.T (X.g.blockPlace (X.T'.lift Y)) (rowPos X h)] at hd'
  exact near_transfer hf (by linarith)

theorem row_wide_good (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hM : 20 * (X.g.side : ℝ) ≤ X.M) (h : RowOf G ⊕ G')
    (hn : X.Near s.m 5 (rowPos X h)) (hp : X.IsPlaced s) (hgood : X.IsGoodAtMarks s) :
    let U := wide X.g X.T' X.M 1 {rowBlock X h}
    U ⊆ s.B ∧ X.IsGood s U := by
  intro U
  obtain ⟨k, hk, hd⟩ := hn
  have hside : (X.g.side : ℝ) ≤ X.M := by linarith [Nat.cast_nonneg (α := ℝ) X.g.side]
  have hsub : U ⊆ X.supp (StepOn.markLabel k) := by
    intro Y hY
    apply block_in_support X hg hc hside
    have hb := (wide_mem_iff hg hc X.M 1 (by norm_num) Y (rowBlock X h)).mp hY
    have h₁ := row_block_bound hg hc h
    have h₂ := place_triangle X.T (X.g.blockPlace (X.T'.lift Y))
      (X.g.blockPlace (X.T'.lift (rowBlock X h))) (rowPos X h)
    have h₃ := place_triangle X.T (X.g.blockPlace (X.T'.lift Y)) (rowPos X h)
      (markPlace X.g X.T X.T' k)
    linarith
  refine ⟨hsub.trans (hp k hk), fun f hf hfm => hgood k hk f ?_ hfm⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hsub (mem_product.mp (mem_filter.mp hf).1).1,
    mem_univ _⟩, hsub (mem_filter.mp hf).2⟩

theorem row_chart_support {A₀ : ℕ → ℝ} (hg : X.g.IsRegular A₀) (hc : X.T.IsCoarse X.g X.T')
    (hM : 20 * (X.g.side : ℝ) ≤ X.M) (hu : 0 < X.u) (hWu : 0 < X.W * X.u)
    {C : ℝ} (hC : A₀ 0 * X.g.side ≤ C) (hD : C * X.u ≤ 1 / 4)
    (hKc : 2 * C + 2 * X.W < X.Kc) (ht : X.markTests s act A ≠ 0)
    (hp : X.IsPlaced s) (h : RowOf G ⊕ G') (hh : h ∈ X.rows s.B s.m)
    (hn : X.Near s.m 5 (rowPos X h)) :
    let U := wide X.g X.T' X.M 1 {rowBlock X h}
    (∀ Y ∈ U, A Y = none) ∧
      ∀ x, X.T.blockOf X.g X.T' x ∈ U → X.turnSq s.V s.q x < (X.Kc * X.u) ^ 2 := by
  intro U
  have hside : 0 ≤ (X.g.side : ℝ) := Nat.cast_nonneg _
  have hb (Y : G') (hY : Y ∈ U) :=
    block_parent_small hg (by linarith) hc hu hWu hC hD ht hp Y
      (row_near_blocks hg.lawful hc hM h hh hn hY).1
      (row_near_blocks hg.lawful hc hM h hh hn hY).2
      (by linarith)
  refine ⟨fun Y hY => (hb Y hY).1, fun x hx => ?_⟩
  obtain ⟨⟨Y, j⟩, hj⟩ := (ObsEnergy.blockSiteEquiv hg.lawful hc).surjective x
  rw [ObsEnergy.blockSiteEquiv_apply] at hj
  have hY := LiftFlatScore.blockOf_siteOf hg.lawful X.T X.T' hc Y j.property
  rw [← hj, hY] at hx
  have hsmall := (hb Y hx).2 j j.property
  have hc' := hsmall.trans_lt (mul_lt_mul_of_pos_right hKc hu)
  rw [← hj, StepOn.turnSq, StepOn.parent, hY]
  exact (sq_lt_sq₀ (norm_nonneg _) (le_of_lt ((norm_nonneg _).trans_lt hc'))).2 hc'

end SigmaModel.MarkedValue
