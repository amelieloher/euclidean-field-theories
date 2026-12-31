module

public import SigmaModel.Proofs.Cost.Separation.Partition
public import SigmaModel.Proofs.Cluster.Routing.ArcSupport
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Geometry for ScreenPairScore, L5918–L5924 and L5943. -/

public section

namespace SigmaModel.ScreenPairScore

open Bg.PathGeometry ScreenRouting

variable {t w : ℕ}

private theorem cast_abs_bound {p : ℕ} (z : ℤ) :
    (z : ZMod p).valMinAbs.natAbs ≤ z.natAbs := by
  rcases eq_zero_or_neZero p with rfl | hp
  · rfl
  · exact ZMod.natAbs_min_of_le_div_two p _ z (ZMod.coe_valMinAbs _)
      (ZMod.natAbs_valMinAbs_le _)

/-- The diameter bound for a square, also for planar and mixed periods. -/
theorem square_maxDist {s : ℕ} {a x y : Site t w}
    (hx : x ∈ square a s) (hy : y ∈ square a s) : siteMaxDist x y ≤ s := by
  simp only [square, Finset.mem_image, Prod.exists, Finset.mem_product,
    Finset.mem_range] at hx hy
  obtain ⟨i, j, ⟨hi, hj⟩, rfl⟩ := hx
  obtain ⟨k, l, ⟨hk, hl⟩, rfl⟩ := hy
  simp only [siteMaxDist, Prod.fst_add, Prod.snd_add, add_sub_add_left_eq_sub]
  apply max_le
  · have he : ((i : ZMod t) - k) = (((i : ℤ) - k : ℤ) : ZMod t) := by push_cast; rfl
    rw [he]
    exact (cast_abs_bound _).trans (by omega)
  · have he : ((j : ZMod w) - l) = (((j : ℤ) - l : ℤ) : ZMod w) := by push_cast; rfl
    rw [he]
    exact (cast_abs_bound _).trans (by omega)

/-- Cardinality of a clipped maximum-distance ball in any lattice quotient. -/
theorem clipped_ball_card (X : Finset (Site t w)) (x : Site t w) (r : ℕ) :
    (X.filter fun y => siteMaxDist x y ≤ r).card ≤ (2 * r + 1) ^ 2 := by
  classical
  have hsub : X.filter (fun y => siteMaxDist x y ≤ r) ⊆
      ((Finset.Icc (-r : ℤ) r) ×ˢ (Finset.Icc (-r : ℤ) r)).image
        (fun p => x - ((p.1 : ZMod t), (p.2 : ZMod w))) := by
    intro y hy
    have h := (Finset.mem_filter.mp hy).2
    simp only [siteMaxDist, max_le_iff] at h
    refine Finset.mem_image.mpr ⟨((x.1 - y.1).valMinAbs, (x.2 - y.2).valMinAbs), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_Icc]
      omega
    · ext <;> simp
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Int.card_Icc, sq]
  have : ((r : ℤ) + 1 - -r).toNat = 2 * r + 1 := by omega
  rw [this]

/-- An embedded square has its stated number of sites. -/
theorem square_card {s : ℕ} (ht : t = 0 ∨ s ≤ t) (hw : w = 0 ∨ s ≤ w)
    (a : Site t w) : (square a s).card = s ^ 2 := by
  have hval {p i : ℕ} (hp : p = 0 ∨ s ≤ p) (hi : i < s) :
      ((i : ZMod p)).val = i := by
    rcases hp with rfl | hp
    · exact Int.natAbs_natCast i
    · exact ZMod.val_natCast_of_lt (hi.trans_le hp)
  rw [square, Finset.card_image_iff.mpr ?_, Finset.card_product, Finset.card_range, sq]
  intro ij hij uv huv he
  rcases ij with ⟨i, j⟩
  rcases uv with ⟨u, v⟩
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hij huv
  have e₁ := congrArg (fun x : Site t w => (x.1 - a.1).val) he
  have e₂ := congrArg (fun x : Site t w => (x.2 - a.2).val) he
  exact Prod.ext (by simpa [hval ht hij.1, hval ht huv.1] using e₁)
    (by simpa [hval hw hij.2, hval hw huv.2] using e₂)

/-- The elementary properties of one tile in the forward chart. -/
theorem tile_geometry {L k j : ℕ} (hL : 2 ≤ L) (hj : j ≤ k)
    (hb : IsScreenBox t w (L ^ k)) (a : Site t w)
    {D : Finset (Site t w)} (hD : D ∈ screenTiles (square a (L ^ k)) a (L ^ j)) :
    D ⊆ square a (L ^ k) ∧ D.card = (L ^ j) ^ 2 ∧
      (∀ x ∈ D, costCell a (L ^ j) x = D) ∧
      (∀ x ∈ D, ∀ y ∈ D, siteMaxDist x y ≤ L ^ j) := by
  have ht : t = 0 ∨ L ^ k ≤ t := hb.2.1.imp id (fun h => by omega)
  have hw : w = 0 ∨ L ^ k ≤ w := hb.2.2.imp id (fun h => by omega)
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hD
  have h := (CostLevelPartition.proof L t w (L ^ k) k hL hb.1 (dvd_refl _) ht hw a).1 j hj z hz
  have hs : L ^ j ≤ L ^ k := Nat.pow_le_pow_right (by omega) hj
  refine ⟨h.2.1, ?_, h.2.2.2, ?_⟩
  · unfold costCell
    exact square_card (ht.imp id (hs.trans ·)) (hw.imp id (hs.trans ·)) _
  · intro x hx y hy
    unfold costCell at hx hy
    exact square_maxDist hx hy

/-- The enlargement within the original box used at L5918. -/
@[expose] def enlarge (X D : Finset (Site t w)) (s : ℕ) : Finset (Site t w) :=
  X.filter fun x => ∃ y ∈ D, siteMaxDist x y ≤ s

theorem dist_le_twice_max (x y : Site t w) : siteDist x y ≤ 2 * siteMaxDist x y := by
  unfold siteDist siteMaxDist
  omega

/-- The tile and its enlargement are inside the hole, including a one-bond collar. -/
theorem enlargement_hole {X D : Finset (Site t w)} {s r : ℕ}
    (hs : 0 < s) (hsr : s ≤ r) {y : Site t w} (hy : y ∈ D)
    (hdiam : ∀ x ∈ D, ∀ z ∈ D, siteMaxDist x z ≤ s)
    (hmargin : ∀ x ∉ X, (10 * r : ℕ) ≤ siteDist y x) :
    (∀ x, (∃ z ∈ D, siteMaxDist x z ≤ s) → x ∈ X) ∧
    D ⊆ enlarge X D s ∧
    (∀ x ∈ enlarge X D s, siteMaxDist y x ≤ 2 * s) ∧
    (∀ x ∈ enlarge X D s, ∀ z, siteDist x z ≤ 1 →
      z ∈ screenBall X y (8 * (r : ℝ))) := by
  have hnear (x : Site t w) (hx : ∃ z ∈ D, siteMaxDist x z ≤ s) :
      siteMaxDist y x ≤ 2 * s := by
    obtain ⟨z, hz, hzx⟩ := hx
    have h := maxDist_triangle y z x
    rw [maxDist_comm z x] at h
    have := hdiam y hy z hz
    omega
  have hin (x : Site t w) (hx : siteMaxDist y x ≤ 2 * s + 1) : x ∈ X := by
    by_contra hn
    have h := hmargin x hn
    have h' := dist_le_twice_max y x
    omega
  refine ⟨fun x hx => hin x ((hnear x hx).trans (by omega)), ?_, ?_, ?_⟩
  · intro x hx
    have he : ∃ z ∈ D, siteMaxDist x z ≤ s :=
      ⟨x, hx, by simp [siteMaxDist]⟩
    exact Finset.mem_filter.mpr ⟨hin x ((hnear x he).trans (by omega)), he⟩
  · intro x hx
    exact hnear x (Finset.mem_filter.mp hx).2
  · intro x hx z hz
    have hd := maxDist_triangle y x z
    have h := hnear x (Finset.mem_filter.mp hx).2
    have hd' := maxDist_le_dist x z
    have hz' : siteMaxDist y z ≤ 2 * s + 1 := by omega
    refine Finset.mem_filter.mpr ⟨hin z hz', ?_⟩
    exact_mod_cast (show siteMaxDist y z ≤ 8 * r by omega)

/-- Linear taper from a nonempty tile. -/
@[expose] noncomputable def tileCutoff (D : Finset (Site t w)) (hD : D.Nonempty)
    (s : ℕ) (x : Site t w) : ℝ :=
  max 0 (1 - ((D.inf' hD (siteMaxDist x) : ℕ) : ℝ) / s)

theorem tileCutoff_range (D : Finset (Site t w)) (hD : D.Nonempty) (s : ℕ)
    (x : Site t w) : 0 ≤ tileCutoff D hD s x ∧ tileCutoff D hD s x ≤ 1 := by
  unfold tileCutoff
  exact ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩

theorem tileCutoff_one (D : Finset (Site t w)) (hD : D.Nonempty) (s : ℕ)
    {x : Site t w} (hx : x ∈ D) : tileCutoff D hD s x = 1 := by
  have h := Finset.inf'_le (siteMaxDist x) hx
  have he : siteMaxDist x x = 0 := by simp [siteMaxDist]
  rw [he] at h
  simp [tileCutoff, Nat.eq_zero_of_le_zero h]

theorem tileCutoff_witness {D : Finset (Site t w)} (hD : D.Nonempty) {s : ℕ}
    (hs : 0 < s) {x : Site t w} (hx : tileCutoff D hD s x ≠ 0) :
    ∃ y ∈ D, siteMaxDist x y < s := by
  have hpos := lt_of_le_of_ne (tileCutoff_range D hD s x).1 hx.symm
  unfold tileCutoff at hpos
  have h : 0 < 1 - ((D.inf' hD (siteMaxDist x) : ℕ) : ℝ) / s := by
    simpa only [lt_max_iff, lt_irrefl, false_or] using hpos
  obtain ⟨y, hy, he⟩ := Finset.exists_mem_eq_inf' hD (siteMaxDist x)
  refine ⟨y, hy, ?_⟩
  have h' : ((D.inf' hD (siteMaxDist x) : ℕ) : ℝ) < s :=
    (div_lt_one (by exact_mod_cast hs)).mp (by linarith)
  exact_mod_cast (show (siteMaxDist x y : ℝ) < s by rw [← he]; exact h')

theorem tileCutoff_lipschitz (D : Finset (Site t w)) (hD : D.Nonempty) {s : ℕ}
    (hs : 0 < s) (x y : Site t w) :
    |tileCutoff D hD s x - tileCutoff D hD s y| ≤ (siteMaxDist x y : ℝ) / s := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hdist (a b : Site t w) :
      D.inf' hD (siteMaxDist a) ≤ D.inf' hD (siteMaxDist b) + siteMaxDist a b := by
    obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_inf' hD (siteMaxDist b)
    rw [he, add_comm]
    exact (Finset.inf'_le _ hz).trans (maxDist_triangle _ _ _)
  have hxy : ((D.inf' hD (siteMaxDist x) : ℕ) : ℝ) ≤
      ((D.inf' hD (siteMaxDist y) : ℕ) : ℝ) + siteMaxDist x y := by exact_mod_cast hdist x y
  have hyx : ((D.inf' hD (siteMaxDist y) : ℕ) : ℝ) ≤
      ((D.inf' hD (siteMaxDist x) : ℕ) : ℝ) + siteMaxDist x y := by
    rw [maxDist_comm x y]
    exact_mod_cast hdist y x
  have hm (a b c : ℝ) (hc : 0 ≤ c) (h : a - b ≤ c) : max 0 a - max 0 b ≤ c := by
    rcases le_or_gt a 0 with ha | ha
    · rw [max_eq_left ha]
      linarith [le_max_left (0 : ℝ) b]
    · rw [max_eq_right ha.le]
      linarith [le_max_right (0 : ℝ) b]
  unfold tileCutoff
  rw [abs_sub_le_iff]
  constructor
  · apply hm _ _ _ (by positivity)
    rw [sub_sub_sub_cancel_left]
    rw [← sub_div, div_le_div_iff_of_pos_right hs']
    linarith
  · apply hm _ _ _ (by positivity)
    rw [sub_sub_sub_cancel_left]
    rw [← sub_div, div_le_div_iff_of_pos_right hs']
    linarith

/-- Packing bound for the support of cutoffs on disjoint equal squares. -/
theorem cutoff_overlap {I : Type} [Fintype I] (X : Finset (Site t w)) {s : ℕ}
    (hs : 0 < s) (D : I → Finset (Site t w)) (hne : ∀ i, (D i).Nonempty)
    (hsub : ∀ i, D i ⊆ X) (hcard : ∀ i, (D i).card = s ^ 2)
    (hdisj : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hdiam : ∀ i, ∀ x ∈ D i, ∀ y ∈ D i, siteMaxDist x y ≤ s)
    (x : Site t w) :
    (Finset.univ.filter fun i => tileCutoff (D i) (hne i) s x ≠ 0).card ≤ 25 := by
  classical
  let S := Finset.univ.filter fun i => tileCutoff (D i) (hne i) s x ≠ 0
  have h : S.biUnion D ⊆ X.filter (fun y => siteMaxDist x y ≤ 2 * s) := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨z, hz, hxz⟩ := tileCutoff_witness (hne i) hs (Finset.mem_filter.mp hi).2
    have h := maxDist_triangle x z y
    have h' := hdiam i z hz y hyi
    exact Finset.mem_filter.mpr ⟨hsub i hyi, by omega⟩
  have hc := (Finset.card_le_card h).trans (clipped_ball_card X x (2 * s))
  rw [Finset.card_biUnion (fun i _ j _ hij => hdisj i j hij)] at hc
  simp_rw [hcard] at hc
  rw [Finset.sum_const, nsmul_eq_mul] at hc
  have hb : (2 * (2 * s) + 1) ^ 2 ≤ 25 * s ^ 2 := by
    calc
      _ ≤ (5 * s) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right (hc.trans hb) (pow_pos hs 2)

/-- Summed square and bond-change bounds of L5920. -/
theorem cutoff_budgets {I : Type} [Fintype I] {s : ℕ} (hs : 0 < s)
    (D : I → Finset (Site t w)) (hne : ∀ i, (D i).Nonempty)
    (hov : ∀ x, (Finset.univ.filter fun i => tileCutoff (D i) (hne i) s x ≠ 0).card ≤ 25) :
    (∀ x, ∑ i, tileCutoff (D i) (hne i) s x ^ 2 ≤ 25) ∧
    (∀ x y, siteDist x y = 1 →
      ∑ i, (tileCutoff (D i) (hne i) s x - tileCutoff (D i) (hne i) s y) ^ 2 ≤
        (8 / (s : ℝ)) ^ 2) := by
  classical
  let ψ (i : I) x := tileCutoff (D i) (hne i) s x
  let S x := Finset.univ.filter fun i => ψ i x ≠ 0
  constructor
  · intro x
    change ∑ i, ψ i x ^ 2 ≤ 25
    rw [← Finset.sum_subset (Finset.subset_univ (S x)) (f := fun i => ψ i x ^ 2)]
    · calc
        _ ≤ ∑ _i ∈ S x, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          have h := tileCutoff_range (D i) (hne i) s x
          exact (pow_le_pow_left₀ h.1 h.2 2).trans_eq (by norm_num)
        _ ≤ _ := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast hov x
    · intro i _ hi
      have hz : ψ i x = 0 := by simpa [S] using hi
      simp [hz]
  · intro x y hxy
    let U := S x ∪ S y
    have hcard : U.card ≤ 50 := (Finset.card_union_le _ _).trans (by
      have hx := hov x
      have hy := hov y
      change (S x).card ≤ 25 at hx
      change (S y).card ≤ 25 at hy
      omega)
    change ∑ i, (ψ i x - ψ i y) ^ 2 ≤ _
    rw [← Finset.sum_subset (Finset.subset_univ U) (f := fun i => (ψ i x - ψ i y)^2)]
    · calc
        _ ≤ ∑ _i ∈ U, (1 / (s : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs]
          apply pow_le_pow_left₀ (abs_nonneg _) _ 2
          refine (tileCutoff_lipschitz _ _ hs x y).trans ?_
          gcongr
          exact_mod_cast ((maxDist_le_dist x y).trans_eq hxy)
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul, div_pow, one_pow, ← mul_div_assoc, mul_one,
            div_pow]
          exact div_le_div_of_nonneg_right (by exact_mod_cast (hcard.trans (by decide : 50 ≤ 8^2)))
            (sq_nonneg _)
    · intro i _ hi
      have hz : ψ i x = 0 ∧ ψ i y = 0 := by simpa [U, S] using hi
      simp [hz.1, hz.2]

end SigmaModel.ScreenPairScore

