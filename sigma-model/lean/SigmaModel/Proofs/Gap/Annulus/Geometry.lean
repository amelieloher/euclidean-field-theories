module

public import SigmaModel.Defs.Gap.Rectangles

/-!
# Layers of a cyclic rectangle (P2:L5847–5848)

Membership in the enlargements by graph distance, and the size of one layer. Used by
GapRingEntropyBase (P2:L5970–5973).
-/

public section

namespace SigmaModel.GapAnnulus

open Gap

variable {w : ℕ} (D : Rectangle w)

theorem mem_expand_iff (k : ℕ) (x : Site w w) :
    x ∈ (D.expand k).sites ↔ ∃ i < D.width + 2 * k, ∃ j < D.height + 2 * k,
      D.origin - ((k : ZMod w), (k : ZMod w)) + ((i : ZMod w), (j : ZMod w)) = x := by
  simp only [Rectangle.sites, Rectangle.expand, Finset.mem_image, Finset.mem_product,
    Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, h⟩
    exact ⟨i, hi, j, hj, h⟩
  · rintro ⟨i, hi, j, hj, h⟩
    exact ⟨i, j, ⟨hi, hj⟩, h⟩

theorem siteDist_symm (x y : Site w w) : siteDist x y = siteDist y x := by
  unfold siteDist
  rw [← neg_sub y.1, ← neg_sub y.2, ZMod.natAbs_valMinAbs_neg, ZMod.natAbs_valMinAbs_neg]

/-- A site within distance `m` of the `k`-th enlargement lies in the `(k+m)`-th one. -/
theorem mem_expand_add {k m : ℕ} {x y : Site w w} (hy : y ∈ (D.expand k).sites)
    (hd : siteDist x y ≤ m) : x ∈ (D.expand (k + m)).sites := by
  obtain ⟨i, hi, j, hj, rfl⟩ := (mem_expand_iff D k y).mp hy
  set y := D.origin - ((k : ZMod w), (k : ZMod w)) + ((i : ZMod w), (j : ZMod w)) with hy'
  set a := (x.1 - y.1).valMinAbs with ha
  set b := (x.2 - y.2).valMinAbs with hb
  have hab : a.natAbs + b.natAbs ≤ m := hd
  have hi' : 0 ≤ (i : ℤ) + m + a := by omega
  have hj' : 0 ≤ (j : ℤ) + m + b := by omega
  have cast : ∀ (n : ℕ) (c : ℤ), 0 ≤ (n : ℤ) + m + c →
      ((((n : ℤ) + m + c).toNat : ℕ) : ZMod w) = n + m + (c : ZMod w) := by
    intro n c h
    rw [← Int.cast_natCast (R := ZMod w), Int.toNat_of_nonneg h]
    push_cast
    ring
  refine (mem_expand_iff D (k + m) x).mpr
    ⟨((i : ℤ) + m + a).toNat, by omega, ((j : ℤ) + m + b).toNat, by omega, ?_⟩
  have h1 : (a : ZMod w) = x.1 - y.1 := ZMod.coe_valMinAbs _
  have h2 : (b : ZMod w) = x.2 - y.2 := ZMod.coe_valMinAbs _
  ext
  · simp only [Prod.fst_add, Prod.fst_sub, cast i a hi', h1, hy']
    push_cast
    ring
  · simp only [Prod.snd_add, Prod.snd_sub, cast j b hj', h2, hy']
    push_cast
    ring

theorem expand_sites_mono {k l : ℕ} (h : k ≤ l) : (D.expand k).sites ⊆ (D.expand l).sites := by
  intro x hx
  have := mem_expand_add D (m := l - k) (x := x) hx (by simp [siteDist])
  rwa [Nat.add_sub_cancel' h] at this

theorem sites_subset_expand (k : ℕ) : D.sites ⊆ (D.expand k).sites := by
  have h0 : (D.expand 0).sites = D.sites := by
    have : D.expand 0 = D := by
      unfold Rectangle.expand
      cases D
      simp [Prod.zero_eq_mk]
    rw [this]
  exact h0 ▸ expand_sites_mono D (Nat.zero_le k)

/-- One layer of the enlargements lies on the frame of the larger rectangle. -/
theorem card_layer_le {k : ℕ} (hk : 1 ≤ k) :
    ((D.expand k).sites \ (D.expand (k - 1)).sites).card ≤
      2 * (D.width + 2 * k) + 2 * (D.height + 2 * k) := by
  set W := D.width + 2 * k with hW
  set H := D.height + 2 * k with hH
  let f : ℕ × ℕ → Site w w := fun z =>
    D.origin - ((k : ZMod w), (k : ZMod w)) + ((z.1 : ZMod w), (z.2 : ZMod w))
  let frame : Finset (ℕ × ℕ) :=
    ({0, W - 1} : Finset ℕ) ×ˢ Finset.range H ∪ Finset.range W ×ˢ ({0, H - 1} : Finset ℕ)
  have hsub : (D.expand k).sites \ (D.expand (k - 1)).sites ⊆ frame.image f := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    obtain ⟨i, hi, j, hj, rfl⟩ := (mem_expand_iff D k x).mp hx.1
    refine Finset.mem_image.mpr ⟨(i, j), ?_, rfl⟩
    simp only [frame, Finset.mem_union, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_range]
    by_contra hc
    refine hx.2 ((mem_expand_iff D (k - 1) _).mpr ⟨i - 1, by omega, j - 1, by omega, ?_⟩)
    have h1 : 1 ≤ i := by omega
    have h2 : 1 ≤ j := by omega
    ext <;> simp [Nat.cast_sub hk, Nat.cast_sub h1, Nat.cast_sub h2] <;> ring
  have h2 : ∀ n : ℕ, ({0, n} : Finset ℕ).card ≤ 2 := fun n => Finset.card_le_two
  calc _ ≤ (frame.image f).card := Finset.card_le_card hsub
    _ ≤ frame.card := Finset.card_image_le
    _ ≤ (({0, W - 1} : Finset ℕ) ×ˢ Finset.range H).card +
          (Finset.range W ×ˢ ({0, H - 1} : Finset ℕ)).card := Finset.card_union_le _ _
    _ ≤ 2 * H + W * 2 := by
        rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range]
        exact add_le_add (Nat.mul_le_mul_right _ (h2 _)) (Nat.mul_le_mul_left _ (h2 _))
    _ = _ := by ring

/-- The boundary of a band of layers consists of its two outer layers. -/
theorem card_boundary_band_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (boundary ((D.expand n).sites \ (D.expand m).sites)).card ≤
      (2 * (D.width + 2 * (m + 1)) + 2 * (D.height + 2 * (m + 1))) +
        (2 * (D.width + 2 * n) + 2 * (D.height + 2 * n)) := by
  have hsub : boundary ((D.expand n).sites \ (D.expand m).sites) ⊆
      ((D.expand (m + 1)).sites \ (D.expand (m + 1 - 1)).sites) ∪
        ((D.expand n).sites \ (D.expand (n - 1)).sites) := by
    classical
    intro x hx
    unfold boundary at hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hx, y, hy, hxy⟩ := hx
    rw [Finset.mem_sdiff] at hx hy
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff, Nat.add_sub_cancel]
    by_cases hym : y ∈ (D.expand m).sites
    · exact Or.inl ⟨mem_expand_add D hym hxy.le, hx.2⟩
    · refine Or.inr ⟨hx.1, fun hxn => hy ⟨?_, hym⟩⟩
      have := mem_expand_add D (m := 1) (x := y) hxn (by rw [siteDist_symm]; exact hxy.le)
      rwa [Nat.sub_add_cancel hn] at this
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (add_le_add (card_layer_le D (by omega)) (card_layer_le D hn)))

end SigmaModel.GapAnnulus
