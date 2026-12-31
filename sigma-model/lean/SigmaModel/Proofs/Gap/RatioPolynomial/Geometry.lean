module

public import SigmaModel.Defs.Gap.Rectangles

/-!
# Enlargements of a rectangle on the torus

Target: `GapRatioPolynomial`, the annulus geometry of P2:L5845–5848 used at L6031–6038.
No assumption excludes wrapping around the period.
-/

public section

namespace SigmaModel.GapRatioPolynomial

open Gap

variable {w : ℕ}

theorem sites_card_le (D : Rectangle w) : D.sites.card ≤ D.width * D.height :=
  Finset.card_image_le.trans (by simp)

theorem mem_sites (D : Rectangle w) (x : Site w w) :
    x ∈ D.sites ↔ ∃ a b : ℕ, a < D.width ∧ b < D.height ∧
      D.origin + ((a : ZMod w), (b : ZMod w)) = x := by
  simp only [Rectangle.sites, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists, and_assoc]

/-- Moving by graph distance at most `d` stays in the enlargement by `d` more. -/
theorem mem_expand_of_siteDist (D : Rectangle w) {s d : ℕ} {x y : Site w w}
    (hx : x ∈ (D.expand s).sites) (h : siteDist x y ≤ d) : y ∈ (D.expand (s + d)).sites := by
  obtain ⟨a, b, ha, hb, hab⟩ := (mem_sites _ _).mp hx
  simp only [Rectangle.expand] at ha hb hab
  unfold siteDist at h
  set e := (x.1 - y.1).valMinAbs with he
  set f := (x.2 - y.2).valMinAbs with hf
  have he1 : (e : ZMod w) = x.1 - y.1 := ZMod.coe_valMinAbs _
  have hf1 : (f : ZMod w) = x.2 - y.2 := ZMod.coe_valMinAbs _
  have hed : -(d : ℤ) ≤ e ∧ e ≤ d := by omega
  have hfd : -(d : ℤ) ≤ f ∧ f ≤ d := by omega
  have key : ∀ (m : ℕ) (g : ℤ), -(d : ℤ) ≤ g → g ≤ d →
      (((m + d - g : ℤ).toNat : ℕ) : ZMod w) = (m : ZMod w) + d - g := by
    intro m g _ hg
    have hnn : (0 : ℤ) ≤ m + d - g := by omega
    rw [← Int.cast_natCast (R := ZMod w), Int.toNat_of_nonneg hnn]
    push_cast
    ring
  refine (mem_sites _ _).mpr ⟨(a + d - e : ℤ).toNat, (b + d - f : ℤ).toNat, ?_, ?_, ?_⟩
  · simp only [Rectangle.expand]
    omega
  · simp only [Rectangle.expand]
    omega
  · have h1 := congrArg Prod.fst hab
    have h2 := congrArg Prod.snd hab
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at h1 h2
    simp only [Rectangle.expand]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_sub]
      rw [key a e hed.1 hed.2, he1, ← h1]
      push_cast
      ring
    · simp only [Prod.snd_add, Prod.snd_sub]
      rw [key b f hfd.1 hfd.2, hf1, ← h2]
      push_cast
      ring

theorem expand_zero (D : Rectangle w) : D.expand 0 = D := by
  cases D
  simp [Rectangle.expand, Prod.mk_zero_zero]

theorem expand_sites_mono (D : Rectangle w) {s t : ℕ} (h : s ≤ t) :
    (D.expand s).sites ⊆ (D.expand t).sites := by
  intro x hx
  have hd : siteDist x x ≤ t - s := by simp [siteDist]
  have := mem_expand_of_siteDist D hx hd
  rwa [Nat.add_sub_cancel' h] at this

theorem sites_subset_expand (D : Rectangle w) (s : ℕ) : D.sites ⊆ (D.expand s).sites := by
  have h := expand_sites_mono D (Nat.zero_le s)
  rwa [expand_zero] at h

/-- Separation of the enlargement by `s` from the complement of the enlargement by `t`. -/
theorem le_siteDist_of_expand (D : Rectangle w) {s t n : ℕ} (hn : s + n ≤ t + 1)
    {x y : Site w w} (hx : x ∈ (D.expand s).sites) (hy : y ∉ (D.expand t).sites) :
    n ≤ siteDist x y := by
  by_contra h
  have h' : siteDist x y ≤ t - s := by omega
  have hst : s ≤ t := by omega
  have := mem_expand_of_siteDist D hx h'
  rw [Nat.add_sub_cancel' hst] at this
  exact hy this

end SigmaModel.GapRatioPolynomial
