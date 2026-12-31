module

public import SigmaModel.Proofs.Cluster.Routing.ArcSupport

/-!
# Interior regions for ScreenBadRatio and ScreenBadLocal
At L6153–L6157 the only boundary spins needed for the ratio are grid spins.
The square membership argument follows the same SigmaModel repository's
`SigmaModel/Proofs/Cluster/Routing/ArcSupport.lean`.
-/

public section

namespace SigmaModel.ScreenLocal

open ScreenRouting

variable {a b t w S : ℕ}

/-- The open maximum-distance ball around a lattice site. -/
def openBall [NeZero t] [NeZero w] (c : Site t w) (r : ℕ) : Finset (Site t w) :=
  Finset.univ.filter fun x => siteMaxDist x c < r

theorem mem_openBall [NeZero t] [NeZero w] {c x : Site t w} {r : ℕ} :
    x ∈ openBall c r ↔ siteMaxDist x c < r := by
  simp [openBall]

theorem bond_endpoints [NeZero t] [NeZero w]
    {c : Site t w} {r : ℕ} {i : Fin 2} {x : Site t w}
    (hx : x ∈ bondsMeeting (openBall c r) i) :
    siteMaxDist x c ≤ r ∧ siteMaxDist (x + step t w i) c ≤ r := by
  have hxy : siteMaxDist x (x + step t w i) ≤ 1 :=
    (maxDist_le_dist _ _).trans (Bg.PathGeometry.dist_step_le (x, i))
  have hyx := hxy
  rw [maxDist_comm] at hyx
  rw [bondsMeeting, Finset.mem_union, Finset.mem_image] at hx
  rcases hx with hx | ⟨y, hy, he⟩
  · have h₁ := mem_openBall.mp hx
    have h₂ := maxDist_triangle (x + step t w i) x c
    omega
  · have h₁ := mem_openBall.mp hy
    rw [← he, sub_add_cancel] at hxy hyx ⊢
    have h₂ := maxDist_triangle (y - step t w i) y c
    omega

private theorem offset_mod [NeZero t] (hd : S ∣ t) (v : ℕ) (u : ZMod t) :
    u.valMinAbs % (S : ℤ) = (u - ↑(S * v)).valMinAbs % (S : ℤ) := by
  obtain ⟨k, hk⟩ := hd
  let d := (u - ↑(S * v)).valMinAbs
  have hcast : ((d + (S : ℤ) * v : ℤ) : ZMod t) = u := by
    simp [d, ZMod.coe_valMinAbs]
  have he : (↑t : ℤ) ∣ u.valMinAbs - (d + (S : ℤ) * v) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [hcast])
  obtain ⟨l, hl⟩ := he
  have hS : (S : ℤ) ∣ u.valMinAbs - d := by
    refine ⟨v + (k : ℤ) * l, ?_⟩
    have hk' : (t : ℤ) = (S : ℤ) * k := by exact_mod_cast hk
    rw [hk'] at hl
    linear_combination hl
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hS)

private theorem mod_zero_of_natAbs_eq {d : ℤ} {k : ℕ} (h : d.natAbs = k * S) :
    d % (S : ℤ) = 0 := by
  rcases Int.natAbs_eq d with he | he
  · rw [he, h, Nat.cast_mul]
    exact Int.emod_eq_zero_of_dvd ⟨k, mul_comm _ _⟩
  · rw [he, h, Nat.cast_mul]
    exact Int.emod_eq_zero_of_dvd ⟨-(k : ℤ), by ring⟩

theorem onGrid_of_maxDist_eq [NeZero t] [NeZero w] (hT : ScreeningTorus a b S t w)
    (o x : Site t w) (v : Site a b) {k : ℕ}
    (hx : siteMaxDist x (screenVertex o S v) = k * S) : onScreenGrid o S x := by
  have ht : S ∣ t := hT.2.2.2.1 ▸ dvd_mul_left S a
  have hw : S ∣ w := hT.2.2.2.2 ▸ dvd_mul_left S b
  unfold onScreenGrid
  rw [offset_mod ht v.1.val, offset_mod hw v.2.val]
  simp only [siteMaxDist, screenVertex, Prod.fst_add, Prod.snd_add, sub_add_eq_sub_sub] at hx
  rcases max_choice ((x.1 - o.1 - ↑(S * v.1.val)).valMinAbs.natAbs)
    ((x.2 - o.2 - ↑(S * v.2.val)).valMinAbs.natAbs) with he | he
  · exact Or.inl (mod_zero_of_natAbs_eq (he.symm.trans hx))
  · exact Or.inr (mod_zero_of_natAbs_eq (he.symm.trans hx))

theorem bond_endpoints_covered [NeZero t] [NeZero w] (hT : ScreeningTorus a b S t w)
    (o : Site t w) (v : Site a b) {k : ℕ} {X : Finset (Site t w)}
    (hX : ∀ x, siteMaxDist x (screenVertex o S v) ≤ k * S → x ∈ X)
    (i : Fin 2) (x : Site t w) (hx : x ∈ bondsMeeting (openBall (screenVertex o S v) (k * S)) i) :
    (x ∈ openBall (screenVertex o S v) (k * S) ∨ x ∈ screenGrid o S X) ∧
    (x + step t w i ∈ openBall (screenVertex o S v) (k * S) ∨
      x + step t w i ∈ screenGrid o S X) := by
  have h (y : Site t w) (hy : siteMaxDist y (screenVertex o S v) ≤ k * S) :
      y ∈ openBall (screenVertex o S v) (k * S) ∨ y ∈ screenGrid o S X := by
    rcases lt_or_eq_of_le hy with hy' | hy'
    · exact Or.inl (mem_openBall.mpr hy')
    · exact Or.inr (Finset.mem_filter.mpr ⟨hX y hy, onGrid_of_maxDist_eq hT o y v hy'⟩)
  exact ⟨h _ (bond_endpoints hx).1, h _ (bond_endpoints hx).2⟩

theorem small_dist_mem_box (hS : 0 < S) (c x : Site t w)
    (h : siteMaxDist x c ≤ 3 * S) : x ∈ screenBox S c := by
  let d₁ : ℤ := (x.1 - c.1).valMinAbs + 5 * S
  let d₂ : ℤ := (x.2 - c.2).valMinAbs + 5 * S
  have h₁ := (le_max_left _ _).trans h
  have h₂ := (le_max_right _ _).trans h
  have h₁' : 0 ≤ d₁ ∧ d₁.toNat < 10 * S := by dsimp [d₁]; omega
  have h₂' : 0 ≤ d₂ ∧ d₂.toNat < 10 * S := by dsimp [d₂]; omega
  refine Finset.mem_image.mpr ⟨(d₁.toNat, d₂.toNat), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr h₁'.2, Finset.mem_range.mpr h₂'.2⟩, ?_⟩
  apply Prod.ext
  · change c.1 - ↑(5 * S) + ↑d₁.toNat = x.1
    rw [← Int.cast_natCast d₁.toNat, Int.toNat_of_nonneg h₁'.1]
    simp only [d₁, Int.cast_add, ZMod.coe_valMinAbs, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
    abel
  · change c.2 - ↑(5 * S) + ↑d₂.toNat = x.2
    rw [← Int.cast_natCast d₂.toNat, Int.toNat_of_nonneg h₂'.1]
    simp only [d₂, Int.cast_add, ZMod.coe_valMinAbs, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
    abel

end SigmaModel.ScreenLocal
