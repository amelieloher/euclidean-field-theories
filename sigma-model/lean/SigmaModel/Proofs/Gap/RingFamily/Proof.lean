module

public import SigmaModel.Statements.Gap.StripParts
public import SigmaModel.Proofs.Gap.CutFamily.Rectangle

/-!
# `GapRingFamily`: the rings of l.gap.cut as a strip family, P2:L5847–5849, L5866

The one input is `GapRingSystem` (the two rings at two given radii as eight strips and eight
corners). The radii at depth `i < r/48` are `⌈r/8⌉+i` and `⌈5r/6⌉+i`, the free set is the annulus
`D_r \ D`, the threshold is `r₀ = 1000K`, and `Λ` is the sum of the constant of `GapRingSystem`,
`96` and `(⌈A⌉+2)²`.
-/

public section

namespace SigmaModel

open Gap GapCutFamily

namespace GapRingFamily

variable {w : ℕ}

/-- A point of the ball of radius `h` about a point of `D_m` lies in `D_{m+h}`. -/
private theorem ball_subset_expand (D : Rectangle w) {m h : ℕ} {y : Site w w}
    (hy : y ∈ (D.expand m).sites) : Compact.ball y h ⊆ (D.expand (m+h)).sites := by
  intro z hz
  simp only [Rectangle.sites, Rectangle.expand, Compact.ball, SigmaModel.square, Finset.mem_image,
    Finset.mem_product, Finset.mem_range, Prod.exists] at hy hz ⊢
  obtain ⟨a, c, ⟨ha, hc⟩, rfl⟩ := hy
  obtain ⟨p, q, ⟨hp, hq⟩, rfl⟩ := hz
  refine ⟨a+p, c+q, ⟨by omega, by omega⟩, ?_⟩
  ext <;> simp <;> ring

/-- The balls of one radius are symmetric. -/
private theorem mem_ball_symm {x y : Site w w} {h : ℕ} (hy : y ∈ Compact.ball x h) :
    x ∈ Compact.ball y h := by
  simp only [Compact.ball, SigmaModel.square, Finset.mem_image, Finset.mem_product,
    Finset.mem_range, Prod.exists] at hy ⊢
  obtain ⟨p, q, ⟨hp, hq⟩, rfl⟩ := hy
  refine ⟨2*h-p, 2*h-q, ⟨by omega, by omega⟩, ?_⟩
  ext <;> simp [Nat.cast_sub (show p ≤ 2*h by omega), Nat.cast_sub (show q ≤ 2*h by omega)] <;>
    ring

/-- The ball of radius `h` about a point of a ring deep enough inside `D_r \ D` stays there. -/
private theorem ball_subset_annulus (D : Rectangle w) {u b h r : ℕ} (hu : h+1 ≤ u)
    (hr : u+b-1+h ≤ r) {x : Site w w} (hx : x ∈ D.ring u b) :
    Compact.ball x h ⊆ (D.expand r).sites \ D.sites := by
  obtain ⟨hout, hin⟩ := Finset.mem_sdiff.1 hx
  have mono : ∀ {m m' : ℕ}, m ≤ m' → (D.expand m).sites ⊆ (D.expand m').sites := by
    intro m m' hm y hy
    have := ball_subset_expand D (h := m'-m) hy (mem_ball_symm (x := y) (y := y) ?_)
    · rwa [Nat.add_sub_cancel' hm] at this
    · simp only [Compact.ball, SigmaModel.square, Finset.mem_image, Finset.mem_product,
        Finset.mem_range, Prod.exists]
      exact ⟨m'-m, m'-m, ⟨by omega, by omega⟩, by simp⟩
  intro y hy
  refine Finset.mem_sdiff.2 ⟨mono hr (ball_subset_expand D hout hy), fun hyD => hin ?_⟩
  have e0 : D.expand 0 = D := by simp [Rectangle.expand, Prod.mk_zero_zero]
  have h0 : y ∈ (D.expand 0).sites := by rwa [e0]
  exact mono (show 0+h ≤ u-1 by omega) (ball_subset_expand D h0 (mem_ball_symm hy))

/-- The coordinate of a site along the normal axis of a strip. -/
private def normalCoord (axis : Bool) (x : Site w w) : ZMod w := if axis then x.1 else x.2

/-- The first row of a strip has the normal coordinate of its origin. -/
private theorem normalCoord_row (D : Rectangle w) (axis : Bool) {x : Site w w}
    (hx : x ∈ (D.slice axis 0 1).sites) : normalCoord axis x = normalCoord axis D.origin := by
  obtain ⟨m, hm, n, -, rfl⟩ := (mem_slice_sites D axis 0 1 x).1 hx
  obtain rfl : m = 0 := by omega
  cases axis <;> simp [normalCoord, axisPoint]

/-- The normal coordinate of a side moves by `±i` when the radius grows by `i`. -/
private theorem normalCoord_side (D : Rectangle w) (s t b K : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (σ : Fin 8) :
    ∃ (c : ZMod w) (e : ℤˣ), ∀ i : ℕ,
      normalCoord (ringAxis σ) (D.ringStrips (s+i) (t+i) b K σ).origin
        = c + ((e : ℤ) : ZMod w) * (i : ZMod w) := by
  have near : ∀ u i : ℕ, 1 ≤ u →
      ((u+i+b-1 : ℕ) : ZMod w) = ((u+b-1 : ℕ) : ZMod w) + i := by
    intro u i hu
    rw [show u+i+b-1 = (u+b-1)+i by omega, Nat.cast_add]
  have far : ∀ a u i : ℕ, 1 ≤ u →
      ((a+(u+i)-1 : ℕ) : ZMod w) = ((a+u-1 : ℕ) : ZMod w) + i := by
    intro a u i hu
    rw [show a+(u+i)-1 = (a+u-1)+i by omega, Nat.cast_add]
  have side : ∀ u : ℕ, 1 ≤ u → ∀ j : Fin 4,
      ∃ (c : ZMod w) (e : ℤˣ), ∀ i : ℕ,
        normalCoord (decide (2 ≤ j.val)) (D.ringSide (u+i) b K j).origin
          = c + ((e : ℤ) : ZMod w) * (i : ZMod w) := by
    intro u hu j
    fin_cases j
    · refine ⟨D.origin.2 - ((u+b-1 : ℕ) : ZMod w), -1, fun i => ?_⟩
      simp [normalCoord, Rectangle.ringSide, near u i hu]
      ring
    · refine ⟨D.origin.2 + ((D.height+u-1 : ℕ) : ZMod w), 1, fun i => ?_⟩
      simp [normalCoord, Rectangle.ringSide, far D.height u i hu]
      ring
    · refine ⟨D.origin.1 - ((u+b-1 : ℕ) : ZMod w), -1, fun i => ?_⟩
      simp [normalCoord, Rectangle.ringSide, near u i hu]
      ring
    · refine ⟨D.origin.1 + ((D.width+u-1 : ℕ) : ZMod w), 1, fun i => ?_⟩
      simp [normalCoord, Rectangle.ringSide, far D.width u i hu]
      ring
  by_cases h : σ.val < 4
  · have e : ringAxis σ = decide (2 ≤ σ.val) := by
      simp [ringAxis, Nat.mod_eq_of_lt h]
    simpa only [Rectangle.ringStrips, dite_eq_left h, e] using side s hs ⟨σ.val, h⟩
  · have e : ringAxis σ = decide (2 ≤ σ.val-4) := by
      have : σ.val % 4 = σ.val-4 := by omega
      simp [ringAxis, this]
    simpa only [Rectangle.ringStrips, dite_eq_right h, e] using side t ht ⟨σ.val-4, by omega⟩

/-- The first rows of the sides at two different depths are disjoint. -/
private theorem rows_disjoint (D : Rectangle w) {s t b K i i' : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hi : i < w) (hi' : i' < w) (h : i ≠ i') (σ : Fin 8) :
    Disjoint ((D.ringStrips (s+i) (t+i) b K σ).slice (ringAxis σ) 0 1).sites
      ((D.ringStrips (s+i') (t+i') b K σ).slice (ringAxis σ) 0 1).sites := by
  obtain ⟨c, e, hc⟩ := normalCoord_side D s t b K hs ht σ
  rw [Finset.disjoint_left]
  intro x hx hx'
  have E := (normalCoord_row _ _ hx).symm.trans (normalCoord_row _ _ hx')
  rw [hc, hc] at E
  have E' : (i : ZMod w) = (i' : ZMod w) :=
    (e.isUnit.map (Int.castRingHom (ZMod w))).mul_left_cancel (add_left_cancel E)
  have := congrArg ZMod.val E'
  rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hi'] at this
  exact h this

/-- A point of the first row of a strip, trimmed at both ends, is a point of the strip. -/
private theorem mem_of_mem_row (D : Rectangle w) (axis : Bool) {k len : ℕ}
    (hD : 1 ≤ D.axisLength axis) {x : Site w w}
    (hx : x ∈ ((D.slice axis 0 1).slice (!axis) k len).sites)
    (hlen : len = D.axisLength (!axis) - 2*k) : x ∈ D.sites := by
  refine slice_sites_subset D axis (k := 0) (len := 1) (by omega) ?_
  obtain ⟨m, hm, n, hn, rfl⟩ := (mem_slice_sites _ (!axis) _ _ x).1 hx
  refine (mem_sites_axis _ (!axis) _).2 ⟨k+m, ?_, n, hn, rfl⟩
  rw [slice_axisLength_not]
  omega

/-- A strip system with the sites outside a set `S` prescribed has its boxes in `S`, so it is a
strip system for every prescription outside `S`. -/
private theorem system_mono [NeZero w] {O S V : Finset (Site w w)} {K b M : ℕ}
    {R : Fin M → Rectangle w} {axis : Fin M → Bool}
    (h : StripSystem (Finset.univ \ S) K b R axis V) (hO : Disjoint O S) :
    StripSystem O K b R axis V := by
  refine ⟨h.valid, h.corner, h.apart, hO.mono_right fun x hx => ?_⟩
  by_contra hxS
  exact Finset.disjoint_left.1 h.free
    (Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxS⟩) hx

/-- The size of `D_r` when the longest side of `D` is at most `N r`. -/
private theorem card_expand_le (D : Rectangle w) {N r : ℕ} (h : D.longest ≤ N*r) :
    (D.expand r).sites.card ≤ (N+2)^2 * r^2 := by
  have hw : D.width + 2*r ≤ (N+2)*r := by
    have : D.width ≤ N*r := le_trans (le_max_left _ _) h
    linarith
  have hh : D.height + 2*r ≤ (N+2)*r := by
    have : D.height ≤ N*r := le_trans (le_max_right _ _) h
    linarith
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range, Finset.card_range]
  refine (Nat.mul_le_mul hw hh).trans (le_of_eq ?_)
  ring

end GapRingFamily

open GapRingFamily in
theorem GapRingFamily.proof_of (rings : GapRingSystem.Stmt) : GapRingFamily.Stmt := by
  obtain ⟨Λ₀, -, rings⟩ := rings
  intro A _
  obtain ⟨N, hN⟩ : ∃ N : ℕ, A ≤ (N : ℝ) := exists_nat_ge A
  obtain ⟨Λ, hΛ₀, hΛ, hΛN⟩ : ∃ Λ : ℕ, Λ₀ ≤ Λ ∧ 96 ≤ Λ ∧ (N+2)^2 ≤ Λ :=
    ⟨Λ₀+96+(N+2)^2, by omega, by omega, by omega⟩
  refine ⟨Λ, by omega, fun b K hb hbK => ⟨1000*K, ?_⟩⟩
  intro w hw _ r hr D hD hwD hl O hO
  have hlN : D.longest ≤ N*r := by
    have h : (D.longest : ℝ) ≤ (N : ℝ) * r :=
      hl.trans (mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg r))
    exact_mod_cast h
  obtain ⟨s, hs⟩ : ∃ s, s = (r+7)/8 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (5*r+5)/6 := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by omega
  have ht1 : 1 ≤ t := by omega
  have radii : ∀ i < r/48, 1 ≤ s+i ∧ r ≤ 8*(s+i) ∧ 6*(s+i) ≤ r ∧ 5*r ≤ 6*(t+i) ∧
      8*(t+i) ≤ 7*r ∧ t+i+b ≤ r ∧ s+i+b ≤ t+i := by
    intro i hi
    omega
  have sys : ∀ i < r/48, _ := fun i hi =>
    have h := radii i hi
    rings w hw D r b K (s+i) (t+i) hD hwD hb hbK hr (by omega) (by omega) (by omega)
  have hrΛ : r ≤ Λ*(r/48) :=
    (show r ≤ 96*(r/48) by omega).trans (Nat.mul_le_mul_right _ hΛ)
  refine ⟨r/48, s, t, (D.expand r).sites \ D.sites, hrΛ, fun i hi => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := radii i hi
    exact ⟨h1, h2, h3, h4, h5, h6, h7, (sys i hi).2.1⟩
  refine ⟨?system, ?corner, ?length, ?rows, ?free, ?area, ?inner⟩
  case system => exact fun i hi => system_mono (sys i hi).1 hO
  case corner => exact fun i hi => (sys i hi).2.2.1.trans (Nat.mul_le_mul_right _ hΛ₀)
  case length =>
    intro i hi σ
    refine ((sys i hi).2.2.2 σ).trans ?_
    have h : N+2 ≤ Λ := le_trans (Nat.le_self_pow two_ne_zero _) hΛN
    exact le_trans (by linarith) (Nat.mul_le_mul_right r h)
  case rows =>
    intro i hi i' hi' h σ
    have : 4*r ≤ w := le_trans (Nat.le_add_left _ _) hwD
    exact rows_disjoint D hs1 ht1 (by omega) (by omega) h σ
  case free => exact hO.symm
  case area =>
    exact (Finset.card_le_card Finset.sdiff_subset).trans
      ((card_expand_le D hlN).trans (Nat.mul_le_mul_right _ hΛN))
  case inner =>
    intro h hh i hi σ x hx
    have h96 : 96*h ≤ r := (Nat.mul_le_mul_right h hΛ).trans hh
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := radii i hi
    have hb1 : 1 ≤ b := hb
    have hrow : x ∈ D.ring (s+i) b ∪ D.ring (t+i) b := by
      rw [← (sys i hi).2.1]
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨σ, Finset.mem_univ σ, ?_⟩)
      have hlen := ((sys i hi).1.valid σ).2.1
      exact mem_of_mem_row _ (ringAxis σ) (by omega) hx rfl
    rcases Finset.mem_union.1 hrow with hx' | hx'
    · exact ball_subset_annulus D (by omega) (by omega) hx'
    · exact ball_subset_annulus D (by omega) (by omega) hx'

end SigmaModel
