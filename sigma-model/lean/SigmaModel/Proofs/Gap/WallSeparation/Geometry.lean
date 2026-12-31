module

public import SigmaModel.Defs.Gap.Annulus
public import SigmaModel.Proofs.Gap.PairsFail.Bands

/-!
# Geometry of the walls for GapWallSeparation, P2:L5912–5917

Integer depths of the sites of an enlarged rectangle relative to the origin of `D`, and the two
separations of coordinate bands: `D` from `W₁` in the second coordinate by `u`, and `D ∪ W₁`
from `W₂` in the first coordinate by `g`.
-/

public section

namespace SigmaModel.GapWallSeparation

open Gap

variable {w : ℕ}

/-- The walls `W₁ = I_{1,u} × (I_{2,v} \ I_{2,u})`, P2:L5914. -/
@[expose] def lower (D : Rectangle w) (u v : ℕ) : Finset (Site w w) :=
  (D.expandAxes u v).sites \ (D.expand u).sites

/-- The walls `W₂ = (I_{1,v} \ I_{1,u+g}) × I_{2,v}`, P2:L5915. -/
@[expose] def upper (D : Rectangle w) (u v g : ℕ) : Finset (Site w w) :=
  (D.expand v).sites \ (D.expandAxes (u+g) v).sites

theorem openingWalls_eq (D : Rectangle w) (u v g : ℕ) :
    openingWalls D u v g = lower D u v ∪ upper D u v g := rfl

/-- The integer depths of a site of a rectangle whose corner is moved back by `(a, b)`. -/
private theorem depths_of_mem {o x : Site w w} {a b c d : ℕ}
    (hx : x ∈ (Rectangle.sites ⟨o - ((a : ZMod w), (b : ZMod w)), c, d⟩)) :
    ∃ d₁ d₂ : ℤ, -(a : ℤ) ≤ d₁ ∧ d₁ < c - a ∧ -(b : ℤ) ≤ d₂ ∧ d₂ < d - b ∧
      x.1 = o.1 + (d₁ : ZMod w) ∧ x.2 = o.2 + (d₂ : ZMod w) := by
  simp only [Rectangle.sites, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists] at hx
  obtain ⟨i, j, ⟨hi, hj⟩, rfl⟩ := hx
  refine ⟨(i : ℤ) - a, (j : ℤ) - b, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.fst_sub, Int.cast_sub, Int.cast_natCast]
    ring
  · simp only [Prod.snd_add, Prod.snd_sub, Int.cast_sub, Int.cast_natCast]
    ring

private theorem mem_of_depths {o x : Site w w} {a b c d : ℕ} {d₁ d₂ : ℤ}
    (h₁ : -(a : ℤ) ≤ d₁) (h₁' : d₁ < c - a) (h₂ : -(b : ℤ) ≤ d₂) (h₂' : d₂ < d - b)
    (e₁ : x.1 = o.1 + (d₁ : ZMod w)) (e₂ : x.2 = o.2 + (d₂ : ZMod w)) :
    x ∈ (Rectangle.sites ⟨o - ((a : ZMod w), (b : ZMod w)), c, d⟩) := by
  have cast : ∀ {n : ℕ} {z : ℤ}, (n : ℤ) = z → (n : ZMod w) = (z : ZMod w) := by
    intro n z h
    rw [← h, Int.cast_natCast]
  simp only [Rectangle.sites, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]
  refine ⟨(d₁ + a).toNat, (d₂ + b).toNat, ⟨by omega, by omega⟩, ?_⟩
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_sub]
    rw [e₁, cast (n := (d₁ + a).toNat) (z := d₁ + a) (by omega)]
    push_cast
    ring
  · simp only [Prod.snd_add, Prod.snd_sub]
    rw [e₂, cast (n := (d₂ + b).toNat) (z := d₂ + b) (by omega)]
    push_cast
    ring

private theorem depths_of_mem_sites {D : Rectangle w} {x : Site w w} (hx : x ∈ D.sites) :
    ∃ d₁ d₂ : ℤ, 0 ≤ d₁ ∧ d₁ < D.width ∧ 0 ≤ d₂ ∧ d₂ < D.height ∧
      x.1 = D.origin.1 + (d₁ : ZMod w) ∧ x.2 = D.origin.2 + (d₂ : ZMod w) := by
  have h0 : D = ⟨D.origin - (((0 : ℕ) : ZMod w), ((0 : ℕ) : ZMod w)), D.width, D.height⟩ := by
    have : (((0 : ℕ) : ZMod w), ((0 : ℕ) : ZMod w)) = (0 : Site w w) := by
      ext <;> simp
    rw [this, sub_zero]
  rw [h0] at hx
  obtain ⟨d₁, d₂, h₁, h₁', h₂, h₂', e₁, e₂⟩ := depths_of_mem hx
  exact ⟨d₁, d₂, by omega, by omega, by omega, by omega, e₁, e₂⟩

/-- The square of side `longest + 2v` about `D` contains `D` and the walls. -/
theorem subset_square (D : Rectangle w) (u v g : ℕ) (huv : u ≤ v) :
    D.sites ∪ (lower D u v ∪ upper D u v g) ⊆
      square (D.origin - ((v : ZMod w), (v : ZMod w))) (D.longest + 2*v) := by
  have hw : D.width ≤ D.longest := le_max_left _ _
  have hh : D.height ≤ D.longest := le_max_right _ _
  have key : ∀ (x : Site w w) (d₁ d₂ : ℤ), -(v : ℤ) ≤ d₁ → d₁ < D.longest + v →
      -(v : ℤ) ≤ d₂ → d₂ < D.longest + v → x.1 = D.origin.1 + (d₁ : ZMod w) →
      x.2 = D.origin.2 + (d₂ : ZMod w) →
      x ∈ square (D.origin - ((v : ZMod w), (v : ZMod w))) (D.longest + 2*v) := by
    intro x d₁ d₂ h₁ h₁' h₂ h₂' e₁ e₂
    change x ∈ (Rectangle.sites ⟨D.origin - ((v : ZMod w), (v : ZMod w)),
      D.longest + 2*v, D.longest + 2*v⟩)
    exact mem_of_depths h₁ (by omega) h₂ (by omega) e₁ e₂
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨d₁, d₂, h₁, h₁', h₂, h₂', e₁, e₂⟩ := depths_of_mem_sites hx
    exact key x d₁ d₂ (by omega) (by omega) (by omega) (by omega) e₁ e₂
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨d₁, d₂, h₁, h₁', h₂, h₂', e₁, e₂⟩ := depths_of_mem (Finset.mem_sdiff.mp hx).1
    exact key x d₁ d₂ (by omega) (by omega) (by omega) (by omega) e₁ e₂
  · obtain ⟨d₁, d₂, h₁, h₁', h₂, h₂', e₁, e₂⟩ := depths_of_mem (Finset.mem_sdiff.mp hx).1
    exact key x d₁ d₂ (by omega) (by omega) (by omega) (by omega) e₁ e₂

/-- `D` is separated from `W₁` in the second coordinate, P2:L5917. -/
theorem bands_lower (D : Rectangle w) (hD : D.valid) (u v t : ℕ) (ht : t ≤ u)
    (hfit : D.longest + u + v ≤ w) (hfit' : D.longest + 2*u + 1 ≤ w) :
    CountBandsSeparated t D.sites (lower D u v) := by
  have hh : D.height ≤ D.longest := le_max_right _ _
  have h0 : 0 < D.height := hD.2.1
  refine GapPairsFail.bands_of_depth t _ _ false D.origin.2 1 (Or.inl rfl)
    0 ((D.height : ℤ) - 1) ((D.height : ℤ) + u) ((w : ℤ) - u - 1) ?_ ?_
    (by omega) (by omega) (by omega) (by omega)
  · intro x hx
    obtain ⟨_, d₂, -, -, h₂, h₂', -, e₂⟩ := depths_of_mem_sites hx
    refine ⟨d₂, h₂, by omega, ?_⟩
    simpa using e₂
  · intro x hx
    obtain ⟨hx, hnot⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨d₁, d₂, h₁, h₁', h₂, h₂', e₁, e₂⟩ := depths_of_mem hx
    have hout : d₂ < -(u : ℤ) ∨ (D.height : ℤ) + u ≤ d₂ := by
      by_contra h
      exact hnot (mem_of_depths (a := u) (b := u) h₁ h₁' (by omega) (by omega) e₁ e₂)
    rcases hout with h | h
    · refine ⟨d₂ + w, by omega, by omega, ?_⟩
      simpa using e₂
    · refine ⟨d₂, h, by omega, ?_⟩
      simpa using e₂

/-- `D ∪ W₁` is separated from `W₂` in the first coordinate, P2:L5917–5918. -/
theorem bands_upper (D : Rectangle w) (hD : D.valid) (u v g t : ℕ) (ht : t ≤ g)
    (hfit : D.longest + v + u + g ≤ w) (hfit' : D.longest + 2*u + 2*g + 1 ≤ w) :
    CountBandsSeparated t (D.sites ∪ lower D u v) (upper D u v g) := by
  have hh : D.width ≤ D.longest := le_max_left _ _
  have h0 : 0 < D.width := hD.1
  refine GapPairsFail.bands_of_depth t _ _ true D.origin.1 1 (Or.inl rfl)
    (-(u : ℤ)) ((D.width : ℤ) + u - 1) ((D.width : ℤ) + u + g) ((w : ℤ) - u - g - 1) ?_ ?_
    (by omega) (by omega) (by omega) (by omega)
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨d₁, _, h₁, h₁', -, -, e₁, -⟩ := depths_of_mem_sites hx
      refine ⟨d₁, by omega, by omega, ?_⟩
      simpa using e₁
    · obtain ⟨d₁, _, h₁, h₁', -, -, e₁, -⟩ := depths_of_mem (Finset.mem_sdiff.mp hx).1
      refine ⟨d₁, h₁, by omega, ?_⟩
      simpa using e₁
  · intro x hx
    obtain ⟨hx, hnot⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨d₁, d₂, h₁, h₁', h₂, h₂', e₁, e₂⟩ := depths_of_mem hx
    have hout : d₁ < -((u + g : ℕ) : ℤ) ∨ (D.width : ℤ) + u + g ≤ d₁ := by
      by_contra h
      exact hnot (mem_of_depths (a := u+g) (b := v) (d₁ := d₁) (d₂ := d₂)
        (by omega) (by omega) h₂ h₂' e₁ e₂)
    rcases hout with h | h
    · refine ⟨d₁ + w, by omega, by omega, ?_⟩
      simpa using e₁
    · refine ⟨d₁, h, by omega, ?_⟩
      simpa using e₁

end SigmaModel.GapWallSeparation
