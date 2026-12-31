module

public import SigmaModel.Proofs.Gap.OpeningTails.Interaction
public import SigmaModel.Proofs.Gap.RingEntropyStep.Torus
public import SigmaModel.Defs.Gap.Annulus
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Positivity

/-!
# The openings in lifted coordinates (towards `GapOpeningTails`)

P2:L5922–5929. Coordinates from the origin of `D` in the window `[-z, w - z)²`. The interaction
of sites outside `D_z`, or deep enough in the four openings, with a box around the core.
-/

public section

namespace SigmaModel.GapOpeningTails

open Gap GapRingEntropyStep

variable {w : ℕ}

/-- The sites of an enlargement of `D` in lifted coordinates. -/
theorem expandAxes_sites (D : Rectangle w) (a b : ℕ) :
    (D.expandAxes a b).sites =
      (box (-(a : ℤ)) (D.width + a) (-(b : ℤ)) (D.height + b)).image (emb D.origin) := by
  have e : D.expandAxes a b = Rectangle.mk (emb D.origin (-(a : ℤ), -(b : ℤ)))
      (D.width + 2 * a) (D.height + 2 * b) := by
    unfold Rectangle.expandAxes
    congr 1
    simp only [emb, Int.cast_neg, Int.cast_natCast]
    rw [sub_eq_add_neg, Prod.neg_mk]
  rw [e, rectangle_sites_emb]
  congr 2 <;> push_cast <;> ring

theorem expand_sites (D : Rectangle w) (a : ℕ) :
    (D.expand a).sites =
      (box (-(a : ℤ)) (D.width + a) (-(a : ℤ)) (D.height + a)).image (emb D.origin) :=
  expandAxes_sites D a a

/-- The fundamental window starting at `-z` in both coordinates. -/
@[expose] def window (w z : ℕ) : Finset (ℤ × ℤ) := box (-(z : ℤ)) (-z + w) (-z) (-z + w)

theorem exists_rep [NeZero w] (o : Site w w) (z : ℕ) (x : Site w w) :
    ∃ π ∈ window w z, emb o π = x := by
  have h1 := ZMod.val_lt (x.1 - o.1 + (z : ZMod w))
  have h2 := ZMod.val_lt (x.2 - o.2 + (z : ZMod w))
  refine ⟨(((x.1 - o.1 + (z : ZMod w)).val : ℤ) - z,
    ((x.2 - o.2 + (z : ZMod w)).val : ℤ) - z), ?_, ?_⟩
  · rw [window, mem_box]
    dsimp only
    omega
  · simp only [emb, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel_right]
    exact Prod.ext (by simp) (by simp)

/-- Membership in a part of the window is membership of the coordinates. -/
theorem emb_mem_image {o : Site w w} {z : ℕ} {s : Finset (ℤ × ℤ)} (hs : s ⊆ window w z)
    {π : ℤ × ℤ} (hπ : π ∈ window w z) : emb o π ∈ s.image (emb o) ↔ π ∈ s := by
  refine ⟨fun h => ?_, Finset.mem_image_of_mem _⟩
  obtain ⟨π', hπ', e⟩ := Finset.mem_image.mp h
  have := emb_injOn o (-(z : ℤ)) (-(z : ℤ)) (hs hπ') hπ e
  exact this ▸ hπ'

private theorem siteDist_emb (o : Site w w) (π β : ℤ × ℤ) :
    siteDist (emb o π) (emb o β) =
      (((π.1 - β.1 : ℤ) : ZMod w).valMinAbs).natAbs +
        (((π.2 - β.2 : ℤ) : ZMod w).valMinAbs).natAbs := by
  simp only [siteDist, emb, Prod.fst_add, Prod.snd_add, add_sub_add_left_eq_sub, Int.cast_sub]

/-- The box around the core, of depth `p` below `D` and `q` above it. -/
@[expose] def coreBox (D : Rectangle w) (u g p q : ℕ) : Finset (ℤ × ℤ) :=
  box (-((u + g : ℕ) : ℤ)) (D.width + (u + g : ℕ)) (-(p : ℤ)) (D.height + q)

/-- The columns of the openings. -/
@[expose] def Column (D : Rectangle w) (u g : ℕ) (x : ℤ) : Prop :=
  (-((u + g : ℕ) : ℤ) ≤ x ∧ x < -(u : ℤ)) ∨
    ((D.width : ℤ) + u ≤ x ∧ x < (D.width : ℤ) + u + g)

/-- A site outside `D_z` is far from the core box. -/
private theorem far [NeZero w] {D : Rectangle w} {z u g p q L : ℕ}
    (hu : u + g + L ≤ z) (hp : p + L ≤ z) (hq : q + L ≤ z) {π β : ℤ × ℤ}
    (hπ : π ∈ window w z)
    (hout : π ∉ box (-(z : ℤ)) (D.width + z) (-(z : ℤ)) (D.height + z))
    (hβ : β ∈ coreBox D u g p q) :
    L ≤ siteDist (emb D.origin π) (emb D.origin β) := by
  rw [window, mem_box] at hπ
  rw [mem_box] at hout
  rw [coreBox, mem_box] at hβ
  rw [siteDist_emb]
  by_cases h : (D.width : ℤ) + z ≤ π.1
  · refine le_trans ?_ (Nat.le_add_right _ _)
    have h0 : 0 ≤ π.1 - β.1 := by omega
    apply le_natAbs_valMinAbs_intCast <;> rw [abs_of_nonneg h0] <;> omega
  · have h' : (D.height : ℤ) + z ≤ π.2 := by omega
    refine le_trans ?_ (Nat.le_add_left _ _)
    have h0 : 0 ≤ π.2 - β.2 := by omega
    apply le_natAbs_valMinAbs_intCast <;> rw [abs_of_nonneg h0] <;> omega

/-- The interaction with the core box of sites which are outside `D_z`, or lie in the openings at
distance more than `n` from the rows of the box. P2:L5922–5929. -/
theorem interaction_openings [NeZero w] {C c ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hρc : 2 * ρ ≤ c) (D : Rectangle w) {z u g p q n L : ℕ} (hfit : D.height + 3 * z ≤ w)
    (hu : u + g + L ≤ z) (hp : p + L ≤ z) (hq : q + L ≤ z) (A : Finset (Site w w))
    (hA : ∀ x ∈ A, ∃ π ∈ window w z, emb D.origin π = x ∧
      (π ∈ box (-(z : ℤ)) (D.width + z) (-(z : ℤ)) (D.height + z) →
        Column D u g π.1 ∧ (π.2 < -(p : ℤ) - n ∨ (D.height : ℤ) + q + n ≤ π.2))) :
    interaction C c A ((coreBox D u g p q).image (emb D.origin)) ≤
      C * (2 * (4 / ρ) ^ 2) *
        (((coreBox D u g p q).image (emb D.origin)).card * Real.exp (-ρ * L) +
          4 * g * Real.exp (-ρ * n) * (1 - Real.exp (-ρ))⁻¹) := by
  set I : Finset (ℕ × Bool × Bool × ℕ) :=
    (Finset.range g ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ Finset.range z).filter
      (fun i => (bif i.2.2.1 then q else p) + n + i.2.2.2 < z) with hI
  set φ : ℕ × Bool × Bool × ℕ → Site w w := fun i => emb D.origin
    (bif i.2.1 then (D.width : ℤ) + u + i.1 else -((u + g : ℕ) : ℤ) + i.1,
      bif i.2.2.1 then (D.height : ℤ) + q + n + i.2.2.2 else -(p : ℤ) - n - 1 - i.2.2.2) with hφ
  refine (interaction_le_far_add_family hC hρ hρ1 hρc A _ I φ (fun i => n + i.2.2.2) L
    ?_ ?_).trans ?_
  · intro x hx
    obtain ⟨π, hπ, rfl, h⟩ := hA x hx
    by_cases hin : π ∈ box (-(z : ℤ)) (D.width + z) (-(z : ℤ)) (D.height + z)
    swap
    · refine Or.inl fun b hb => ?_
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hb
      exact far hu hp hq hπ hin hβ
    refine Or.inr (Finset.mem_image.mpr ?_)
    obtain ⟨hcol, hrow⟩ := h hin
    rw [mem_box] at hin
    have hk : ∃ k < g, ∃ right : Bool,
        (bif right then (D.width : ℤ) + u + k else -((u + g : ℕ) : ℤ) + k) = π.1 := by
      rcases hcol with h | h
      · exact ⟨(π.1 + (u + g : ℕ)).toNat, by omega, false, by rw [Bool.cond_false]; omega⟩
      · exact ⟨(π.1 - D.width - u).toNat, by omega, true, by rw [Bool.cond_true]; omega⟩
    have hj : ∃ j < z, ∃ top : Bool, (bif top then q else p) + n + j < z ∧
        (bif top then (D.height : ℤ) + q + n + j else -(p : ℤ) - n - 1 - j) = π.2 := by
      rcases hrow with h | h
      · refine ⟨(-(p : ℤ) - n - 1 - π.2).toNat, by omega, false, ?_, ?_⟩
        · rw [Bool.cond_false]; omega
        · rw [Bool.cond_false]; omega
      · refine ⟨(π.2 - D.height - q - n).toNat, by omega, true, ?_, ?_⟩
        · rw [Bool.cond_true]; omega
        · rw [Bool.cond_true]; omega
    obtain ⟨k, hk, right, ek⟩ := hk
    obtain ⟨j, hj, top, hjz, ej⟩ := hj
    refine ⟨(k, right, top, j), ?_, ?_⟩
    · rw [hI, Finset.mem_filter]
      exact ⟨by simp [hk, hj], hjz⟩
    · simp only [hφ, ek, ej, Prod.mk.eta]
  · rintro ⟨k, right, top, j⟩ hi b hb
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hb
    rw [hI, Finset.mem_filter] at hi
    have hz := hi.2
    dsimp only at hz
    rw [coreBox, mem_box] at hβ
    simp only [hφ, siteDist_emb]
    refine le_trans ?_ (Nat.le_add_left _ _)
    cases top
    · rw [Bool.cond_false] at hz
      simp only [Bool.cond_false]
      have h0 : -(p : ℤ) - n - 1 - j - β.2 ≤ 0 := by omega
      apply le_natAbs_valMinAbs_intCast <;> rw [abs_of_nonpos h0] <;> omega
    · rw [Bool.cond_true] at hz
      simp only [Bool.cond_true]
      have h0 : 0 ≤ (D.height : ℤ) + q + n + j - β.2 := by omega
      apply le_natAbs_valMinAbs_intCast <;> rw [abs_of_nonneg h0] <;> omega
  · refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
    have hx1 : Real.exp (-ρ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hgeom : ∑ j ∈ Finset.range z, Real.exp (-ρ * j) ≤ (1 - Real.exp (-ρ))⁻¹ := by
      have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := z) (Real.exp_pos (-ρ)).le hx1
      simpa [← Real.exp_nat_mul, mul_comm, ← Finset.range_eq_Ico] using h
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => (Real.exp_pos _).le).trans ?_
    have hsplit : ∀ j : ℕ, Real.exp (-ρ * ((n + j : ℕ) : ℝ)) =
        Real.exp (-ρ * n) * Real.exp (-ρ * j) := fun j => by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    simp only [Finset.sum_product, hsplit, Finset.sum_const, Finset.card_range,
      Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, ← Finset.mul_sum]
    refine le_of_eq_of_le (b := 4 * (g : ℝ) * Real.exp (-ρ * n) *
      ∑ j ∈ Finset.range z, Real.exp (-ρ * j)) (by push_cast; ring) ?_
    exact mul_le_mul_of_nonneg_left hgeom (by positivity)

end SigmaModel.GapOpeningTails
