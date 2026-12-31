module

public import SigmaModel.Proofs.Tilt.CumulantDiameter.Gaps
public import SigmaModel.Proofs.Tilt.CumulantDiameter.Footprint

/-! The two intervals of microscopic rows for `TiltCumulantDiameter`, P2:L5247–5249. -/

public section

open Finset SigmaModel.TiltPathTranslates

namespace SigmaModel.TiltCumulantDiameter

@[expose] def bandCoord {m : ℕ} (first : Bool) (x : Site m m) : ZMod m :=
  if first then x.1 else x.2

/-- Bounds for a lifted microscopic coordinate when a coarse interval is enlarged
by `H` blocks on either side. -/
theorem enlarged_interval {B H lo hi t : ℕ} {δ : ℤ} (ht₁ : lo ≤ t) (ht₂ : t ≤ hi)
    (hδ : δ.natAbs ≤ H * B) :
    ∃ k : ℕ, k ≤ (hi - lo + 2 * H) * B ∧
      (B : ℤ) * t + δ = (B : ℤ) * ((lo : ℤ) - H) + k := by
  let z : ℤ := (B : ℤ) * t + δ - (B : ℤ) * ((lo : ℤ) - H)
  have hm₁ := mul_le_mul_of_nonneg_left (by exact_mod_cast ht₁ : (lo : ℤ) ≤ t)
    (show 0 ≤ (B : ℤ) by positivity)
  have hm₂ := mul_le_mul_of_nonneg_left (by exact_mod_cast ht₂ : (t : ℤ) ≤ hi)
    (show 0 ≤ (B : ℤ) by positivity)
  have hδ' : (δ.natAbs : ℤ) ≤ (H : ℤ) * B := by exact_mod_cast hδ
  have hδ₁ : -(H : ℤ) * B ≤ δ := by rw [neg_mul]; omega
  have hδ₂ : δ ≤ (H : ℤ) * B := by omega
  have hz : 0 ≤ z := by dsimp [z]; linarith only [hm₁, hδ₁]
  have hle : lo ≤ hi := ht₁.trans ht₂
  refine ⟨z.toNat, ?_, ?_⟩
  · have h : (z.toNat : ℤ) ≤ (((hi - lo + 2 * H) * B : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hz]
      push_cast [hle]
      dsimp [z]
      linarith only [hm₂, hδ₂]
    exact_mod_cast h
  · rw [Int.toNat_of_nonneg hz]
    dsimp [z]
    ring

private theorem relative_row {m B : ℕ} [NeZero m]
    (u w : ZMod m) {v : ℕ} (hv : (v : ZMod m) = w - u) (δ : ℤ) :
    let f := scaleHom m B (m * B) (Nat.mul_comm _ _)
    f w + (δ : ZMod (m * B)) = f u + (((B : ℤ) * v + δ : ℤ) : ZMod (m * B)) := by
  dsimp only
  rw [Int.cast_add, ← add_assoc, ← scaleHom_intCast (Nat.mul_comm m B),
    Int.cast_natCast, hv, ← map_add, add_sub_cancel]

private theorem row_in_band {m B H lo hi t start : ℕ} [NeZero m] {δ : ℤ}
    {y : ZMod (m * B)} (o : ZMod (m * B)) (hstart : start ≤ lo)
    (ht₁ : lo ≤ t) (ht₂ : t ≤ hi) (hδ : δ.natAbs ≤ H * B)
    (hy : y = o + (((B : ℤ) * ((t : ℤ) - start + H) + δ : ℤ) : ZMod (m * B))) :
    ∃ k ≤ (hi - lo + 2 * H) * B,
      y = o + (((lo - start) * B + k : ℕ) : ZMod (m * B)) := by
  obtain ⟨k, hk, he⟩ := enlarged_interval ht₁ ht₂ hδ
  refine ⟨k, hk, ?_⟩
  have hz : (B : ℤ) * ((t : ℤ) - start + H) + δ =
      (((lo - start) * B + k : ℕ) : ℤ) := by
    push_cast [hstart]
    linarith only [he]
  rw [hy, hz, Int.cast_natCast]

/-- The union of the footprints on each side of the cuts. -/
def bandSites {m B p : ℕ} (F : Fin p → Finset (Site (m * B) (m * B)))
    (I : Finset (Fin p)) : Finset (Site (m * B) (m * B)) :=
  I.biUnion F

theorem mem_bandSites {m B p : ℕ} {F : Fin p → Finset (Site (m * B) (m * B))}
    {I : Finset (Fin p)} {y : Site (m * B) (m * B)} :
    y ∈ bandSites F I ↔ ∃ i ∈ I, y ∈ F i :=
  mem_biUnion

/-- A coordinate with two long arcs admits a partition with two gaps, allowing
each footprint to extend by `H` blocks around its coarse anchor. -/
theorem separate_footprints {m B p H g : ℕ} [NeZero m] (x : Fin p → Site m m)
    (F : Fin p → Finset (Site (m * B) (m * B))) (first : Bool) (i k : Fin p)
    (hg : 0 < g) (hH : 2 * H ≤ g)
    (hgap : (p + 1) * g ≤ (bandCoord first (x k) - bandCoord first (x i)).valMinAbs.natAbs)
    (hF : ∀ a, ∀ y ∈ F a, ∃ δ : ℤ, δ.natAbs ≤ H * B ∧
      bandCoord first y = scaleHom m B _ (Nat.mul_comm _ _) (bandCoord first (x a)) + δ) :
    ∃ I : Finset (Fin p), I.Nonempty ∧ I ≠ univ ∧
      CountBandsSeparated ((g + 1 - 2 * H) * B) (bandSites F I) (bandSites F (univ \ I)) := by
  classical
  let v (a : Fin p) := (bandCoord first (x a) - bandCoord first (x i)).val
  have hvi : v i = 0 := by simp [v]
  have hv (a : Fin p) : v a < m := ZMod.val_lt _
  have ⟨ht₁, ht₂⟩ :=
    cyclicDist_le_val_and_complement (bandCoord first (x k) - bandCoord first (x i))
  have h₁ : (p + 1) * g ≤ v k := hgap.trans ht₁
  have h₂ : (p + 1) * g ≤ m - v k := hgap.trans ht₂
  obtain ⟨l, _, hlg, hleft⟩ := exists_empty_interval v 0 hg
  obtain ⟨r, hr, hrg, hright⟩ := exists_empty_interval v (v k) hg
  have hkleft : l + g ≤ v k := by omega
  have hrm : r + g ≤ m := by omega
  have hl : 0 < l := by have := hleft i; omega
  have hkr : v k < r := by have := hright k; omega
  let I := univ.filter fun a => l + g ≤ v a ∧ v a < r
  refine ⟨I, ⟨k, by simp [I, hkleft, hkr]⟩, ?_, ?_⟩
  · intro e
    have hi : i ∈ I := e.symm ▸ mem_univ _
    simp [I, hvi, show ¬ l + g ≤ 0 by omega] at hi
  have hL : l + g ≤ r - 1 := by omega
  have hR : r + g ≤ m + l - 1 := by omega
  let a := (r - 1 - (l + g) + 2 * H) * B
  let b := (m + l - 1 - (r + g) + 2 * H) * B
  let s := (g + 1 - 2 * H) * B
  let f := scaleHom m B (m * B) (Nat.mul_comm _ _)
  let o : ZMod (m * B) := f (bandCoord first (x i)) + (((B : ℤ) * ((l + g : ℕ) - (H : ℤ))) : ℤ)
  have start_right : (r + g - (l + g)) * B = a + s := by
    dsimp [a, s]
    rw [← Nat.add_mul]
    congr 1
    omega
  refine Or.inr (Or.inr ⟨first, o, a, b, s, s, ?_, le_rfl, le_rfl, ?_, ?_⟩)
  · dsimp [a, b, s]
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    congr 1
    omega
  · intro y hy
    obtain ⟨j, hj, hy⟩ := mem_biUnion.mp hy
    have hj' : l + g ≤ v j ∧ v j < r := (mem_filter.mp hj).2
    obtain ⟨δ, hδ, hy'⟩ := hF j y hy
    have hvj : (v j : ZMod m) = bandCoord first (x j) - bandCoord first (x i) :=
      ZMod.natCast_zmod_val _
    have hrow : bandCoord first y = o +
        (((B : ℤ) * ((v j : ℤ) - (l + g : ℕ) + H) + δ : ℤ) : ZMod (m * B)) := by
      rw [hy', relative_row _ _ hvj]
      dsimp [o]
      push_cast
      ring
    obtain ⟨e, he, hye⟩ := row_in_band o le_rfl hj'.1 (by omega : v j ≤ r - 1) hδ hrow
    exact ⟨e, he, by simpa [bandCoord] using hye⟩
  · intro y hy
    obtain ⟨j, hj, hy⟩ := mem_biUnion.mp hy
    have hj' := (mem_sdiff.mp hj).2
    let t := if v j < l then v j + m else v j
    have ht : r + g ≤ t ∧ t ≤ m + l - 1 := by
      dsimp [t]
      specialize hv j
      have hh := hleft j
      have hh' := hright j
      simp only [I, mem_filter, mem_univ, true_and, not_and_or, not_le, not_lt] at hj'
      split_ifs <;> omega
    have hvj : (t : ZMod m) = bandCoord first (x j) - bandCoord first (x i) := by
      dsimp [t]
      split_ifs <;> simp [v]
    obtain ⟨δ, hδ, hy'⟩ := hF j y hy
    have hrow : bandCoord first y = o +
        (((B : ℤ) * ((t : ℤ) - (l + g : ℕ) + H) + δ : ℤ) : ZMod (m * B)) := by
      rw [hy', relative_row _ _ hvj]
      dsimp [o]
      push_cast
      ring
    obtain ⟨e, he, hye⟩ := row_in_band o (by omega : l + g ≤ r + g) ht.1 ht.2 hδ hrow
    exact ⟨e, he, by rwa [start_right] at hye⟩

end SigmaModel.TiltCumulantDiameter
