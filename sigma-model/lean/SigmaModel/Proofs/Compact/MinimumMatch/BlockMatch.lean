module

public import SigmaModel.Proofs.Compact.MinimumMatch.MatchGeometry
import Mathlib.Data.Fin.Rev

/-!
# Block weights under signed matches, P2:L973–978 and L1068.
-/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact Finset

/-- Offset correspondence preserves the interval for a translation and
reverses it for a reflection. -/
@[expose] def signedOffset {a b : ℕ} (h : a = b) (sg : ℤ) : Fin a ≃ Fin b :=
  (if sg = 1 then Equiv.refl (Fin a) else Fin.revPerm).trans (finCongr h)

theorem signedOffset_val {a b : ℕ} (h : a = b) (sg : ℤ) (d : Fin a) :
    ((signedOffset h sg) d).val = if sg = 1 then d.val else a - (d.val + 1) := by
  by_cases hs : sg = 1
  · simp [signedOffset, hs]
  · simp [signedOffset, hs, Fin.revPerm, Fin.rev]

/-- Matching block offsets give a bijection of the two fine blocks. -/
@[expose] noncomputable def blockMatchEquiv {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    (Y : g.Y) (Y' : g'.Y) (sg : Fin 2 → ℤ)
    (hw₀ : g.width Y.1.val = g'.width Y'.1.val)
    (hw₁ : g.width Y.2.val = g'.width Y'.2.val) : g.block Y ≃ g'.block Y' :=
  (blockOffsetEquiv g hg Y).trans
    (((signedOffset hw₀ (sg 0)).prodCongr (signedOffset hw₁ (sg 1))).trans
      (blockOffsetEquiv g' hg' Y').symm)

theorem blockMatch_offset {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    (Y : g.Y) (Y' : g'.Y) (sg : Fin 2 → ℤ)
    (hw₀ : g.width Y.1.val = g'.width Y'.1.val)
    (hw₁ : g.width Y.2.val = g'.width Y'.2.val) (x : g.block Y) :
    let y := blockMatchEquiv hg hg' Y Y' sg hw₀ hw₁ x
    (offset g' y.val).1 = (if sg 0 = 1 then (offset g x.val).1
      else g.width Y.1.val - ((offset g x.val).1 + 1)) ∧
    (offset g' y.val).2 = (if sg 1 = 1 then (offset g x.val).2
      else g.width Y.2.val - ((offset g x.val).2 + 1)) := by
  dsimp only
  let d := blockOffsetEquiv g hg Y x
  have he := (blockOffsetEquiv g' hg' Y').apply_symm_apply
    (((signedOffset hw₀ (sg 0)).prodCongr (signedOffset hw₁ (sg 1))) d)
  have he₀ := congrArg (fun p => p.1.val) he
  have he₁ := congrArg (fun p => p.2.val) he
  change (offset g' (blockMatchEquiv hg hg' Y Y' sg hw₀ hw₁ x).val).1 =
    (signedOffset hw₀ (sg 0) d.1).val at he₀
  change (offset g' (blockMatchEquiv hg hg' Y Y' sg hw₀ hw₁ x).val).2 =
    (signedOffset hw₁ (sg 1) d.2).val at he₁
  rw [he₀, he₁, signedOffset_val, signedOffset_val]
  exact ⟨rfl, rfl⟩

/-- Bump weights are equal for two reflected or translated offsets. -/
private theorem bump_offset_eq {φ : ℝ → ℝ} (hφ : IsBump φ)
    {a b d d' : ℕ} (h : a = b) (_ha : 0 < a) (hd : d < a)
    (sg : ℤ) (hdd : d' = if sg = 1 then d else a - (d + 1)) :
    φ (((d : ℝ) - ((a : ℝ) - 1) / 2) / a) =
      φ (((d' : ℝ) - ((b : ℝ) - 1) / 2) / b) := by
  subst b
  by_cases hs : sg = 1
  · simp [hs] at hdd
    rw [hdd]
  · simp [hs] at hdd
    have hc : (d' : ℝ) = a - d - 1 := by
      have he : d' + d + 1 = a := by omega
      have hi : (d' : ℝ) + d + 1 = a := by exact_mod_cast he
      linarith
    rw [hc, show (((a : ℝ) - d - 1 - ((a : ℝ) - 1) / 2) / a) =
        -(((d : ℝ) - ((a : ℝ) - 1) / 2) / a) by ring, hφ.even]

theorem blockMatch_raw {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    {φ : ℝ → ℝ} (hφ : IsBump φ)
    (Y : g.Y) (Y' : g'.Y) (sg : Fin 2 → ℤ)
    (hw₀ : g.width Y.1.val = g'.width Y'.1.val)
    (hw₁ : g.width Y.2.val = g'.width Y'.2.val) (x : g.block Y) :
    g.raw φ Y x.val = g'.raw φ Y' (blockMatchEquiv hg hg' Y Y' sg hw₀ hw₁ x).val := by
  let y := blockMatchEquiv hg hg' Y Y' sg hw₀ hw₁ x
  have hx : g.index x.val = Y := (Finset.mem_filter.mp x.property).2
  have hy : g'.index y.val = Y' := (Finset.mem_filter.mp y.property).2
  have h₀ := partition_index g hg x.val 0
  have h₁ := partition_index g hg x.val 1
  have h₀' := partition_index g' hg' y.val 0
  have h₁' := partition_index g' hg' y.val 1
  simp [hx] at h₀ h₁
  simp [hy] at h₀' h₁'
  have hx₀ : ((offset g x.val).1 : ℝ) =
      (x.val.1.val : ℝ) - axisStart g.L g.remainder Y.1.val := by
    simp [offset, hx, Nat.cast_sub h₀.1]
  have hx₁ : ((offset g x.val).2 : ℝ) =
      (x.val.2.val : ℝ) - axisStart g.L g.remainder Y.2.val := by
    simp [offset, hx, Nat.cast_sub h₁.1]
  have hy₀ : ((offset g' y.val).1 : ℝ) =
      (y.val.1.val : ℝ) - axisStart g'.L g'.remainder Y'.1.val := by
    simp [offset, hy, Nat.cast_sub h₀'.1]
  have hy₁ : ((offset g' y.val).2 : ℝ) =
      (y.val.2.val : ℝ) - axisStart g'.L g'.remainder Y'.2.val := by
    simp [offset, hy, Nat.cast_sub h₁'.1]
  obtain ⟨hd₀, hd₁⟩ := blockMatch_offset hg hg' Y Y' sg hw₀ hw₁ x
  have hdx := offset_bound g hg x.val
  rw [hx] at hdx
  have hwpos (Y : ℕ) : 0 < g.width Y := by
    unfold Grid.width
    have := hg.2.1
    omega
  change g.raw φ Y x.val = g'.raw φ Y' y.val
  simp only [Grid.raw, hx, hy, ite_true, Grid.coord, ← hx₀, ← hx₁, ← hy₀, ← hy₁]
  exact congrArg₂ (· * ·) (bump_offset_eq hφ hw₀ (hwpos _) hdx.1 _ hd₀)
    (bump_offset_eq hφ hw₁ (hwpos _) hdx.2 _ hd₁)

theorem blockMatch_Q {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    {φ : ℝ → ℝ} (hφ : IsBump φ)
    (Y : g.Y) (Y' : g'.Y) (sg : Fin 2 → ℤ)
    (hw₀ : g.width Y.1.val = g'.width Y'.1.val)
    (hw₁ : g.width Y.2.val = g'.width Y'.2.val) (x : g.block Y) :
    g.Q φ Y x.val = g'.Q φ Y' (blockMatchEquiv hg hg' Y Y' sg hw₀ hw₁ x).val := by
  have hsum (g : Grid) (Y : g.Y) :
      ∑ x : g.X, g.raw φ Y x = ∑ x : g.block Y, g.raw φ Y x.val := by
    rw [Finset.sum_coe_sort]
    unfold Grid.block
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by
      by_cases h : g.index x = Y <;> simp [Grid.raw, h]
  rw [Grid.Q, Grid.Q, blockMatch_raw hg hg' hφ Y Y' sg hw₀ hw₁ x, hsum g Y, hsum g' Y']
  congr 1
  exact Fintype.sum_equiv (blockMatchEquiv hg hg' Y Y' sg hw₀ hw₁)
    (fun x => g.raw φ Y x.val) (fun x => g'.raw φ Y' x.val)
    (blockMatch_raw hg hg' hφ Y Y' sg hw₀ hw₁)

end SigmaModel.CompactMinimumComparison
