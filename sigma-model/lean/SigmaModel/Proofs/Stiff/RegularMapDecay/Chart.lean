module

public import SigmaModel.Proofs.Stiff.RegularMapDecay.Families
public import SigmaModel.Defs.Observations
import SigmaModel.Proofs.Compact.GridFacts.Weights
import SigmaModel.Proofs.Compact.MinimumMatch.GridGeometry

/-!
# The observation vertices of the finite map on a cut grid

For `RegularMapDecay` (P2:L2735–2736). The homogeneous terms of the observation discrepancy are
sums over blocks. A block with widths `n₁`, `n₂` has weights which depend on the widths only, and
there are at most four such pairs, so the coefficients are bounded uniformly in the grid.
-/

public section

namespace SigmaModel.RegularMapDecay

open Finset SigmaModel.Compact SigmaModel.DriftMapFold

variable {d : ℕ}

/-- The fine site at an offset from the lower left corner of a block. -/
private def offsetSite (g : Grid) (y : g.Y)
    (o : Fin (g.width y.1.val) × Fin (g.width y.2.val)) : g.X :=
  ((axisStart g.L g.remainder y.1.val + o.1.val : ℕ),
    (axisStart g.L g.remainder y.2.val + o.2.val : ℕ))

private theorem axisStart_succ (g : Grid) (y : ℕ) :
    axisStart g.L g.remainder (y + 1) = axisStart g.L g.remainder y + g.width y := by
  unfold axisStart Grid.width
  rw [Nat.mul_succ]
  split_ifs <;> omega

private theorem offset_lt {g : Grid} (hg : g.Legal) (y : ZMod g.coarse) {k : ℕ}
    (hk : k < g.width y.val) : axisStart g.L g.remainder y.val + k < g.fine := by
  have h₁ : axisStart g.L g.remainder (y.val + 1) ≤ axisStart g.L g.remainder g.coarse := by
    have h : y.val + 1 ≤ g.coarse := ZMod.val_lt y
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h) (min_le_min_right _ h)
  have h₂ : axisStart g.L g.remainder g.coarse = g.fine := by
    unfold axisStart
    rw [min_eq_right hg.2.2.2.2]
    unfold Grid.remainder
    have := hg.2.2.1
    omega
  rw [axisStart_succ] at h₁
  omega

private theorem offset_val {g : Grid} (hg : g.Legal) (y : ZMod g.coarse) {k : ℕ}
    (hk : k < g.width y.val) :
    ((axisStart g.L g.remainder y.val + k : ℕ) : ZMod g.fine).val =
      axisStart g.L g.remainder y.val + k :=
  ZMod.val_natCast_of_lt (offset_lt hg y hk)

private theorem offset_index {g : Grid} (hg : g.Legal) (y : ZMod g.coarse) {k : ℕ}
    (hk : k < g.width y.val) :
    (axisIndex g.L g.remainder (axisStart g.L g.remainder y.val + k) : ZMod g.coarse) = y := by
  rw [CompactMinimumComparison.axis_eq (y := y.val) (by have := hg.2.1; omega)
    (Nat.le_add_right _ _) (by rw [axisStart_succ]; omega), ZMod.natCast_zmod_val]

private theorem index_offsetSite {g : Grid} (hg : g.Legal) (y : g.Y)
    (o : Fin (g.width y.1.val) × Fin (g.width y.2.val)) : g.index (offsetSite g y o) = y := by
  unfold Grid.index offsetSite
  simp only [offset_val hg _ o.1.isLt, offset_val hg _ o.2.isLt, offset_index hg _ o.1.isLt,
    offset_index hg _ o.2.isLt, Prod.mk.eta]

private theorem offsetSite_injective {g : Grid} (hg : g.Legal) (y : g.Y) :
    Function.Injective (offsetSite g y) := by
  intro a b h
  have h₁ := congrArg (fun x : g.X => x.1.val) h
  have h₂ := congrArg (fun x : g.X => x.2.val) h
  simp only [offsetSite, offset_val hg _ a.1.isLt, offset_val hg _ b.1.isLt] at h₁
  simp only [offsetSite, offset_val hg _ a.2.isLt, offset_val hg _ b.2.isLt] at h₂
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private theorem offsetSite_surjective {g : Grid} (hg : g.Legal) (x : g.X) (y : g.Y)
    (hx : g.index x = y) : ∃ o, offsetSite g y o = x := by
  have h₁ := CompactMinimumComparison.partition_index g hg x 0
  have h₂ := CompactMinimumComparison.partition_index g hg x 1
  simp only [ite_true, one_ne_zero, ite_false, hx, axisStart_succ] at h₁ h₂
  refine ⟨(⟨x.1.val - axisStart g.L g.remainder y.1.val, by omega⟩,
    ⟨x.2.val - axisStart g.L g.remainder y.2.val, by omega⟩), ?_⟩
  unfold offsetSite
  refine Prod.ext ?_ ?_
  · change ((axisStart g.L g.remainder y.1.val +
      (x.1.val - axisStart g.L g.remainder y.1.val) : ℕ) : ZMod g.fine) = x.1
    rw [Nat.add_sub_cancel' h₁.1, ZMod.natCast_zmod_val]
  · change ((axisStart g.L g.remainder y.2.val +
      (x.2.val - axisStart g.L g.remainder y.2.val) : ℕ) : ZMod g.fine) = x.2
    rw [Nat.add_sub_cancel' h₂.1, ZMod.natCast_zmod_val]

/-- The bump on the offsets of a block with widths `n₁`, `n₂`. -/
private noncomputable def profile (φ : ℝ → ℝ) (n₁ n₂ : ℕ) (o : Fin n₁ × Fin n₂) : ℝ :=
  φ (((o.1.val : ℝ) - ((n₁ : ℝ) - 1) / 2) / n₁) *
    φ (((o.2.val : ℝ) - ((n₂ : ℝ) - 1) / 2) / n₂)

/-- The observation weights of a block with widths `n₁`, `n₂`. -/
private noncomputable def blockW (φ : ℝ → ℝ) (n₁ n₂ : ℕ) (o : Fin n₁ × Fin n₂) : ℝ :=
  profile φ n₁ n₂ o / ∑ o', profile φ n₁ n₂ o'

private theorem raw_offsetSite {g : Grid} (hg : g.Legal) (φ : ℝ → ℝ) (y : g.Y)
    (o : Fin (g.width y.1.val) × Fin (g.width y.2.val)) :
    g.raw φ y (offsetSite g y o) = profile φ (g.width y.1.val) (g.width y.2.val) o := by
  unfold Grid.raw
  rw [ite_eq_left (index_offsetSite hg y o)]
  unfold profile Grid.coord offsetSite
  simp only [offset_val hg _ o.1.isLt, offset_val hg _ o.2.isLt]
  simp only [Nat.cast_add, add_sub_cancel_left]

private theorem Q_offsetSite {g : Grid} (hg : g.Legal) (φ : ℝ → ℝ) (y : g.Y)
    (o : Fin (g.width y.1.val) × Fin (g.width y.2.val)) :
    g.Q φ y (offsetSite g y o) = blockW φ (g.width y.1.val) (g.width y.2.val) o := by
  have hsum : ∑ z, g.raw φ y z = ∑ o', profile φ (g.width y.1.val) (g.width y.2.val) o' := by
    simp only [← raw_offsetSite hg φ y]
    rw [← sum_image (f := fun z => g.raw φ y z) (g := offsetSite g y) (s := univ)
      fun a _ b _ h => offsetSite_injective hg y h]
    refine (sum_subset (subset_univ _) fun z _ hz => ?_).symm
    unfold Grid.raw
    rw [ite_eq_right]
    intro h
    obtain ⟨o', ho'⟩ := offsetSite_surjective hg z y h
    exact hz (mem_image.mpr ⟨o', mem_univ _, ho'⟩)
  unfold Grid.Q blockW
  rw [raw_offsetSite hg, hsum]

/-- A row of the observation matrix, written on the offsets of its block. -/
private theorem Q_row {g : Grid} (hg : g.Legal) (φ : ℝ → ℝ) (y : g.Y) (x : g.X) :
    g.Q φ y x = ∑ o, if offsetSite g y o = x then
      blockW φ (g.width y.1.val) (g.width y.2.val) o else 0 := by
  by_cases hx : g.index x = y
  · obtain ⟨o, ho⟩ := offsetSite_surjective hg x y hx
    rw [sum_eq_single o]
    · rw [ite_eq_left ho, ← Q_offsetSite hg, ho]
    · intro b _ hb
      rw [ite_eq_right]
      exact fun h => hb (offsetSite_injective hg y (h.trans ho.symm))
    · exact fun h => (h (mem_univ o)).elim
  · have h₁ : g.Q φ y x = 0 := by
      unfold Grid.Q Grid.raw
      rw [ite_eq_right hx, zero_div]
    rw [h₁]
    refine (sum_eq_zero fun o _ => ?_).symm
    rw [ite_eq_right]
    exact fun h => hx (h ▸ index_offsetSite hg y o)

/-- The observation vertices of a fixed degree. -/
theorem chart_family (d L m : ℕ) (hm : m ≤ 6) (hL : 10 ≤ L) (φ : ℝ → ℝ) (hφ : IsBump φ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (g : Grid), g.Legal → g.L = L →
      ∀ F : Field d g.X g.Y, F.cell = g.index →
        ∃ (A : Type) (_ : Fintype A) (V : F.Family A N), ∀ u v,
          ∑ a, (V.V a).eval u v = driftChartTerm m (g.Q φ) u v := by
  classical
  have hcoef (n₁ n₂ : ℕ) := chart_block_slot_sum (d := d) (m := m)
    (blockChartTensor (d := d) (blockW φ n₁ n₂) m)
  choose co hco using hcoef
  set S : ℕ → ℕ → ℝ := fun n₁ n₂ => ∑ k, |co n₁ n₂ k| with hS
  have hS0 (n₁ n₂ : ℕ) : 0 ≤ S n₁ n₂ := sum_nonneg fun _ _ => abs_nonneg _
  set N : ℝ := ∑ n₁ ∈ ({L, L + 1} : Finset ℕ), ∑ n₂ ∈ ({L, L + 1} : Finset ℕ), S n₁ n₂ with hN
  have hN0 : 0 ≤ N := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hS0 _ _
  refine ⟨N, hN0, ?_⟩
  intro g hg hgL F hcell
  have hwidth (k : ℕ) : g.width k ∈ ({L, L + 1} : Finset ℕ) := by
    unfold Grid.width
    rw [hgL]
    split_ifs <;> simp
  have hSN (y : g.Y) : S (g.width y.1.val) (g.width y.2.val) ≤ N := by
    refine le_trans ?_ (single_le_sum
      (f := fun n₁ => ∑ n₂ ∈ ({L, L + 1} : Finset ℕ), S n₁ n₂)
      (fun _ _ => sum_nonneg fun _ _ => hS0 _ _) (hwidth y.1.val))
    exact single_le_sum (f := fun n₂ => S (g.width y.1.val) n₂) (fun _ _ => hS0 _ _)
      (hwidth y.2.val)
  let K (y : g.Y) := Fin m → (Fin (g.width y.1.val) × Fin (g.width y.2.val) ⊕ Unit) × Fin d
  let V (p : Σ y : g.Y, K y) : ActionMonomial d g.X g.Y :=
    ⟨m, fun j => (Sum.elim (fun o => .inl (offsetSite g p.1 o)) (fun _ => .inr p.1) (p.2 j).1,
      (p.2 j).2), co (g.width p.1.1.val) (g.width p.1.2.val) p.2⟩
  have hspread (p : Σ y : g.Y, K y) : F.spread (V p) p.1 = 0 := by
    refine sum_eq_zero fun j _ => ?_
    change F.δ (F.label (Sum.elim (fun o => .inl (offsetSite g p.1 o)) (fun _ => .inr p.1)
      (p.2 j).1)) p.1 = 0
    cases (p.2 j).1 with
    | inl o =>
      change F.δ (F.cell (offsetSite g p.1 o)) p.1 = 0
      rw [hcell, index_offsetSite hg, F.δ_self]
    | inr _ => exact F.δ_self _
  have hweight (p : Σ y : g.Y, K y) :
      F.weight (V p) p.1 = |co (g.width p.1.1.val) (g.width p.1.2.val) p.2| := by
    unfold Field.weight
    rw [hspread, mul_zero, Real.exp_zero, mul_one]
  refine ⟨Σ y : g.Y, K y, inferInstance, ⟨V, Sigma.fst, fun _ => hm, fun y => ?_⟩,
    fun u v => ?_⟩
  · simp only [hweight]
    rw [sum_filter, Fintype.sum_sigma]
    simp only [sum_ite_irrel, sum_const_zero]
    rw [sum_ite_eq' univ y, ite_eq_left (mem_univ y)]
    exact hSN y
  · have hrow (y : g.Y) : ∑ x, g.Q φ y x ≠ 0 := by
      rw [CompactGridFacts.Q_sum hφ hg (hgL ▸ hL) y]
      exact one_ne_zero
    rw [chart_term_sum_rows m (g.Q φ) hrow, Fintype.sum_sigma]
    refine sum_congr rfl fun y _ => ?_
    have hw : ∑ o, blockW φ (g.width y.1.val) (g.width y.2.val) o ≠ 0 := by
      have h : ∑ x, g.Q φ y x = ∑ o, blockW φ (g.width y.1.val) (g.width y.2.val) o := by
        simp only [Q_row hg φ y]
        rw [sum_comm]
        simp only [sum_ite_eq, mem_univ, ite_true]
      rw [← h]
      exact hrow y
    have hQ : (fun (_ : Unit) x => g.Q φ y x) = fun (_ : Unit) x =>
        ∑ o, if offsetSite g y o = x then
          blockW φ (g.width y.1.val) (g.width y.2.val) o else 0 :=
      funext fun _ => funext fun x => Q_row hg φ y x
    have h := chart_term_eq_blockChartTensor (d := d) (X := g.X) (Y := Unit)
      (blockW φ (g.width y.1.val) (g.width y.2.val)) hw (fun _ => offsetSite g y) m u
      (fun _ => v y)
    rw [← hQ] at h
    rw [h]
    refine Eq.trans ?_ (Fintype.sum_unique _).symm
    rw [hco]
    refine sum_congr rfl fun k _ => ?_
    refine congrArg (co (g.width y.1.val) (g.width y.2.val) k * ·)
      (prod_congr rfl fun j _ => ?_)
    change Sum.elim u v (Sum.elim (fun o => .inl (offsetSite g y o)) (fun _ => .inr y)
      (k j).1) (k j).2 = _
    cases (k j).1 <;> rfl

end SigmaModel.RegularMapDecay
