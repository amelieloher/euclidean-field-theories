module

public import SigmaModel.Proofs.Pred.Distance.CutGeometry
public import SigmaModel.Proofs.Compact.LocalCentres.Offsets

/-! Decreasing profiles summed over a cut block, P2:L2452–2457 and P2:L3253–3256. -/

public section

namespace SigmaModel.Pred.Distance

open Compact CompactLocalCentres

private theorem width_le (g : Grid) (j : ℕ) : g.width j ≤ g.L+1 := by
  unfold Grid.width
  split <;> omega

private def blockPoint (g : Grid) (Y : g.Y)
    (p : Fin (g.width Y.1.val) × Fin (g.width Y.2.val)) : g.X :=
  fineOfBlock g Y ![p.1.val,p.2.val]

private theorem point_offsets (g : Grid) (Y : g.Y)
    (p : Fin (g.width Y.1.val) × Fin (g.width Y.2.val)) :
    ∀ i : Fin 2, (![p.1.val,p.2.val] : Fin 2 → ℕ) i < g.width (axis Y i).val := by
  intro i
  fin_cases i
  · simp
  · simp

private noncomputable def blockEquiv (g : Grid) (hg : g.Legal) (Y : g.Y) :
    (Fin (g.width Y.1.val) × Fin (g.width Y.2.val)) ≃ {x : g.X // x ∈ g.block Y} :=
  Equiv.ofBijective (fun p => ⟨blockPoint g Y p, by
    simp only [Grid.block, Finset.mem_filter, Finset.mem_univ, true_and, blockPoint]
    exact fineOfBlock_index g hg _ _ (point_offsets g Y p)⟩) (by
    constructor
    · intro p q he
      have h := congrArg Subtype.val he
      have h₀ := congrArg (fun x : g.X => (axis x 0).val) h
      have h₁ := congrArg (fun x : g.X => (axis x 1).val) h
      simp only [blockPoint, fineOfBlock_val g hg _ _ (point_offsets g Y p),
        fineOfBlock_val g hg _ _ (point_offsets g Y q), Matrix.cons_val_zero,
        Matrix.cons_val_one] at h₀ h₁
      exact Prod.ext (Fin.ext (Nat.add_left_cancel h₀)) (Fin.ext (Nat.add_left_cancel h₁))
    · intro x
      have hidx : g.index x.val = Y := (Finset.mem_filter.mp x.property).2
      have h := axisFineOffset_lt g hg x.val
      rw [hidx] at h
      let p : Fin (g.width Y.1.val) × Fin (g.width Y.2.val) :=
        (⟨axisFineOffset g x.val 0, h 0⟩, ⟨axisFineOffset g x.val 1,h 1⟩)
      refine ⟨p, Subtype.ext ?_⟩
      change fineOfBlock g Y ![p.1.val,p.2.val] = x.val
      have he : (![p.1.val,p.2.val] : Fin 2 → ℕ) = axisFineOffset g x.val := by
        funext i
        fin_cases i <;> rfl
      rw [he]
      have hh := fineOfBlock_original g hg x.val
      rw [hidx] at hh
      exact hh)

private theorem sum_block_points (g : Grid) (hg : g.Legal) (Y : g.Y) (f : g.X → ℝ) :
    (∑ x ∈ g.block Y, f x) =
      ∑ p : Fin (g.width Y.1.val) × Fin (g.width Y.2.val), f (blockPoint g Y p) := by
  classical
  rw [← Finset.sum_attach, Finset.attach_eq_univ]
  exact Fintype.sum_equiv (blockEquiv g hg Y).symm _ _ (fun x => by
    have h := (blockEquiv g hg Y).apply_symm_apply x
    exact congrArg (fun z => f z.val) h.symm)

private theorem point_cut (g : Grid) (hg : g.Legal) (Y : g.Y)
    (p : Fin (g.width Y.1.val) × Fin (g.width Y.2.val)) :
    min (min p.1.val (p.1.rev.val)) (min p.2.val (p.2.rev.val)) ≤
      cutDistance (blockPoint g Y p) := by
  have h₀ := fineOfBlock_val g hg Y _ (point_offsets g Y p) 0
  have h₁ := fineOfBlock_val g hg Y _ (point_offsets g Y p) 1
  simp only [axis_zero, axis_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
  rw [cutDistance_val, blockPoint, h₀,h₁]
  simp only [Fin.val_rev]
  simpa only [Nat.sub_sub, add_comm 1] using min_le_min
    (offset_cut_lower g hg _ _ (ZMod.val_lt _) p.1.isLt)
    (offset_cut_lower g hg _ _ (ZMod.val_lt _) p.2.isLt)

private theorem profile_point {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hm : Antitone f)
    (g : Grid) (hg : g.Legal) (Y : g.Y)
    (p : Fin (g.width Y.1.val) × Fin (g.width Y.2.val)) :
    f (cutDistance (blockPoint g Y p)) ≤ f p.1.val + f p.1.rev.val +
      f p.2.val + f p.2.rev.val := by
  refine (hm (point_cut g hg Y p)).trans ?_
  simp only [min_def]
  split_ifs <;> linarith [hf p.1.val,hf p.1.rev.val,hf p.2.val,hf p.2.rev.val]

private theorem sum_fin_rev_profile (n : ℕ) (f : ℕ → ℝ) :
    (∑ k : Fin n, f k.rev.val) = ∑ k : Fin n, f k.val :=
  Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin n)) _ _ (fun _ => rfl)

theorem block_profile_mass (g : Grid) (hg : g.Legal) (Y : g.Y) (f : ℕ → ℝ)
    (hf : ∀ k, 0 ≤ f k) (hm : Antitone f) :
    (∑ x ∈ g.block Y, f (cutDistance x)) ≤
      4 * (g.L+1 : ℝ) * ∑ k ∈ Finset.range (g.L+1), f k := by
  rw [sum_block_points g hg Y]
  refine (Finset.sum_le_sum (fun p _ => profile_point hf hm g hg Y p)).trans ?_
  let w₀ := g.width Y.1.val
  let w₁ := g.width Y.2.val
  change (∑ p : Fin w₀ × Fin w₁, (f p.1.val + f (p.1.rev).val +
      f p.2.val + f (p.2.rev).val)) ≤ _
  simp only [Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    sum_fin_rev_profile]
  have h₀ : (∑ k : Fin w₀, f k.val) ≤ ∑ k ∈ Finset.range (g.L+1), f k := by
    rw [Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (width_le g _))
      (fun k _ _ => hf k)
  have h₁ : (∑ k : Fin w₁, f k.val) ≤ ∑ k ∈ Finset.range (g.L+1), f k := by
    rw [Fin.sum_univ_eq_sum_range]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (width_le g _))
      (fun k _ _ => hf k)
  have h₀' : (w₀ : ℝ) ≤ g.L+1 := by exact_mod_cast width_le g Y.1.val
  have h₁' : (w₁ : ℝ) ≤ g.L+1 := by exact_mod_cast width_le g Y.2.val
  have hsum : 0 ≤ ∑ k ∈ Finset.range (g.L+1), f k :=
    Finset.sum_nonneg fun k _ => hf k
  have h₀n : 0 ≤ ∑ k : Fin w₀, f k.val := Finset.sum_nonneg fun k _ => hf k
  have h₁n : 0 ≤ ∑ k : Fin w₁, f k.val := Finset.sum_nonneg fun k _ => hf k
  nlinarith [mul_le_mul h₀ h₁' (Nat.cast_nonneg w₁) hsum,
    mul_le_mul h₁ h₀' (Nat.cast_nonneg w₀) hsum]

end SigmaModel.Pred.Distance
