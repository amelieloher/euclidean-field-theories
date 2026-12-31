module

public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Absolute differences after grouping coefficient families (L7023–L7028). -/

public section

namespace SigmaModel

/-- Grouping two absolutely summable families by the same keys cannot enlarge
the sum of the pointwise norms of their differences. -/
theorem tsum_norm_fiber_sub_le {ι κ R : Type} [NormedAddCommGroup R] [CompleteSpace R]
    (key : ι → κ) (f g : ι → R)
    (hf : Summable fun i => ‖f i‖) (hg : Summable fun i => ‖g i‖) :
    let F := fun k => ∑' i : {i // key i = k}, f i
    let G := fun k => ∑' i : {i // key i = k}, g i
    (Summable fun k => ‖F k - G k‖) ∧
      (∑' k, ‖F k - G k‖) ≤ ∑' i, ‖f i - g i‖ := by
  intro F G
  have hd : Summable fun i => ‖f i - g i‖ :=
    (hf.add hg).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
  have h (k : κ) : ‖F k - G k‖ ≤ ∑' i : {i // key i = k}, ‖f i - g i‖ := by
    dsimp [F, G]
    rw [← (hf.subtype _).of_norm.tsum_sub (hg.subtype _).of_norm]
    exact norm_tsum_le_tsum_norm (hd.subtype _)
  have hs := hd.hasSum.tsum_fiberwise key
  have hsum := hs.summable.of_nonneg_of_le (fun _ => norm_nonneg _) h
  exact ⟨hsum, (hsum.tsum_le_tsum h hs.summable).trans_eq hs.tsum_eq⟩

/-- The same grouping inequality for sums written with a key test. -/
theorem tsum_norm_grouped_sub_le {ι κ R : Type} [NormedAddCommGroup R] [CompleteSpace R]
    [DecidableEq κ] (key : ι → κ) (f g : ι → R)
    (hf : Summable fun i => ‖f i‖) (hg : Summable fun i => ‖g i‖) :
    let F := fun k => ∑' i, if key i = k then f i else 0
    let G := fun k => ∑' i, if key i = k then g i else 0
    (Summable fun k => ‖F k - G k‖) ∧
      (∑' k, ‖F k - G k‖) ≤ ∑' i, ‖f i - g i‖ := by
  intro F G
  have h (k : κ) (a : ι → R) :
      (∑' i : {i // key i = k}, a i) = ∑' i, if key i = k then a i else 0 := by
    classical
    let E : {i // key i = k} ≃ ↥({i | key i = k} : Set _) :=
      Equiv.subtypeEquivRight (fun _ => by simp)
    calc
      _ = ∑' i : ↥({i | key i = k} : Set _), a i := E.tsum_eq _
      _ = ∑' i, Set.indicator {i | key i = k} a i := tsum_subtype _ _
      _ = _ := by
        apply tsum_congr
        intro i
        by_cases hi : key i = k <;> simp [Set.indicator, hi]
  simpa only [h] using tsum_norm_fiber_sub_le key f g hf hg

/-- The difference at a single grouped key is bounded by the absolute
difference of the terms assigned to that key. -/
theorem norm_grouped_sub_le {ι κ R : Type} [NormedAddCommGroup R] [CompleteSpace R]
    [DecidableEq κ] (key : ι → κ) (f g : ι → R)
    (hf : Summable fun i => ‖f i‖) (hg : Summable fun i => ‖g i‖) (k : κ) :
    ‖(∑' i, if key i = k then f i else 0) - (∑' i, if key i = k then g i else 0)‖ ≤
      ∑' i, if key i = k then ‖f i - g i‖ else 0 := by
  let F := fun i => if key i = k then f i else 0
  let G := fun i => if key i = k then g i else 0
  have hF : Summable fun i => ‖F i‖ :=
    hf.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => by unfold F; split_ifs <;> simp)
  have hG : Summable fun i => ‖G i‖ :=
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => by unfold G; split_ifs <;> simp)
  have hd : Summable fun i => ‖F i - G i‖ :=
    (hF.add hG).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
  change ‖(∑' i, F i) - (∑' i, G i)‖ ≤ _
  rw [← hF.of_norm.tsum_sub hG.of_norm]
  refine (norm_tsum_le_tsum_norm hd).trans_eq ?_
  apply tsum_congr
  intro i
  by_cases hi : key i = k <;> simp [F, G, hi]

end SigmaModel
