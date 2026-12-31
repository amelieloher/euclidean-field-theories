module

public import SigmaModel.Proofs.Bg.Polymer.Tree.Replicas
public import Mathlib.Analysis.SpecialFunctions.Choose

/-!
The constant-one Kotecký–Preiss bound `TreeJoining` (L1703–1710, L1721–1738,
L1743–1748, L2919–2930, L7064). The finite-set estimate uses the exponential
bound for collections of branches. The tuple estimate follows by finite colouring
and the limit of the proportion of injective colourings.
-/

public section

noncomputable section

open scoped Classical Topology

namespace SigmaModel.Bg

open Polymer Polymer.Joining Finset Filter Asymptotics SimpleGraph

private theorem colour_ratio_tendsto (k : ℕ) :
    Tendsto (fun N : ℕ => (N.descFactorial k : ℝ) / (N : ℝ) ^ k) atTop (𝓝 1) := by
  have hz : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ k ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact pow_ne_zero _ (ne_of_gt (Nat.cast_pos.mpr hN))
  exact (isEquivalent_iff_tendsto_one hz).mp (isEquivalent_descFactorial k)

theorem TreeJoining.proof : TreeJoining.Stmt := by
  intro P compatible κ a hsym hKP focus input adj tuples sets hs
  let G := fromRel adj
  have hκ := hKP.nonneg
  have hi (S : Finset P) : ∑ p ∈ S, input p ≤ ∑' p, input p :=
    hs.sum_le_tsum S (fun p _ => by
      unfold input
      split
      · exact mul_nonneg (hκ p) (Real.exp_pos _).le
      · rfl)
  have hf (p : P) (S : Finset P) (hS : ∀ q ∈ S, ¬ compatible p q) :
      ∑ q ∈ S, κ q * Real.exp (a q) ≤ a p := by
    calc
      _ = ∑ q ∈ S, if compatible p q then 0 else κ q * Real.exp (a q) :=
        sum_congr rfl (fun q hq => (ite_eq_right (hS q hq)).symm)
      _ ≤ ∑' q, if compatible p q then 0 else κ q * Real.exp (a q) :=
        (hKP.summable p).sum_le_tsum _ (fun q _ => by
          split
          · rfl
          · exact mul_nonneg (hκ q) (Real.exp_pos _).le)
      _ ≤ _ := hKP.bound p
  have hfG : FiniteTest G κ a := by
    intro p S hS
    refine hf p S (fun q hq => ?_)
    rcases (fromRel_adj adj p q).mp (hS q hq) |>.2 with hp | hq'
    · exact hp
    · exact mt (hsym p q).mp hq'
  have hsets (S : Finset (Finset P)) :
      ∑ D ∈ S, setWeight G κ focus D ≤ ∑' p, input p :=
    set_sum_bound hκ hfG focus _ hi S
  have htuples (S : Finset (Tuple P)) :
      ∑ c ∈ S, tupleWeight compatible κ focus c ≤ ∑' p, input p := by
    have hlim := tendsto_finsetSum S (fun c _ =>
      (tendsto_const_nhds (x := tupleWeight compatible κ focus c)).mul
        (colour_ratio_tendsto (c.1 + 1)))
    have hle := le_of_tendsto hlim (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      exact colour_sum_bound hN hsym hκ hf focus hi S)
    simpa only [mul_one] using hle
  have hts := summable_of_sum_le (tupleWeight_nonneg compatible hκ focus) htuples
  have hss := summable_of_sum_le (setWeight_nonneg G hκ focus) hsets
  exact ⟨⟨hts, hts.tsum_le_of_sum_le htuples⟩, ⟨hss, hss.tsum_le_of_sum_le hsets⟩⟩

end SigmaModel.Bg
