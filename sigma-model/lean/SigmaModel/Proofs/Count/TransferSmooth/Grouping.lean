module

public import SigmaModel.Proofs.Tools.JetLe.Algebra
public import SigmaModel.Defs.Step.Restore

/-! # Grouping bounded linear families by geometric keys (L7005–L7021, L7071). -/

public section

namespace SigmaModel.CountTransfer

open Classical

variable {𝕜 G I : Type} [RCLike 𝕜] [AddCommGroup G] {n : ℕ}

/-- Summing source budgets after grouping preserves their weighted bound. -/
theorem grouped_budget {T : Periods G} {M : ℕ} {p B : ℝ} (hp : 0 ≤ p)
    (key : G → I → (Finset G × Finset (EdgeOf G))) (N : G → I → ℝ)
    (hN : ∀ o i, 0 ≤ N o i)
    (hB : ∀ o (S : Finset I), ∑ i ∈ S, Real.exp (p * T.load M (key o i).1) * N o i ≤ B) :
    ∀ o, Summable (N o) ∧ ∀ S : Finset ((Finset G × Finset (EdgeOf G))),
      ∑ k ∈ S, Real.exp (p * T.load M k.1) *
        (∑' i, if key o i = k then N o i else 0) ≤ B := by
  intro o
  let w (k : (Finset G × Finset (EdgeOf G))) := Real.exp (p * T.load M k.1)
  have hw (i : I) : 1 ≤ w (key o i) := Real.one_le_exp (by positivity)
  have hs : Summable (fun i => w (key o i) * N o i) :=
    summable_of_sum_le (fun i => mul_nonneg (Real.exp_nonneg _) (hN o i)) (hB o)
  have hsum : Summable (N o) := hs.of_nonneg_of_le (hN o)
    (fun i => le_mul_of_one_le_left (hN o i) (hw i))
  refine ⟨hsum, fun S => ?_⟩
  let b (k : Finset G × Finset (EdgeOf G)) :=
    ∑' i : {i // key o i = k}, w (key o i.val) * N o i.val
  have hb : HasSum b (∑' i, w (key o i) * N o i) := hs.hasSum.tsum_fiberwise (key o)
  have he (k : Finset G × Finset (EdgeOf G)) :
      w k * (∑' i, if key o i = k then N o i else 0) = b k := by
    have hi : ({i | key o i = k} : Set I).indicator (N o) =
        fun i => if key o i = k then N o i else 0 := by
      funext i
      simp [Set.indicator]
    rw [← hi, ← tsum_subtype (s := {i | key o i = k})]
    unfold b
    rw [← tsum_mul_left]
    exact tsum_congr fun i => by rw [i.property]
  change (∑ k ∈ S, w k * (∑' i, if key o i = k then N o i else 0)) ≤ B
  simp_rw [he]
  have hnon (i : I) : 0 ≤ w (key o i) * N o i :=
    mul_nonneg (Real.exp_nonneg _) (hN o i)
  have hle := hb.summable.sum_le_tsum S (fun k _ => tsum_nonneg fun i => hnon i.val)
  rw [hb.tsum_eq] at hle
  exact hle.trans (Real.tsum_le_of_sum_le hnon (hB o))

end SigmaModel.CountTransfer
