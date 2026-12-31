module

public import SigmaModel.Proofs.Tools.JetLe.Algebra
public import SigmaModel.Defs.Step.Restore

/-! Exposed graph grouping for the nominal family (L2086–L2092).
The grouping lemmas are adapted from SigmaModel/Proofs/Count/TransferSmooth/Grouping.lean
in this repository, exposing the definition for the literal restoration identity. -/

public section

namespace SigmaModel.Nominal

open Classical

variable {𝕜 G I : Type} [RCLike 𝕜] [AddCommGroup G] {n : ℕ}

/-- Group an absolutely bounded family by its support and graph. -/
@[expose] noncomputable def groupedTerms (key : G → I → (Finset G × Finset (EdgeOf G)))
    (f : G → I → Config G n → 𝕜) : TermFamily 𝕜 n G :=
  fun o P E q => ∑' i, if key o i = (P, E) then f o i q else 0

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

/-- Absolute weighted source budgets give the budget of the grouped smooth family. -/
theorem grouped_normLe {T : Periods G} {r M : ℕ} {u p B : ℝ}
    (hu : 0 < u) (hp : 0 ≤ p)
    (key : G → I → Finset G × Finset (EdgeOf G))
    (f : G → I → Config G n → 𝕜) (N : G → I → ℝ)
    (hN : ∀ o i, 0 ≤ N o i)
    (hB : ∀ o (S : Finset I), ∑ i ∈ S, Real.exp (p * T.load M (key o i).1) * N o i ≤ B)
    (hl : ∀ o i, DependsOn (f o i) (T.sites (key o i).2 : Set G))
    (hs : ∀ o i q, (∀ e ∈ (key o i).2, ‖T.diff q e‖ < 4 * u) →
      ∀ m (A : Fin m → G → Skew n), ContDiffAt ℝ r (fun z => f o i (rotateSpins A z q)) 0)
    (hj : ∀ o i, T.JetLe r u o (key o i).2 (f o i) (N o i)) :
    (groupedTerms key f).NormLe T r M u p B := by
  have hsum := grouped_budget hp key N hN hB
  refine ⟨fun o P E => ∑' i, if key o i = (P, E) then N o i else 0, ?_, fun o => (hsum o).2⟩
  intro o P E
  let a (i : I) := if key o i = (P, E) then N o i else 0
  let g (i : I) (q : Config G n) := if key o i = (P, E) then f o i q else 0
  have ha : Summable a := (hsum o).1.of_nonneg_of_le (fun i => by
      unfold a; split_ifs; exacts [hN o i, le_rfl])
    (fun i => by unfold a; split_ifs; exacts [le_rfl, hN o i])
  change T.JetLe r u o E (fun q => ∑' i, g i q) (∑' i, a i)
  apply Tools.jetLe_tsum hu ha
  · intro i
    by_cases hi : key o i = (P, E)
    · simpa [g, hi] using (show DependsOn (f o i) (T.sites (key o i).2 : Set G) from hl o i)
    · simp only [g, ite_eq_right hi]
      intro q q' _
      rfl
  · intro i q hq m A
    by_cases hi : key o i = (P, E)
    · simpa [g, hi] using hs o i q (by simpa [hi] using hq) m A
    · simpa [g, hi] using (contDiffAt_const (c := (0 : 𝕜)) :
        ContDiffAt ℝ r (fun _ : Fin m → ℝ => (0 : 𝕜)) 0)
  · intro i
    by_cases hi : key o i = (P, E)
    · simpa [g, a, hi] using hj o i
    · simpa [g, a, hi] using (Tools.jetLe_zero (T := T) (r := r) (u := u) (o := o) (E := E)
        (𝕜 := 𝕜) (n := n))

end SigmaModel.Nominal
