module

public import SigmaModel.Proofs.Bg.Gauss2.Wick.Moments
import SigmaModel.Proofs.Bg.Gauss2.Wick.Groups

/-!
# WickOrdered

The cross-only contraction rule and the orthogonality of different Wick degrees
at L2537–L2548.
-/

public section

open Classical Finset MeasureTheory MvPolynomial

namespace SigmaModel.Bg

open WickPairings

noncomputable section

variable {ι κ α : Type*} [LinearOrder ι] [Fintype κ] [DecidableEq κ]
variable [Fintype α] [DecidableEq α]

private def internal (g : ι → α) (w : Finset ι → ℝ) (b : Finset ι) : ℝ :=
  if b.card = 2 ∧ ClosedGroups g univ b then -w b else 0

private def singles (f : ι → ℝ) (b : Finset ι) : ℝ :=
  if b.card = 1 then ∏ i ∈ b, f i else 0

omit [LinearOrder ι] in
private theorem fiber_closed (g : ι → α) {s b : Finset ι} {j : α}
    (hb : b ⊆ s.filter (fun i => g i = j)) : ClosedGroups g univ b := by
  intro k _
  have he (i : ι) (hi : i ∈ b) := (mem_filter.mp (hb hi)).2
  by_cases h : j = k
  · exact Or.inl fun i hi => (he i hi).trans h
  · exact Or.inr fun i hi hik => h ((he i hi).symm.trans hik)

private theorem partitionSum_singles (f : ι → ℝ) (s : Finset ι) :
    partitionSum (singles f) s = ∏ i ∈ s, f i :=
  partitionSum_singletons f s

private theorem signed_pair_sum (w : Finset ι → ℝ) (s : Finset ι) :
    sumWeights (fun b => -w b) s = (-1 : ℝ) ^ (s.card / 2) * sumWeights w s := by
  simp only [sumWeights, mul_sum]
  refine sum_congr rfl fun P hP => ?_
  have hc := even_card (mem_filter.mp hP).2
  have hp : s.card / 2 = P.parts.card := by omega
  rw [prod_neg, hp]

omit [Fintype κ] [DecidableEq κ] in
private theorem wick_fiber (S : Matrix κ κ ℝ) (a : ι → κ) (g : ι → α)
    (s : Finset ι) (j : α) (x : κ → ℝ) :
    wickMonomial S a (s.filter (fun i => g i = j)) x =
      partitionSum (fun b => internal g (blockWeight S a) b + singles (x ∘ a) b)
        (s.filter (fun i => g i = j)) := by
  rw [partitionSum_add]
  unfold wickMonomial
  refine sum_congr rfl fun t ht => ?_
  have h₁ : partitionSum (internal g (blockWeight S a)) t =
      sumWeights (fun b => -blockWeight S a b) t := by
    rw [← partitionSum_pairs]
    apply partitionSum_congr
    intro b hb _
    simp [internal, fiber_closed g (hb.trans (mem_powerset.mp ht))]
  rw [h₁, signed_pair_sum]
  rw [partitionSum_singles]
  rfl

private theorem partitionSum_wick_fibers (w : Finset ι → ℝ) (g : ι → α) (f : ι → ℝ)
    (s : Finset ι) :
    (∏ j : α, partitionSum (fun b => internal g w b + singles f b)
        (s.filter (fun i => g i = j))) =
      partitionSum (fun b => internal g w b + singles f b) s := by
  have hf := factor_closed g (fun b => internal g w b + singles f b) s univ
  simp only [mem_univ, not_true_eq_false, filter_false, partitionSum_empty, mul_one] at hf
  rw [← hf]
  apply partitionSum_congr
  intro b _ _
  by_cases hc : ClosedGroups g univ b
  · exact ite_eq_left hc
  · have hn : b.card ≠ 1 := by
      intro he
      obtain ⟨i, rfl⟩ := card_eq_one.mp he
      apply hc
      intro j _
      by_cases hij : g i = j <;> simp_all
    simp [hc, hn, internal, singles]

private def wickPoly (S : Matrix κ κ ℝ) (a : ι → κ) (s : Finset ι) : MvPolynomial κ ℝ :=
  ∑ t ∈ s.powerset,
    C ((-1 : ℝ) ^ (t.card / 2) * sumWeights (blockWeight S a) t) * coordProduct a (s \ t)

omit [Fintype κ] [DecidableEq κ] in
private theorem eval_wickPoly (S : Matrix κ κ ℝ) (a : ι → κ) (s : Finset ι) (x : κ → ℝ) :
    (wickPoly S a s).eval x = wickMonomial S a s x := by
  simp only [wickPoly, map_sum, eval_mul, eval_C, eval_coordProduct]
  rfl

private theorem cross_iff (g : ι → α) {b : Finset ι} (hb : b.card = 2) :
    ¬ ClosedGroups g univ b ↔
      ∀ i ∈ b, ∀ j ∈ b, i ≠ j → g i ≠ g j := by
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp hb
  have hc : ClosedGroups g univ ({i, j} : Finset ι) ↔ g i = g j := by
    constructor
    · intro h
      rcases h (g i) (mem_univ _) with he | hn
      · exact (he j (by simp)).symm
      · exact (hn i (by simp) rfl).elim
    · intro h k _
      by_cases hk : g i = k
      · exact Or.inl (by simp [← h, hk])
      · exact Or.inr (by simp [← h, hk])
  rw [hc]
  constructor
  · intro h l hl r hr hlr
    simp only [mem_insert, mem_singleton] at hl hr
    rcases hl with rfl | rfl <;> rcases hr with rfl | rfl
    · exact (hlr rfl).elim
    · exact h
    · exact fun he => h he.symm
    · exact (hlr rfl).elim
  · exact fun h => h i (by simp) j (by simp) hij

private theorem ordered_eq (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (a : ι → κ) (s : Finset ι) (g : ι → α) :
    (∫ x, ∏ j : α, wickMonomial S a (s.filter (fun i => g i = j)) x ∂gaussianCoords 0 S) =
      ∑ P ∈ (univ : Finset (Finpartition s)).filter
        (fun P => IsPairing P ∧ ∀ b ∈ P.parts, ∀ i ∈ b, ∀ j ∈ b, i ≠ j → g i ≠ g j),
        pairingWeight S a P := by
  let w := blockWeight S a
  let d := internal g w
  have he (x : κ → ℝ) : (∏ j : α, wickMonomial S a (s.filter (fun i => g i = j)) x) =
      ∑ t ∈ s.powerset, partitionSum d t * ∏ i ∈ s \ t, x (a i) := by
    simp_rw [wick_fiber S a g s, partitionSum_wick_fibers, partitionSum_add]
    simp only [partitionSum_singles, Function.comp_apply, d, w]
  simp_rw [he]
  rw [integral_finsetSum _ (fun t _ => (integrable_coordProduct S a (s \ t)).const_mul _)]
  simp_rw [integral_const_mul, moment S hS a, ← partitionSum_pairs]
  change (∑ t ∈ s.powerset, partitionSum d t *
      partitionSum (fun b => if b.card = 2 then w b else 0) (s \ t)) = _
  rw [← partitionSum_add]
  calc
    _ = partitionSum (fun b => if b.card = 2 ∧
        (∀ i ∈ b, ∀ j ∈ b, i ≠ j → g i ≠ g j) then w b else 0) s := by
      apply partitionSum_congr
      intro b _ _
      by_cases hn : b.card = 2
      · by_cases hc : ClosedGroups g univ b
        · have hbad : ¬ (∀ i ∈ b, ∀ j ∈ b, i ≠ j → g i ≠ g j) :=
            fun hcross => (cross_iff g hn).mpr hcross hc
          simp [hn, hc, hbad, d, internal]
        · have hgood := (cross_iff g hn).mp hc
          rw [ite_eq_left (And.intro hn hgood)]
          simp [hn, hc, d, internal]
      · simp [hn, d, internal]
    _ = _ := by
      rw [partitionSum_filter]
      refine sum_congr (Finset.ext fun P => ?_) (fun _ _ => rfl)
      rw [mem_filter, mem_filter]
      simp only [mem_univ, true_and, IsPairing]
      exact ⟨fun h => ⟨fun b hb => (h b hb).1, fun b hb => (h b hb).2⟩,
        fun h b hb => ⟨h.1 b hb, h.2 b hb⟩⟩

theorem WickOrdered.proof : WickOrdered.Stmt := by
  intro κ _ _ S hS m k a g μ F H
  let q (j : Fin k) := wickPoly S a (univ.filter (fun i => g i = j))
  refine ⟨fun j => ?_, ?_, ?_⟩
  · simpa only [q, eval_wickPoly] using WickStep.integrableEval S (q j)
  · simpa only [eval_prod, q, eval_wickPoly] using WickStep.integrableEval S (∏ j, q j)
  · refine (ordered_eq S hS a univ g).trans ?_
    refine sum_congr ?_ (fun _ _ => rfl)
    apply Finset.ext
    intro P
    simp only [mem_filter]

end

end SigmaModel.Bg
