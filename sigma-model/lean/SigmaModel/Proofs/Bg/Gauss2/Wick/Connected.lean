module

public import SigmaModel.Proofs.Bg.Gauss2.Wick.Moments
import SigmaModel.Proofs.Bg.Gauss2.Wick.Groups
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Nat.Choose.Sum

/-!
# WickConnected

Centring cancels every pairing with an isolated group at L2050, L3489 and L3693.
For two or three groups this is exactly the condition of being connected.
-/

public section

open Classical Finset MeasureTheory MvPolynomial

namespace SigmaModel.Bg

open WickPairings

noncomputable section

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α] [Fintype α]

private def isolated {s : Finset ι} (g : ι → α) (P : Finpartition s) : Finset α :=
  univ.filter (fun j => ∀ b ∈ P.parts, ClosedGroups g {j} b)

omit [DecidableEq α] in
private theorem closed_iff_subset_isolated {s : Finset ι}
    (g : ι → α) (P : Finpartition s) (J : Finset α) :
    (∀ b ∈ P.parts, ClosedGroups g J b) ↔ J ⊆ isolated g P := by
  constructor
  · intro h j hj
    apply mem_filter.mpr
    refine ⟨mem_univ _, fun b hb k hk => ?_⟩
    rw [mem_singleton.mp hk]
    exact h b hb j hj
  · intro h b hb j hj
    exact (mem_filter.mp (h hj)).2 b hb j (mem_singleton_self _)

private theorem connects_iff {s : Finset ι} {k : ℕ} (hk : k = 2 ∨ k = 3)
    (g : ι → Fin k) (P : Finpartition s) : ConnectsGroups g P ↔ isolated g P = ∅ := by
  constructor
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hc := (closed_iff_subset_isolated g P {j}).mpr (singleton_subset_iff.mpr hj)
    have hs : ∀ b ∈ P.parts, (∀ i ∈ b, g i ∈ ({j} : Finset (Fin k))) ∨
        (∀ i ∈ b, g i ∉ ({j} : Finset (Fin k))) := by
      simpa [ClosedGroups] using hc
    have he := h {j} hs
    have hn : ({j} : Finset (Fin k)) ≠ univ := by
      intro heq
      have hm := congrArg card heq
      simp at hm
      omega
    exact he.elim (by simp) hn
  · intro h J hJ
    by_contra hc
    push Not at hc
    have hpos := card_pos.mpr hc.1
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, hc.2⟩)
    have hd : (univ \ J).card = k - J.card := by simp [card_sdiff_of_subset (subset_univ J)]
    have hone : J.card = 1 ∨ (univ \ J).card = 1 := by
      simp only [card_univ, Fintype.card_fin] at hlt
      omega
    obtain ⟨j, hj⟩ : ∃ j, ∀ b ∈ P.parts, ClosedGroups g {j} b := by
      rcases hone with h₁ | h₂
      · obtain ⟨j, rfl⟩ := card_eq_one.mp h₁
        exact ⟨j, by simpa [ClosedGroups] using hJ⟩
      · obtain ⟨j, he⟩ := card_eq_one.mp h₂
        have hmem (i : Fin k) : i ∉ J ↔ i = j := by
          simpa using iff_of_eq (congrArg (fun t : Finset (Fin k) => i ∈ t) he)
        refine ⟨j, fun b hb => ?_⟩
        rcases hJ b hb with hin | hout
        · exact fun l hl => Or.inr fun i hi hil =>
            ((hmem _).mpr (hil.trans (mem_singleton.mp hl))) (hin i hi)
        · exact fun l hl => Or.inl fun i hi => ((hmem _).mp (hout i hi)).trans
            (mem_singleton.mp hl).symm
    have : j ∈ isolated g P := mem_filter.mpr ⟨mem_univ _, hj⟩
    simp [h] at this

omit [Fintype α] in
private theorem alternating (T : Finset α) :
    (∑ J ∈ T.powerset, (-1 : ℝ) ^ J.card) = if T = ∅ then 1 else 0 := by
  have h := Finset.sum_powerset_neg_one_pow_card (x := T)
  exact_mod_cast h

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem partitionSum_closed_pairs {ι : Type*} [DecidableEq ι]
    (w : Finset ι → ℝ) (g : ι → α) (J : Finset α) (s : Finset ι) :
    (∏ j ∈ J, sumWeights w (s.filter (fun i => g i = j))) *
        sumWeights w (s.filter (fun i => g i ∉ J)) =
      ∑ P ∈ (univ : Finset (Finpartition s)).filter (fun P => IsPairing P ∧ J ⊆ isolated g P),
        ∏ b ∈ P.parts, w b := by
  simp_rw [← partitionSum_pairs]
  rw [← factor_closed g (fun b => if b.card = 2 then w b else 0)]
  have he (b : Finset ι) : (if ClosedGroups g J b then (if b.card = 2 then w b else 0) else 0) =
      if b.card = 2 ∧ ClosedGroups g J b then w b else 0 := by
    by_cases h₁ : b.card = 2 <;> by_cases h₂ : ClosedGroups g J b <;> simp [h₁, h₂]
  simp_rw [he, partitionSum_filter]
  congr 1
  ext P
  simp only [mem_filter, mem_univ, true_and, ← closed_iff_subset_isolated, IsPairing]
  exact ⟨fun h => ⟨fun b hb => (h b hb).1, fun b hb => (h b hb).2⟩,
    fun h b hb => ⟨h.1 b hb, h.2 b hb⟩⟩

omit [DecidableEq ι] in
private theorem centered_eq {ι : Type*} [LinearOrder ι]
    (S : Matrix κ κ ℝ) (hS : S.PosSemidef) (a : ι → κ) (s : Finset ι) (g : ι → α) :
    let μ := gaussianCoords 0 S
    let F := fun j (x : κ → ℝ) => ∏ i ∈ s.filter (fun i => g i = j), x (a i)
    (∫ x, ∏ j, (F j x - ∫ y, F j y ∂μ) ∂μ) =
      ∑ P ∈ (univ : Finset (Finpartition s)).filter
        (fun P => IsPairing P ∧ isolated g P = ∅), pairingWeight S a P := by
  intro μ F
  let M j := ∫ y, F j y ∂μ
  let w := blockWeight S a
  have he (x : κ → ℝ) :
      (∏ j, (F j x - M j)) = ∑ J ∈ (univ : Finset α).powerset,
        ((-1 : ℝ) ^ J.card * ∏ j ∈ J, M j) * ∏ i ∈ s.filter (fun i => g i ∉ J), x (a i) := by
    rw [prod_sub]
    refine sum_congr rfl fun J _ => ?_
    rw [show (∏ j ∈ univ \ J, F j x) = _ from prod_fibers g (fun i => x (a i)) s (univ \ J)]
    simp only [mem_sdiff, mem_univ, true_and]
    ring
  change (∫ x, ∏ j, (F j x - M j) ∂μ) = _
  simp_rw [he]
  rw [integral_finsetSum _ (fun J _ => (integrable_coordProduct S a _).const_mul _)]
  have hJ (J : Finset α) :
      (∫ x, ((-1 : ℝ) ^ J.card * ∏ j ∈ J, M j) *
        ∏ i ∈ s.filter (fun i => g i ∉ J), x (a i) ∂μ) =
        (-1 : ℝ) ^ J.card * (∑ P ∈ (univ : Finset (Finpartition s)).filter
          (fun P => IsPairing P ∧ J ⊆ isolated g P), ∏ b ∈ P.parts, w b) := by
    rw [integral_const_mul, moment S hS a, mul_assoc]
    simp_rw [show ∀ j, M j = sumWeights w (s.filter (fun i => g i = j)) from
      fun j => moment S hS a _]
    exact congrArg (fun y => (-1 : ℝ) ^ J.card * y) (partitionSum_closed_pairs w g J s)
  have hsum :
      (∑ J ∈ (univ : Finset α).powerset,
        ∫ x, ((-1 : ℝ) ^ J.card * ∏ j ∈ J, M j) *
          ∏ i ∈ s.filter (fun i => g i ∉ J), x (a i) ∂μ) =
        ∑ J ∈ (univ : Finset α).powerset, (-1 : ℝ) ^ J.card *
          ∑ P ∈ (univ : Finset (Finpartition s)).filter
            (fun P => IsPairing P ∧ J ⊆ isolated g P), ∏ b ∈ P.parts, w b :=
    sum_congr rfl fun J _ => hJ J
  rw [hsum]
  simp_rw [sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun P _ => ?_
  by_cases hp : IsPairing P
  · simp only [hp, true_and]
    have h (J : Finset α) :
        (-1 : ℝ) ^ J.card * (if J ⊆ isolated g P then ∏ b ∈ P.parts, w b else 0) =
          (if J ⊆ isolated g P then (-1 : ℝ) ^ J.card else 0) * ∏ b ∈ P.parts, w b := by
      split <;> simp_all
    simp_rw [h, ← sum_mul, ← sum_filter]
    have hT : ((univ : Finset α).powerset.filter (fun J => J ⊆ isolated g P)) =
        (isolated g P).powerset := by
      ext J
      simp [mem_powerset]
    rw [hT, alternating]
    split <;> simp_all [pairingWeight, w, blockWeight]
  · simp [hp]

theorem WickConnected.proof : WickConnected.Stmt := by
  intro κ _ _ S hS m k a g hk μ F H
  let q (j : Fin k) :=
    coordProduct a (univ.filter (fun i => g i = j)) - C (∫ y, F j y ∂μ)
  refine ⟨fun j => integrable_coordProduct S a _, ?_, ?_⟩
  · simpa only [eval_prod, q, eval_sub, eval_C, eval_coordProduct] using
      WickStep.integrableEval S (∏ j, q j)
  · have he := centered_eq S hS a univ g
    simp only [← connects_iff hk] at he
    exact he

end

end SigmaModel.Bg
