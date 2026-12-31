module

public import Phi44Eps.Statements.S6.SignStatements
import Phi44Eps.Proofs.S6.Folding.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Folding (paper, Lemma 6.7, line 1461)

The random set is `freeSet P τ ω`, where the set `ω` of edges has the probability `mass ω 1 / Z`. The first clause is `sum_mass_eq`, summed over the values of the random set.
For the second one, `subset_freeSet_of_exit` gives an edge at which `Y` is connected to a tie, and `Bounds.lean` bounds the mass of the sets that contain this edge.
-/

public section

open Finset

namespace Phi44Eps.Proofs

namespace Fold

open Signs

variable {V : Type*} [Fintype V] [DecidableEq V] {J : Matrix V V ℝ} {τ : V → V} {P : Finset V}

private theorem mass_one_nonneg (hJ : IsFerromagnetic J) (h : IsFolding J τ P) (ω : Finset (V × V)) : 0 ≤ mass J τ P ω 1 :=
  mass_nonneg hJ h ω (one_mem _)

private theorem sum_mass_one (hJ : IsFerromagnetic J) (h : IsFolding J τ P) : ∑ ω, mass J τ P ω 1 = partition J := by
  rw [sum_mass hJ.1 h, partition]
  simp only [Pi.one_apply, mul_one]

private theorem sum_fibers (f : Finset (V × V) → ℝ) : ∑ U ∈ P.powerset, ∑ ω with freeSet P τ ω = U, f ω = ∑ ω, f ω :=
  sum_fiberwise_of_maps_to (fun _ _ => mem_powerset.2 freeSet_subset) f

/-- The law of the random set `𝒢`. -/
private noncomputable def foldLaw (hJ : IsFerromagnetic J) (h : IsFolding J τ P) : RandomSubset P where
  law U := (partition J)⁻¹ * ∑ ω with freeSet P τ ω = U, mass J τ P ω 1
  nonneg _ := mul_nonneg (inv_nonneg.2 partition_pos.le) (sum_nonneg fun ω _ => mass_one_nonneg hJ h ω)
  sum_eq_one := by rw [← mul_sum, sum_fibers, sum_mass_one hJ h, inv_mul_cancel₀ partition_pos.ne']

private theorem expect_foldLaw (hJ : IsFerromagnetic J) (h : IsFolding J τ P) (F : Finset V → ℝ) :
    (foldLaw hJ h).expect F = (partition J)⁻¹ * ∑ ω, F (freeSet P τ ω) * mass J τ P ω 1 := by
  rw [RandomSubset.expect, ← sum_fibers (P := P) (τ := τ), mul_sum]
  refine sum_congr rfl fun U _ => ?_
  rw [foldLaw, mul_assoc, sum_mul]
  congr 1
  refine sum_congr rfl fun ω hω => ?_
  rw [(mem_filter.1 hω).2, mul_comm]

private theorem expect_twoPoint (hJ : IsFerromagnetic J) (h : IsFolding J τ P) {u v : V} (hu : u ∈ P) (hv : v ∈ P) :
    (foldLaw hJ h).expect (fun U => ferroTwoPointOn ⊤ 1 (foldedMatrix J τ) U u v) = signTwoPoint J u v - signTwoPoint J u (τ v) := by
  have hsum : ∑ ω, ferroTwoPointOn ⊤ 1 (foldedMatrix J τ) (freeSet P τ ω) u v * mass J τ P ω 1 =
      ∑ ω, (mass J τ P ω (fun s => sg u s * sg v s) - mass J τ P ω (fun s => sg u s * sg (τ v) s)) := by
    rw [← sum_fibers (P := P) (τ := τ), ← sum_fibers (P := P) (τ := τ)]
    refine sum_congr rfl fun U hU => ?_
    rw [sum_mass_eq h (mem_powerset.1 hU) hu hv, mul_sum]
    exact sum_congr rfl fun ω hω => by rw [(mem_filter.1 hω).2]
  rw [expect_foldLaw, hsum, sum_sub_distrib, sum_mass_two hJ.1 h, sum_mass_two hJ.1 h, ← mul_sub, inv_mul_cancel_left₀ partition_pos.ne']

omit [Fintype V] [DecidableEq V] in
private theorem le_double_sum {A B : Finset V} {f : V → V → ℝ} (hf : ∀ a b, 0 ≤ f a b) {a b : V} (ha : a ∈ A) (hb : b ∈ B) :
    f a b ≤ ∑ a ∈ A, ∑ b ∈ B, f a b :=
  (single_le_sum (f := f a) (fun b _ => hf a b) hb).trans
    (single_le_sum (f := fun a => ∑ b ∈ B, f a b) (fun a _ => sum_nonneg fun b _ => hf a b) ha)

/-- If `Y ⊄ 𝒢`, then `ω` contains a tie at `Y`, or a bond from `Y` to a site outside `Y` that is connected to a tie without this bond. -/
private theorem indicator_le (hJ : IsFerromagnetic J) (h : IsFolding J τ P) {Y : Finset V} (hY : Y ⊆ P) (ω : Finset (V × V)) :
    (if ¬ Y ⊆ freeSet P τ ω then mass J τ P ω 1 else 0) ≤
      ∑ u ∈ Y, ∑ v ∈ Pᶜ, ((if (u, v) ∈ ω ∧ True then mass J τ P ω 1 else 0) + if (τ v, τ u) ∈ ω ∧ True then mass J τ P ω 1 else 0) +
        ∑ u ∈ Y, ∑ v ∈ P \ Y, ((if (u, v) ∈ ω ∧ v ∉ freeSet P τ (ω.erase (u, v)) then mass J τ P ω 1 else 0) +
          if (v, u) ∈ ω ∧ v ∉ freeSet P τ (ω.erase (v, u)) then mass J τ P ω 1 else 0) := by
  have hm := mass_one_nonneg hJ h ω
  have hi (p : Prop) [Decidable p] : 0 ≤ if p then mass J τ P ω 1 else 0 := by split_ifs <;> [exact hm; exact le_rfl]
  have h₁ (u v : V) := add_nonneg (hi ((u, v) ∈ ω ∧ True)) (hi ((τ v, τ u) ∈ ω ∧ True))
  have h₂ (u v : V) := add_nonneg (hi ((u, v) ∈ ω ∧ v ∉ freeSet P τ (ω.erase (u, v)))) (hi ((v, u) ∈ ω ∧ v ∉ freeSet P τ (ω.erase (v, u))))
  have hs₁ := sum_nonneg fun u (_ : u ∈ Y) => sum_nonneg fun v (_ : v ∈ Pᶜ) => h₁ u v
  have hs₂ := sum_nonneg fun u (_ : u ∈ Y) => sum_nonneg fun v (_ : v ∈ P \ Y) => h₂ u v
  split_ifs with hω
  · exact add_nonneg hs₁ hs₂
  have hex := mt (fun H : _ ∧ _ ∧ _ => subset_freeSet_of_exit (ω := ω) hY H.1 H.2.1 H.2.2) hω
  by_cases ha : ∀ p ∈ ω, ¬(p.1 ∈ P ∧ p.2 ∈ P) → p.1 ∉ Y ∧ τ p.2 ∉ Y
  · refine le_add_of_nonneg_of_le hs₁ ?_
    by_cases hb : ∀ p ∈ ω, p.1 ∈ Y → p.2 ∈ P \ Y → p.2 ∈ freeSet P τ (ω.erase p)
    · obtain ⟨⟨v, u⟩, hp, hu, hv, hf⟩ : ∃ p ∈ ω, p.2 ∈ Y ∧ p.1 ∈ P \ Y ∧ p.1 ∉ freeSet P τ (ω.erase p) := by
        by_contra hc
        refine hex ⟨ha, hb, fun p hp h₃ h₄ => by_contra fun h₅ => hc ⟨p, hp, h₃, h₄, h₅⟩⟩
      refine le_trans ?_ (le_double_sum h₂ hu hv)
      exact le_add_of_nonneg_of_le (hi _) (by rw [ite_eq_left ⟨hp, hf⟩])
    · push Not at hb
      obtain ⟨⟨u, v⟩, hp, hu, hv, hf⟩ := hb
      refine le_trans ?_ (le_double_sum h₂ hu hv)
      exact le_add_of_le_of_nonneg (by rw [ite_eq_left ⟨hp, hf⟩]) (hi _)
  · refine le_add_of_le_of_nonneg ?_ hs₂
    push Not at ha
    obtain ⟨⟨a, b⟩, hp, hb, hab⟩ := ha
    by_cases haP : a ∈ P
    · have hbP : b ∉ P := hb haP
      by_cases haY : a ∈ Y
      · refine le_trans ?_ (le_double_sum h₁ haY (mem_compl.2 hbP))
        exact le_add_of_le_of_nonneg (by rw [ite_eq_left ⟨hp, trivial⟩]) (hi _)
      · refine le_trans ?_ (le_double_sum h₁ (hab haY) (mem_compl.2 (h.not_mem_of_mem a haP)))
        exact le_add_of_nonneg_of_le (hi _) (by rw [h.involutive, h.involutive, ite_eq_left ⟨hp, trivial⟩])
    · refine le_trans (le_of_eq ?_) hs₁
      refine sum_eq_zero fun s _ => ?_
      rw [edgeWeight, prod_eq_zero hp (by simp [edgeEnergy, haP]), mul_zero, zero_mul]

private theorem prob_not_subset (hJ : IsFerromagnetic J) (h : IsFolding J τ P) {Y : Finset V} (hY : Y ⊆ P) :
    (foldLaw hJ h).prob (fun U => ¬ Y ⊆ U) ≤
      2 * ∑ u ∈ Y, (∑ v ∈ Pᶜ, J u v * ferroExpect ⊤ 1 J 0 (fun σ => (σ u + σ (τ u)) * σ v) + ∑ v ∈ P \ Y, J u v * signTwoPoint J u (τ v)) := by
  have hsymm (p : V × V) : ∑ ω, mass J τ P ω (edgeEnergy J τ P p) = ∑ ω, if True then mass J τ P ω (edgeEnergy J τ P p) else 0 := by
    simp only [ite_true]
  have htie₁ {u v : V} (hu : u ∈ Y) (hv : v ∈ Pᶜ) : ∑ ω, (if (u, v) ∈ ω ∧ True then mass J τ P ω 1 else 0) ≤
      J u v * (partition J * ferroExpect ⊤ 1 J 0 (fun σ => (σ u + σ (τ u)) * σ v)) := by
    refine (sum_erase_le hJ h (u, v) (fun _ => True) fun _ _ => trivial).trans ?_
    rw [← hsymm, tie_bound hJ h (hY hu) (mem_compl.1 hv)]
  have htie₂ {u v : V} (hu : u ∈ Y) (hv : v ∈ Pᶜ) : ∑ ω, (if (τ v, τ u) ∈ ω ∧ True then mass J τ P ω 1 else 0) ≤
      J u v * (partition J * ferroExpect ⊤ 1 J 0 (fun σ => (σ u + σ (τ u)) * σ v)) := by
    refine (sum_erase_le hJ h (τ v, τ u) (fun _ => True) fun _ _ => trivial).trans ?_
    rw [← hsymm, ← tie_bound hJ h (hY hu) (mem_compl.1 hv)]
    refine sum_le_sum fun ω _ => ?_
    by_cases hτ : τ v ∈ P
    · refine le_of_eq (congrArg _ (funext fun s => ?_))
      have h₁ : τ u ∉ P := h.not_mem_of_mem u (hY hu)
      have h₂ : v ∉ P := mem_compl.1 hv
      have h₃ : J (τ v) (τ u) = J u v := by rw [h.map_eq, hJ.1.apply u v]
      simp only [edgeEnergy, hτ, h₁, h₂, hY hu, and_false, ite_true, ite_false, h₃, layerSum, h.involutive u, h.involutive v]
      ring
    · have h0 : edgeEnergy J τ P (τ v, τ u) = fun _ => 0 := by
        funext s
        simp [edgeEnergy, hτ]
      rw [h0]
      refine le_trans (le_of_eq ?_) (mass_nonneg hJ h ω (edgeEnergy_mem hJ h (u, v)))
      simp [mass]
  have hins {v : V} (p : V × V) (ω : Finset (V × V)) (hω : v ∉ freeSet P τ ω) : v ∉ freeSet P τ (insert p ω) :=
    fun hc => hω (freeSet_anti (subset_insert p ω) hc)
  have hbond₁ {u v : V} (hu : u ∈ Y) (hv : v ∈ P \ Y) : ∑ ω, (if (u, v) ∈ ω ∧ v ∉ freeSet P τ (ω.erase (u, v)) then mass J τ P ω 1 else 0) ≤
      J u v * (partition J * signTwoPoint J u (τ v)) := by
    obtain ⟨hvP, hvY⟩ := mem_sdiff.1 hv
    refine (sum_erase_le hJ h (u, v) (fun ω => v ∉ freeSet P τ ω) (hins _)).trans ?_
    exact bond_bound hJ h (hY hu) hvP fun hc => hvY (hc ▸ hu)
  have hbond₂ {u v : V} (hu : u ∈ Y) (hv : v ∈ P \ Y) : ∑ ω, (if (v, u) ∈ ω ∧ v ∉ freeSet P τ (ω.erase (v, u)) then mass J τ P ω 1 else 0) ≤
      J u v * (partition J * signTwoPoint J u (τ v)) := by
    obtain ⟨hvP, hvY⟩ := mem_sdiff.1 hv
    refine (sum_erase_le hJ h (v, u) (fun ω => v ∉ freeSet P τ ω) (hins _)).trans ?_
    refine le_trans (le_of_eq ?_) (bond_bound hJ h (hY hu) hvP fun hc => hvY (hc ▸ hu))
    have h₁ : foldedMatrix J τ v u = foldedMatrix J τ u v := by
      rw [foldedMatrix, foldedMatrix, hJ.1.apply u v, ← hJ.1.apply u (τ v), ← h.map_eq (τ v) u, h.involutive v]
    have h₂ : edgeEnergy J τ P (v, u) = edgeEnergy J τ P (u, v) := by
      funext s
      simp only [edgeEnergy, hvP, hY hu, and_self, ite_true, h₁, eq_comm (a := v)]
      split_ifs
      · rfl
      · ring
    rw [h₂]
  rw [RandomSubset.prob, expect_foldLaw, inv_mul_le_iff₀ partition_pos]
  calc _ = ∑ ω, if ¬ Y ⊆ freeSet P τ ω then mass J τ P ω 1 else 0 := by
        refine sum_congr rfl fun ω _ => ?_
        by_cases hω : Y ⊆ freeSet P τ ω <;> simp [hω]
    _ ≤ _ := sum_le_sum fun ω _ => indicator_le hJ h hY ω
    _ = ∑ u ∈ Y, ∑ v ∈ Pᶜ, (∑ ω, (if (u, v) ∈ ω ∧ True then mass J τ P ω 1 else 0) +
            ∑ ω, if (τ v, τ u) ∈ ω ∧ True then mass J τ P ω 1 else 0) +
          ∑ u ∈ Y, ∑ v ∈ P \ Y, (∑ ω, (if (u, v) ∈ ω ∧ v ∉ freeSet P τ (ω.erase (u, v)) then mass J τ P ω 1 else 0) +
            ∑ ω, if (v, u) ∈ ω ∧ v ∉ freeSet P τ (ω.erase (v, u)) then mass J τ P ω 1 else 0) := by
        rw [sum_add_distrib, sum_comm, sum_comm (s := univ) (t := Y)]
        congr 1 <;> refine sum_congr rfl fun u _ => ?_ <;> rw [sum_comm] <;> exact sum_congr rfl fun v _ => sum_add_distrib
    _ ≤ ∑ u ∈ Y, ∑ v ∈ Pᶜ, (J u v * (partition J * ferroExpect ⊤ 1 J 0 (fun σ => (σ u + σ (τ u)) * σ v)) +
            J u v * (partition J * ferroExpect ⊤ 1 J 0 (fun σ => (σ u + σ (τ u)) * σ v))) +
          ∑ u ∈ Y, ∑ v ∈ P \ Y, (J u v * (partition J * signTwoPoint J u (τ v)) + J u v * (partition J * signTwoPoint J u (τ v))) :=
        add_le_add (sum_le_sum fun u hu => sum_le_sum fun v hv => add_le_add (htie₁ hu hv) (htie₂ hu hv))
          (sum_le_sum fun u hu => sum_le_sum fun v hv => add_le_add (hbond₁ hu hv) (hbond₂ hu hv))
    _ = _ := by
        rw [← sum_add_distrib, mul_sum, mul_sum]
        refine sum_congr rfl fun u _ => ?_
        rw [mul_add, mul_add, mul_sum, mul_sum, mul_sum, mul_sum]
        congr 1 <;> exact sum_congr rfl fun v _ => by ring

end Fold

/-- **Lemma 6.7, Folding** (`l.bubble.fold`, line 1461). -/
theorem folding : Phi44Eps.Folding.Stmt := fun _ _ _ _ _ _ hJ h =>
  ⟨Fold.foldLaw hJ h, fun _ hu _ hv => Fold.expect_twoPoint hJ h hu hv, fun _ hY => Fold.prob_not_subset hJ h hY⟩

end Phi44Eps.Proofs
