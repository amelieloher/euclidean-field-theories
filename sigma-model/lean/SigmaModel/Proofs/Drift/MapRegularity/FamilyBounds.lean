module

public import SigmaModel.Proofs.Drift.MapRegularity.ActionDiagrams
public import SigmaModel.Proofs.Drift.MapRegularity.GraphJetBounds
public import SigmaModel.Proofs.Drift.MapRegularity.ProductJet

/-!
# Uniform shape family bounds, L2343–2348

Every action family reduces to the same graph estimate; the joined
family has the product of two coefficients and two star lengths.
-/

@[expose] public section

open Classical Finset

namespace SigmaModel.DriftMapRegularity

noncomputable section

variable {J X Y : Type} [Fintype J] [DecidableEq J] [DecidableEq Y]
    {d m k r n : ℕ}

omit [DecidableEq Y] in
theorem joined_coefficient_bound {U V : Type} [Fintype U] [Fintype V]
    (f : ℝ → (U → Y) → ℝ) (g : ℝ → (V → Y) → ℝ)
    (rootU : U) (rootV : V) (dist : Y → Y → ℝ) (z : U ⊕ V → Y)
    (u a δ B B' : ℝ) (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hs : ContDiffAt ℝ n (fun t => f t (z ∘ Sum.inl)) u)
    (hs' : ContDiffAt ℝ n (fun t => g t (z ∘ Sum.inr)) u)
    (hf : ∀ j ≤ n, |iteratedDeriv j (fun t => f t (z ∘ Sum.inl)) u| ≤
      B * Real.exp (-a * ∑ i, dist (z (.inl rootU)) (z (.inl i))) * δ ^ j)
    (hg : ∀ j ≤ n, |iteratedDeriv j (fun t => g t (z ∘ Sum.inr)) u| ≤
      B' * Real.exp (-a * ∑ i, dist (z (.inr rootV)) (z (.inr i))) * δ ^ j)
    (j : ℕ) (hj : j ≤ n) :
    |iteratedDeriv j (fun t => f t (z ∘ Sum.inl) * g t (z ∘ Sum.inr)) u| ≤
      (B * B' * (2 : ℝ) ^ n) *
        Real.exp (-a * ((∑ i, dist (z (.inl rootU)) (z (.inl i))) +
          ∑ i, dist (z (.inr rootV)) (z (.inr i)))) * δ ^ j := by
  let F : Fin 2 → ℝ → ℝ := ![fun t => f t (z ∘ Sum.inl), fun t => g t (z ∘ Sum.inr)]
  let E : Fin 2 → ℝ := ![B * Real.exp (-a * ∑ i, dist (z (.inl rootU)) (z (.inl i))),
    B' * Real.exp (-a * ∑ i, dist (z (.inr rootV)) (z (.inr i)))]
  have he := iteratedDeriv_product_bound univ F u E (fun _ => δ)
    (by intro i _; fin_cases i <;> simp [E] <;> positivity)
    (fun _ _ => hδ)
    (by intro i _; fin_cases i <;> simpa [F])
    (by intro i _ j hj; fin_cases i; exact hf j hj; exact hg j hj) j hj
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, F, E, Matrix.cons_val_zero,
    Matrix.cons_val_one] at he
  have hpow : (2 : ℝ) ^ j ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hj
  refine he.trans ?_
  rw [← two_mul, mul_pow, mul_add, Real.exp_add]
  calc
    _ = (B * B' * 2 ^ j) *
        (Real.exp (-a * ∑ i, dist (z (.inl rootU)) (z (.inl i))) *
          Real.exp (-a * ∑ i, dist (z (.inr rootV)) (z (.inr i)))) * δ ^ j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (mul_nonneg hB hB'))
      (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))) (pow_nonneg hδ _)

def actionSingleBudget {g : StepGrid} {d m k r : ℕ} (hm : 0 < m)
    (s : ActionSingle g.block d m k r) (a B p q M : ℝ) :
    Fin (actionSingleShape hm s).edges → ℝ :=
  s.2.2.budget (U := Fin (actionVertex s.1).sites) (actionBudget hm a B p q s.1) M

def actionJoinedBudget {g : StepGrid} {d m k r : ℕ} (hm : 0 < m)
    (s : ActionJoined g.block d m k r) (n : ℕ) (a B p q M : ℝ) :
    Fin (actionJoinedShape hm s).edges → ℝ :=
  s.2.2.2.2.budget (U := Fin (actionVertex s.1).sites ⊕ Fin (actionVertex s.2.1).sites)
    (actionBudget hm a B p q s.1 * actionBudget hm a B p q s.2.1 * (2 : ℝ)^n) M

theorem fixed_budget_nonneg {U S : Type} [Fintype U] [LinearOrder S] {r : ℕ}
    {D N : Finset S} {allowed : Finpartition N → Prop} [DecidablePred allowed]
    (s : FixedWickChoices (m := r) D N allowed) {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (e : Fin (Fintype.card (WickEdges U (Fin r) s.Pairs))) :
    0 ≤ s.budget (U := U) B M e := by
  unfold FixedWickChoices.budget
  rcases (Fintype.equivFin (WickEdges U (Fin r) s.Pairs)).symm e with _ | _ | _ | _ 
  · exact hB
  · exact zero_le_one
  · exact hM
  · exact hM

theorem actionSingle_internal_le {J : Type} {d m k r : ℕ} (hm : 0 < m)
    (s : ActionSingle J d m k r) : (actionSingleShape hm s).internal ≤ m := by
  change Fintype.card (Fin (actionVertex s.1).sites) ≤ m
  simpa only [Fintype.card_fin] using action_sites_le hm s.1

theorem actionJoined_internal_le {J : Type} {d m k r : ℕ} (hm : 0 < m)
    (s : ActionJoined J d m k r) : (actionJoinedShape hm s).internal ≤ m + m := by
  change Fintype.card (Fin (actionVertex s.1).sites ⊕ Fin (actionVertex s.2.1).sites) ≤ m + m
  simpa only [Fintype.card_sum, Fintype.card_fin] using
    add_le_add (action_sites_le hm s.1) (action_sites_le hm s.2.1)

end

end SigmaModel.DriftMapRegularity

