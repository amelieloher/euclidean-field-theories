module

public import SigmaModel.Proofs.Step.Taylor.PolyEval
public import SigmaModel.Proofs.Step.Taylor.FamilyTail
public import SigmaModel.Proofs.Step.Evaluation.DegreeBounds

/-! Bounded degrees and absolute coefficient budgets for the matched polynomial families
(L2081–L2088). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical StepEvaluation PolynomialSums

private theorem letter_degree (x y : Lattice) :
    LetterDegree 1 (letter (.out x) (.out y) : Gram Lattice Lattice) := by
  apply LetterDegree.of_polynomial
  simp [letterPoly]

private theorem letter_prod_degree {ι : Type} (S : Finset ι) (x y : ι → Lattice) :
    LetterDegree S.card (∏ i ∈ S, (letter (.out (x i)) (.out (y i)) : Gram Lattice Lattice)) := by
  induction S using Finset.induction_on with
  | empty => simpa using LetterDegree.one (d := 0)
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    exact (LetterDegree.mul (letter_degree (x i) (y i)) ih).mono (by omega)

theorem gramAtom_degree {h : ℕ} (hh : 1 ≤ h) (sym : Finset (Bool × Bool × Bool))
    (r : Fin h → Site 0 0 × Site 0 0) : LetterDegree h (gramAtom sym r) := by
  unfold gramAtom
  have hp (γ : Bool × Bool × Bool) :
      LetterDegree h (∏ i, (letter (.out (toLattice (sqMap γ (r i).1)))
        (.out (toLattice (sqMap γ (r i).2))) : Gram Lattice Lattice)) := by
    simpa using letter_prod_degree Finset.univ (fun i => toLattice (sqMap γ (r i).1))
      (fun i => toLattice (sqMap γ (r i).2))
  apply LetterDegree.sub
  · exact LetterDegree.smul _ (LetterDegree.sum sym _ fun γ _ => hp γ)
  · apply LetterDegree.smul
    apply LetterDegree.mono (d := 1) _ hh
    unfold gramSquare
    exact LetterDegree.smul _ (LetterDegree.sum Finset.univ _ (fun i _ =>
      LetterDegree.add (letter_degree _ _) (letter_degree _ _)))

theorem polySeries_degree {h : ℕ} (hh : 1 ≤ h) (sym : Finset (Bool × Bool × Bool))
    (a : (Fin h → Site 0 0 × Site 0 0) → ℝ) : LetterDegree h (polySeries sym a) := by
  rw [polySeries_sum]
  exact LetterDegree.gramSum _ fun r => LetterDegree.smul _ (gramAtom_degree hh sym r)

/-- Restriction keeps the original exponential family budget. -/
theorem family_restrict {h : ℕ} {σ N : ℝ}
    {a : (Fin h → Site 0 0 × Site 0 0) → ℝ} (ha : FamilyLe σ N a)
    (keep : (Fin h → Site 0 0 × Site 0 0) → Prop) :
    FamilyLe σ N (fun r => if keep r then a r else 0) := by
  intro S
  refine (Finset.sum_le_sum (fun r _ => ?_)).trans (ha S)
  change |if keep r then a r else 0| * pairWeight σ r ≤ |a r| * pairWeight σ r
  split_ifs
  · exact le_rfl
  · simp only [abs_zero, zero_mul]
    exact mul_nonneg (abs_nonneg _) (FormalContraction.weight_nonneg _ _)

/-- The coefficient norm of a removed polynomial family is bounded by its exponential
displacement tail, with the affine compensation included. -/
theorem polySeries_tail_norm {h : ℕ} {σ N t : ℝ}
    (hσ : 0 ≤ σ) (sym : Finset (Bool × Bool × Bool))
    (a : (Fin h → Site 0 0 × Site 0 0) → ℝ) (ha : FamilyLe σ N a)
    (drop : (Fin h → Site 0 0 × Site 0 0) → Prop)
    (hd : ∀ r, drop r → t ≤ LocNear.polyLength r) :
    (polySeries sym (fun r => if drop r then a r else 0)).NormLe
      (fun _ => 1) (3 * Real.exp (-σ * t) * N) := by
  let b := fun r => if drop r then |a r| * (1 + |compensation r|) else 0
  obtain ⟨hb, hbound⟩ := family_tail_sum hσ a ha drop hd
  have hF (r : Fin h → Site 0 0 × Site 0 0) :
      ((if drop r then a r else 0) • gramAtom sym r).NormLe (fun _ => 1) (b r) := by
    have h := Tools.normLe_smul (gramAtom_norm sym r (R := 1) le_rfl)
      (if drop r then a r else 0)
    by_cases hr : drop r <;> simpa [b, hr] using h
  rw [polySeries_sum]
  exact FormalBoundsEstimates.normLe_mono
    (Tools.normLe_gramSum (fun _ => zero_lt_one) hF hb).2 hbound

/-- The polynomial coefficient budget before truncation. -/
theorem polySeries_norm {h : ℕ} {σ N : ℝ} (hσ : 0 ≤ σ)
    (sym : Finset (Bool × Bool × Bool)) (a : (Fin h → Site 0 0 × Site 0 0) → ℝ)
    (ha : FamilyLe σ N a) :
    (polySeries sym a).NormLe (fun _ => 1) (3 * N) := by
  simpa using polySeries_tail_norm hσ sym a ha (fun _ => True) (t := 0)
    (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)

private theorem atom_family_summable {h : ℕ} {σ N : ℝ} (hσ : 0 ≤ σ)
    (sym : Finset (Bool × Bool × Bool)) (a : (Fin h → Site 0 0 × Site 0 0) → ℝ)
    (ha : FamilyLe σ N a) : Gram.SummableFamily (fun r => a r • gramAtom sym r) := by
  have hS := (family_tail_sum hσ a ha (fun _ => True) (t := 0)
    (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)).1
  have hb : Summable (fun r => |a r| * (1 + |compensation r|)) := by simpa using hS
  apply Tools.normLe_summableFamily (ω := fun _ => 1) (fun _ => zero_lt_one) _ hb
  intro r
  simpa using Tools.normLe_smul (gramAtom_norm sym r (R := 1) le_rfl) (a r)

/-- Keeping and dropping terms partitions the polynomial series coefficient by coefficient. -/
theorem polySeries_partition {h : ℕ} {σ N : ℝ} (hσ : 0 ≤ σ)
    (sym : Finset (Bool × Bool × Bool)) (a : (Fin h → Site 0 0 × Site 0 0) → ℝ)
    (ha : FamilyLe σ N a) (keep : (Fin h → Site 0 0 × Site 0 0) → Prop) :
    polySeries sym a =
      polySeries sym (fun r => if keep r then a r else 0) +
        polySeries sym (fun r => if ¬ keep r then a r else 0) := by
  let a₁ := fun r => if keep r then a r else 0
  let a₂ := fun r => if ¬ keep r then a r else 0
  have h₁ := atom_family_summable hσ sym a₁ (family_restrict ha keep)
  have ha₂ : FamilyLe σ N a₂ := by
    intro S
    refine (Finset.sum_le_sum (fun r _ => ?_)).trans (ha S)
    dsimp [a₂]
    by_cases hr : keep r
    · simp [hr, mul_nonneg (abs_nonneg _) (FormalContraction.weight_nonneg σ r)]
    · simp [hr]
  have h₂ := atom_family_summable hσ sym a₂ ha₂
  simp only [polySeries_sum]
  ext m
  change (∑' r, MvPowerSeries.coeff m (a r • gramAtom sym r)) =
    (∑' r, MvPowerSeries.coeff m (a₁ r • gramAtom sym r)) +
      (∑' r, MvPowerSeries.coeff m (a₂ r • gramAtom sym r))
  rw [← (h₁ m).of_abs.tsum_add (h₂ m).of_abs]
  apply tsum_congr
  intro r
  by_cases hr : keep r <;> simp [a₁, a₂, hr]

end SigmaModel.ModelTaylorAux
