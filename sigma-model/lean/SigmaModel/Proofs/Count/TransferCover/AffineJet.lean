module

public import SigmaModel.Defs.Count.Remainder
public import SigmaModel.Proofs.Step.BulkTests.AngleJet
public import SigmaModel.Proofs.Tools.JetLe.Basic

/-! Extracting an affine test from the infimum jet budget (L7005–L7009). -/

public section

namespace SigmaModel

/-- The infimum of the allowed jet budgets controls an aligned second angle derivative,
with the two powers of the generator scale retained. -/
theorem CountRemainder.affine_le_jet {G : Type} [AddCommGroup G] {n r : ℕ}
    {T : Periods G} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}
    {f : Config G n → ℂ} {e v : Amb n} (h : IsFrame e v)
    (hr : 2 ≤ r) (hu : 0 < u) (d : G → ℝ)
    (hd : ∀ x, |d x| ≤ (1 + (T.graphDist x o : ℝ)) ^ 8)
    (hs : ContDiffAt ℝ 2 (fun t : ℝ => f fun x => tilt h (t * d x)) 0) :
    ENNReal.ofReal (‖iteratedDeriv 2 (fun t : ℝ =>
      f fun x => tilt h (t * d x)) 0‖ * u ^ 2) ≤ CountRemainder.jet T r u o E f := by
  unfold CountRemainder.jet
  apply le_iInf
  intro N
  apply ENNReal.ofReal_le_ofReal
  exact (le_div_iff₀ (sq_pos_of_pos hu)).mp
    (RawBulkTests.angleLine_second_le h hr hu d hd N.property hs)

/-- An anchored smooth norm controls the absolute sum of second angle tests at
the anchor, including the factor arising from the generator scale. -/
theorem CountRemainder.affine_sum_le_smoothNorm {G : Type} [AddCommGroup G] {n r M : ℕ}
    {T : Periods G} {u p B : ℝ} {o : G} {e v : Amb n} (h : IsFrame e v)
    (hr : 2 ≤ r) (hu : 0 < u) (hp : 0 ≤ p) (hB : 0 ≤ B)
    (d : G → ℝ) (hd : ∀ x, |d x| ≤ (1 + (T.graphDist x o : ℝ)) ^ 8)
    (F : TermFamily ℂ n G)
    (hs : ∀ P E, ContDiffAt ℝ 2 (fun t : ℝ => F o P E fun x => tilt h (t * d x)) 0)
    (hF : CountRemainder.smoothNorm T r M u p F ≤ ENNReal.ofReal B) :
    let f := fun k : Finset G × Finset (EdgeOf G) =>
      ‖iteratedDeriv 2 (fun t : ℝ => F o k.1 k.2 fun x => tilt h (t * d x)) 0‖ * u ^ 2
    (Summable f) ∧ (∑' k, f k) ≤ B := by
  intro f
  have hnonneg (k : Finset G × Finset (EdgeOf G)) : 0 ≤ f k := by
    unfold f
    positivity
  have hsum : (∑' k, ENNReal.ofReal (f k)) ≤ ENNReal.ofReal B := by
    refine (ENNReal.tsum_le_tsum fun k => ?_).trans
      ((le_iSup (fun o => ∑' k : Finset G × Finset (EdgeOf G),
        ENNReal.ofReal (Real.exp (p * T.load M k.1)) *
          CountRemainder.jet T r u o k.2 (F o k.1 k.2)) o).trans hF)
    refine (CountRemainder.affine_le_jet (E := k.2) h hr hu d hd (hs k.1 k.2)).trans ?_
    exact le_mul_of_one_le_left' (by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity)))
  have hfin (S : Finset (Finset G × Finset (EdgeOf G))) : ∑ k ∈ S, f k ≤ B := by
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hnonneg k]
    exact (ENNReal.sum_le_tsum S).trans hsum
  exact ⟨summable_of_sum_le hnonneg hfin, Real.tsum_le_of_sum_le hnonneg hfin⟩

/-- A value on the open graph test region is bounded by the infimum
jet budget. -/
theorem CountRemainder.value_le_jet {G : Type} [AddCommGroup G] {n r : ℕ}
    {T : Periods G} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}
    (f : Config G n → ℂ) (hu : 0 < u) (q : Config G n)
    (hq : ∀ e ∈ E, ‖T.diff q e‖ < 4 * u) :
    ENNReal.ofReal ‖f q‖ ≤ CountRemainder.jet T r u o E f := by
  unfold CountRemainder.jet
  apply le_iInf
  intro N
  exact ENNReal.ofReal_le_ofReal (Tools.jetLe_value N.property hu q hq)

/-- A finite smooth norm controls absolute evaluations with an independently
chosen graph-test configuration at each key. -/
theorem CountRemainder.value_sum_le_smoothNorm {G : Type} [AddCommGroup G] {n r M : ℕ}
    {T : Periods G} {u p B : ℝ} (o : G) (F : TermFamily ℂ n G) (hu : 0 < u)
    (hp : 0 ≤ p) (hB : 0 ≤ B)
    (q : Finset G × Finset (EdgeOf G) → Config G n)
    (hq : ∀ k e, e ∈ k.2 → ‖T.diff (q k) e‖ < 4 * u)
    (hF : CountRemainder.smoothNorm T r M u p F ≤ ENNReal.ofReal B) :
    (Summable fun k => ‖F o k.1 k.2 (q k)‖) ∧
      (∑' k, ‖F o k.1 k.2 (q k)‖) ≤ B := by
  let f := fun k : Finset G × Finset (EdgeOf G) => ‖F o k.1 k.2 (q k)‖
  have hsum : (∑' k, ENNReal.ofReal (f k)) ≤ ENNReal.ofReal B := by
    refine (ENNReal.tsum_le_tsum fun k => ?_).trans
      ((le_iSup (fun o => ∑' k : Finset G × Finset (EdgeOf G),
        ENNReal.ofReal (Real.exp (p * T.load M k.1)) *
          CountRemainder.jet T r u o k.2 (F o k.1 k.2)) o).trans hF)
    refine (CountRemainder.value_le_jet (r := r) (o := o) (E := k.2)
      (F o k.1 k.2) hu (q k) (hq k)).trans ?_
    exact le_mul_of_one_le_left' (by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity)))
  have hfin (S : Finset (Finset G × Finset (EdgeOf G))) : ∑ k ∈ S, f k ≤ B := by
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => norm_nonneg _]
    exact (ENNReal.sum_le_tsum S).trans hsum
  exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) hfin,
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hfin⟩

end SigmaModel
