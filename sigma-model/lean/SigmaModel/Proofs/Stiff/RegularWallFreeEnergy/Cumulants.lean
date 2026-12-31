module

public import SigmaModel.Proofs.Euclid.Cumulants.Compare
public import SigmaModel.Proofs.Euclid.Cumulants.LogCumulants
import SigmaModel.Proofs.Drift.FiniteSide.Scales

/-! # Free energy comparison by cumulants, P2:L2670–2677. -/

public section

namespace SigmaModel.RegularWallFreeEnergy

open MeasureTheory Finset
open scoped ENNReal NNReal

noncomputable section

private def comparisonCount (A : ℝ) (m : ℕ) : ℝ :=
  ∑ π : Finpartition (univ : Finset (Fin m)),
    (∑ P : Finpartition (univ : Finset π.parts), ((P.parts.card - 1).factorial : ℝ)) *
      π.parts.card * A^(π.parts.card-1)

private theorem comparisonCount_nonneg {A : ℝ} (hA : 0 ≤ A) (m : ℕ) :
    0 ≤ comparisonCount A m := by
  unfold comparisonCount
  positivity

/-- A uniform bound on the cumulant inputs and an exponentially small coupled difference
give the same exponential comparison of free energies at any positive order up to k. -/
theorem free_energy_cumulant_compare (k : ℕ) {A E c : ℝ}
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hc : 0 < c) :
    ∃ K > 0, ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {d : ℕ} {γ₀ γ₁ b : ℝ} {U₀ U₁ : Set (κ → ℝ)}
    {W₀ W₁ : (κ → ℝ) → EuclidCoords ι d → ℝ} {θ : κ → ℝ},
    1 ≤ b → θ ∈ U₀ → θ ∈ U₁ → EuclidFamily U₀ W₀ γ₀ → EuclidFamily U₁ W₁ γ₁ →
    ∀ (ν : Measure (EuclidCoords ι d × EuclidCoords ι d)),
    IsProbabilityMeasure ν → Bg.IsCoupling (euclidLaw b (W₀ θ)) (euclidLaw b (W₁ θ)) ν →
    (∀ J : List κ, 1 ≤ J.length → J.length ≤ k →
      let f := euclidJet W₀ J [] θ
      let g := euclidJet W₁ J [] θ
      MemLp f ((k : ℝ≥0) : ℝ≥0∞) (euclidLaw b (W₀ θ)) ∧
      MemLp g ((k : ℝ≥0) : ℝ≥0∞) (euclidLaw b (W₁ θ)) ∧
      euclidLp (euclidLaw b (W₀ θ)) k f ≤ A ∧ euclidLp (euclidLaw b (W₁ θ)) k g ≤ A ∧
      MemLp (fun z => g z.2 - f z.1) ((k : ℝ≥0) : ℝ≥0∞) ν ∧
      euclidLp ν k (fun z => g z.2 - f z.1) ≤ E * Real.exp (-c*b)) →
    ∀ {m : ℕ}, 0 < m → m ≤ k → ∀ label : Fin m → κ,
      |euclidParamPartial (fun u => euclidFreeEnergy b (W₁ u)) (List.ofFn label) θ -
        euclidParamPartial (fun u => euclidFreeEnergy b (W₀ u)) (List.ofFn label) θ| ≤
        K * Real.exp (-(c/2)*b) := by
  classical
  let T := ∑ m ∈ range (k+1), comparisonCount A m
  let D := (k.factorial : ℝ) / (c/2)^k
  have hT : 0 ≤ T := sum_nonneg fun i _ => comparisonCount_nonneg hA i
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨1 + T * E * D, by positivity, ?_⟩
  intro ι κ _ _ _ _ d γ₀ γ₁ b U₀ U₁ W₀ W₁ θ hb hθ₀ hθ₁ hW₀ hW₁ ν hpν hν hmom m hm hmk label
  let ε := E * Real.exp (-c*b)
  have hb' : 0 < b := zero_lt_one.trans_le hb
  rw [(EuclidLogCumulants.proof d γ₁ b U₁ W₁ hb' hW₁ θ hθ₁ m label hm).2,
    (EuclidLogCumulants.proof d γ₀ b U₀ W₀ hb' hW₀ θ hθ₀ m label hm).2,
    ← sum_sub_distrib]
  have hpart (π : Finpartition (univ : Finset (Fin m))) : π.parts.card ≤ m :=
    π.card_parts_le_card.trans_eq (by simp)
  let F (π : Finpartition (univ : Finset (Fin m))) (B : π.parts) :=
    euclidJet W₀ (B.1.toList.map label) [] θ
  let G (π : Finpartition (univ : Finset (Fin m))) (B : π.parts) :=
    euclidJet W₁ (B.1.toList.map label) [] θ
  have hsum : |∑ π, ((-b)^(π.parts.card-1) * Bg.jointCumulant (euclidLaw b (W₁ θ)) (G π) -
      (-b)^(π.parts.card-1) * Bg.jointCumulant (euclidLaw b (W₀ θ)) (F π))| ≤
      b^k * (comparisonCount A m * ε) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    unfold comparisonCount
    rw [sum_mul, mul_sum]
    apply sum_le_sum
    intro π _
    have hn : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mem_univ _⟩
    let _ : Nonempty π.parts := (π.parts_nonempty hn.ne_empty).coe_sort
    have hp : (Fintype.card π.parts : ℝ≥0) ≤ (k : ℝ≥0) := by
      simpa only [Fintype.card_coe] using
        (show (π.parts.card : ℝ≥0) ≤ (k : ℝ≥0) by exact_mod_cast (hpart π).trans hmk)
    have hπ := EuclidCumulantCompare.proof _ _ ν hpν hν
      (fun B : π.parts => euclidJet W₀ (B.1.toList.map label) [] θ)
      (fun B : π.parts => euclidJet W₁ (B.1.toList.map label) [] θ)
      k A ε hp hA (by positivity) (fun B => by
        have hB : 0 < B.1.card := card_pos.mpr (π.nonempty_of_mem_parts B.2)
        exact hmom (B.1.toList.map label) (by simpa using hB)
          (by simpa using (card_le_univ B.1).trans (by simpa using hmk)))
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_of_pos hb']
    have hh := (hpart π).trans hmk
    exact mul_le_mul (pow_le_pow_right₀ hb ((Nat.sub_le _ _).trans hh))
      (by simpa only [Fintype.card_coe, F, G] using hπ) (abs_nonneg _) (by positivity)
  refine hsum.trans ?_
  have hcount : comparisonCount A m ≤ T := single_le_sum
    (fun i _ => comparisonCount_nonneg hA i) (mem_range.mpr (by omega))
  have habsorb : b^k * Real.exp (-c*b) ≤ D * Real.exp (-(c/2)*b) :=
    DriftFiniteSide.absorb_side_power hc hb'.le k
  calc
    _ ≤ b^k * (T * ε) := by gcongr
    _ = T * E * (b^k * Real.exp (-c*b)) := by dsimp [ε]; ring
    _ ≤ T * E * (D * Real.exp (-(c/2)*b)) := by gcongr
    _ ≤ _ := by rw [← mul_assoc, add_mul, one_mul]; linarith [Real.exp_pos (-(c/2)*b)]

/-- Interpolating two exponential bounds halves both exponents. -/
theorem interpolate_exponential_bounds {x A B s t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs : x ≤ A * Real.exp s) (ht : x ≤ B * Real.exp t) :
    x ≤ (A+B) * Real.exp ((s+t)/2) := by
  rcases le_total s t with h | h
  · exact hs.trans (mul_le_mul (le_add_of_nonneg_right hB)
      (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (add_nonneg hA hB))
  · exact ht.trans (mul_le_mul (le_add_of_nonneg_left hA)
      (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (add_nonneg hA hB))

end

end SigmaModel.RegularWallFreeEnergy

