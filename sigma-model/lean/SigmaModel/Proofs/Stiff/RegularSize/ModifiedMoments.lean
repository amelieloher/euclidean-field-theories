module

public import SigmaModel.Proofs.Stiff.RegularSize.PotentialAddition
public import SigmaModel.Proofs.Stiff.GaussianFreeEnergy.Moments

/-! # Mixed derivative budgets for the modified law (P2:L2643–2652). -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Stiff MeasureTheory
open scoped ENNReal NNReal

/-- At any moment order from one to sixteen, the regular derivatives and wall
derivatives give additive budgets for the modified potential. -/
theorem modified_jet_moment {g : Grid} {d k : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (N : ℕ)
    (I : Fin k → g.X ⊕ g.Y) (v : Fin k → Amb d × Amb (d+1))
    (μ : Measure (EuclidCoords g.X d)) [IsProbabilityMeasure μ] {p : ℝ≥0}
    (hp : 1 ≤ p) (hp' : p ≤ 16)
    (hW : ∀ z, ContDiffAt ℝ k
      (fun q : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        normalizedExtension (fun V' => D.family V E none V' q.2) q.1)
      (fun y => (V y : Amb (d+1)), z))
    (hWM : ∀ z, ContDiffAt ℝ k
      (fun q : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        normalizedExtension (fun V' => D.family V E (some N) V' q.2) q.1)
      (fun y => (V y : Amb (d+1)), z)) {r A B : ℝ}
    (hreg : let f := fun z => conditionalJet (D.family V E none) V z I v
      MemLp f 16 μ ∧
        euclidLp μ 16 f ≤ A * Real.exp (-r * diameter (blockLabel g ∘ I)))
    (hwall : let f := fun z => conditionalJet (fun V' => D.J V' (D.localFrame V E V') N) V z I v
      MemLp f 16 μ ∧
        euclidLp μ 16 f ≤ B * Real.exp (-r * diameter (blockLabel g ∘ I))) :
    let f := fun z => conditionalJet (D.family V E (some N)) V z I v
    MemLp f (p : ℝ≥0∞) μ ∧
      euclidLp μ p f ≤ (A+B) * Real.exp (-r * diameter (blockLabel g ∘ I)) := by
  let f := fun z => conditionalJet (D.family V E none) V z I v
  let g₁ := fun z => conditionalJet (fun V' => D.J V' (D.localFrame V E V') N) V z I v
  have he : (fun z => conditionalJet (D.family V E (some N)) V z I v) =
      fun z => f z + g₁ z := funext fun z => modified_jet_eq_add D V E N z I v (hW z) (hWM z)
  simp only [he]
  have hp16 : (p : ℝ≥0∞) ≤ 16 := by exact_mod_cast hp'
  have hfm := hreg.1.mono_exponent hp16
  have hgm := hwall.1.mono_exponent hp16
  have hfb := GaussianFreeEnergy.euclidLp_mono' hp' (f := f) (by simpa using hreg.1)
  have hgb := GaussianFreeEnergy.euclidLp_mono' hp' (f := g₁) (by simpa using hwall.1)
  refine ⟨hfm.add hgm, (GaussianFreeEnergy.euclidLp_add_le' hp hfm hgm).trans ?_⟩
  rw [add_mul]
  exact add_le_add (hfb.trans hreg.2) (hgb.trans hwall.2)

/-- Absorb an exponential contribution into the radius after the radius has
been fixed. This choice is made only at the threshold for inverse temperature. -/
theorem wall_exponential_below_radius {C c τ : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hτ : 0 < τ) :
    ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b ≥ b₀, C * Real.exp (-c*b) ≤ τ := by
  by_cases hC₀ : C = 0
  · refine ⟨1, le_rfl, fun _ _ => ?_⟩
    simpa [hC₀] using hτ.le
  have hC' : 0 < C := lt_of_le_of_ne hC (Ne.symm hC₀)
  refine ⟨max 1 (-(Real.log (τ/C))/c), le_max_left _ _, fun b hb => ?_⟩
  have h := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hb)
  have he : -c*b ≤ Real.log (τ/C) := by linarith
  have he' := Real.exp_le_exp.mpr he
  rw [Real.exp_log (div_pos hτ hC')] at he'
  exact (le_div_iff₀ hC').mp he' |>.trans_eq' (by ring)

/-- Put the three available moment budgets into one nonnegative array. -/
theorem select_mixed_budgets (m : ℕ) {R S ε : ℝ}
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hε : 0 ≤ ε) :
    ∃ sizes : ℕ → ℕ → ℝ, (∀ j k, 0 ≤ sizes j k) ∧
      (∀ j k, sizes j k ≤ R) ∧
      (∀ j k, 4 < m → j+k < m → sizes j k ≤ S) ∧
      (∀ j, 1 ≤ j → j ≤ 2 → sizes j 1 ≤ ε) ∧
      ∀ (j k : ℕ) {s t : ℝ}, 0 ≤ t → s ≤ R*t →
        (4 < m → j+k < m → s ≤ S*t) →
        (1 ≤ j → j ≤ 2 → k = 1 → s ≤ ε*t) → s ≤ sizes j k*t := by
  classical
  let lo (j k : ℕ) := if 4 < m ∧ j+k < m then S else R
  let leaf (j k : ℕ) := if 1 ≤ j ∧ j ≤ 2 ∧ k = 1 then ε else R
  let sizes (j k : ℕ) := min R (min (lo j k) (leaf j k))
  refine ⟨sizes, ?_, fun _ _ => min_le_left _ _, ?_, ?_, ?_⟩
  · intro j k
    exact le_min hR (le_min (by unfold lo; split <;> assumption)
      (by unfold leaf; split <;> assumption))
  · intro j k h₁ h₂
    refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
    dsimp only [lo]
    rw [ite_eq_left ⟨h₁, h₂⟩]
  · intro j h₁ h₂
    refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
    dsimp only [leaf]
    rw [ite_eq_left ⟨h₁, h₂, rfl⟩]
  · intro j k s t ht h₁ h₂ h₃
    dsimp only [sizes]
    rw [min_mul_of_nonneg _ _ ht, min_mul_of_nonneg _ _ ht]
    apply le_min h₁
    apply le_min
    · unfold lo
      split
      · rename_i h
        exact h₂ h.1 h.2
      · exact h₁
    · unfold leaf
      split
      · rename_i h
        exact h₃ h.1 h.2.1 h.2.2
      · exact h₁

end SigmaModel.RegularSizeEstimate
