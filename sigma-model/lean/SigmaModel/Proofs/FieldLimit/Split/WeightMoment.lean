module

public import SigmaModel.Proofs.FieldLimit.Split.Identity
public import SigmaModel.Proofs.FieldLimit.Split.WeightedSum
public import SigmaModel.Proofs.Bg.Lattice.Cell.Poincare

/-! FieldSplit: sum the absolute refinement weights and apply the two
cell Poincaré bounds of L7922–L7927. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.FieldSplit

open Bg.Cell

/-- The variation and L¹ bounds for the weighted refinement of any family of
measurable tests with a uniform moment bound. -/
theorem refinement_moment :
    ∃ K : ℝ, 0 < K ∧ ∀ (Ω E : Type) [MeasurableSpace Ω] [NormedAddCommGroup E]
      [NormedSpace ℝ E] {μ : Measure Ω} {p : ℝ≥0}, 1 ≤ p →
      ∀ {f : E2 → ℝ} {A V : ℝ}, IsFieldBV f A V →
      ∀ {s : ℝ}, 0 < s → ∀ {L : ℕ}, 0 < L →
      ∀ {C : ℝ}, 0 ≤ C →
      ∀ (u : Lattice → (Fin 2 → Fin L) → Ω → E),
      (∀ z a, SpinLpLe μ p (u z a) C) →
      SpinLpLe μ p (fun q => ∑' z, ∑ a : Fin 2 → Fin L,
        (fieldWeight (s/L) f (childIndex z a) - fieldWeight s f z / (L : ℝ)^2) • u z a q)
        (C*K*min (∫ x, |f x|) (s*V)) := by
  obtain ⟨K₀, hK₀, hpoinc⟩ := Bg.CellPoincare.proof
  let K := max 2 K₀
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro Ω E _ _ _ μ p hp f A V hf s hs L hL C hC u hu
  let w (z : Lattice) (a : Fin 2 → Fin L) :=
    fieldWeight (s/L) f (childIndex z a) - fieldWeight s f z / (L : ℝ)^2
  let e := childEquiv hL
  have hfine : (Function.support (fieldWeight (s/L) f)).Finite :=
    cellMass_finite_support hf.2.2.2.2.1 0 (by positivity)
  have hcoarse : (Function.support (fieldWeight s f)).Finite :=
    cellMass_finite_support hf.2.2.2.2.1 0 hs
  let H := (hfine.image (fun y => (e.symm y).1)).union hcoarse
  let S := H.toFinset
  have hsupp : ∀ z ∉ S, ∀ a, w z a = 0 := by
    intro z hz a
    have hcoarse' : fieldWeight s f z = 0 := by
      by_contra h
      apply hz
      exact H.mem_toFinset.mpr (Or.inr h)
    have hfine' : fieldWeight (s/L) f (childIndex z a) = 0 := by
      by_contra h
      apply hz
      apply H.mem_toFinset.mpr
      left
      refine ⟨childIndex z a, h, ?_⟩
      change (e.symm (e (z,a))).1 = z
      rw [e.symm_apply_apply]
    simp [w, hcoarse', hfine']
  have h := SpinLpLe.weighted_tsum hp w u S hsupp hC hu
  have hp' := (hpoinc f hf.2.1 V hf.2.2.2.1 hf.2.2.2.2.2.2 0 s L hs hL).2
  change (∑' z, ∑ a, |w z a|) ≤ _ at hp'
  have hi : 0 ≤ ∫ x, |f x| := integral_nonneg fun _ => abs_nonneg _
  have hV := hf.2.2.2.1
  have hmin : min (2 * ∫ x, |f x|) (K₀ * s * V) ≤ K * min (∫ x, |f x|) (s*V) := by
    rw [mul_min_of_nonneg _ _ (by dsimp [K]; positivity)]
    refine le_min ?_ ?_
    · exact min_le_left .. |>.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hi)
    · refine (min_le_right ..).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right ..) (mul_nonneg hs.le hV)
  refine h.mono ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hp'.trans hmin) hC

end SigmaModel.FieldSplit
