module

public import SigmaModel.Proofs.Step.ChangeBounds.CounterBudget

/-! Combining the kinetic, gather, and affine majorants at a single step (L2133–L2135). -/

public section

namespace SigmaModel.ChangeBudget

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]
  {T : Periods G} (R : Restoration 𝕜 n)

private theorem fold_rest {t A E : ℝ} (ht : 0 ≤ t)
    (ha : Changes (affineFamily R) Periods.plane R.M t A)
    (he : Changes R.energyChange Periods.plane R.M t E)
    (Y : G) (P : Finset G) (V : Config G n) :
    T.foldChanges R.restChange Y P V =
      T.foldChanges (affineFamily R) Y P V + R.shift * T.foldChanges R.energyChange Y P V := by
  have hA := (ha.fold_summable (T := T) ht Y P V).of_norm
  have hE := (he.fold_summable (T := T) ht Y P V).of_norm.mul_left R.shift
  change (∑' Q : {Q : Finset Lattice // Q.image T.proj = P},
      (affineFamily R (T.lift Y) Q.1 (fun x => V (T.proj x)) +
        R.shift * R.energyChange (T.lift Y) Q.1 (fun x => V (T.proj x)))) = _
  rw [hA.tsum_add hE, tsum_mul_left]
  rfl

private theorem remaining_eq {t A E : ℝ} (ht : 0 ≤ t)
    (ha : Changes (affineFamily R) Periods.plane R.M t A)
    (he : Changes R.energyChange Periods.plane R.M t E)
    (F : TermFamily 𝕜 n G) (P : Finset G) (V : Config G n) :
    R.changeOn T F P V - R.shift * (∑ Y ∈ P, T.foldChanges R.energyChange Y P V) =
      ∑ Y ∈ P, ((F - T.foldTerms R.counter).gatherChange T R.M R.u Y P V +
        T.foldChanges (affineFamily R) Y P V) := by
  unfold Restoration.changeOn
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro Y _
  rw [fold_rest R ht ha he Y P V]
  ring

/-- The two component majorants of the target, with explicit anchored budgets. -/
theorem component_bounds {s F₀ C₀ A E : ℝ} (hs : 0 ≤ s) (hM : 1 ≤ R.M)
    (F : TermFamily 𝕜 n G)
    (hF : Values F T R.M R.u (s+1) F₀)
    (hC : Values R.counter Periods.plane R.M R.u (s+1) C₀)
    (ha : Changes (affineFamily R) Periods.plane R.M (s+1) A)
    (he : Changes R.energyChange Periods.plane R.M (s+1) E) :
    let J := 49 * (R.M : ℝ)^2 * (∑' h : ℕ, (1 + (h : ℝ))^2 * Real.exp (-(h : ℝ)))
    (∃ d : Finset G → ℝ,
      (∀ P V, ‖R.shift * ∑ Y ∈ P, T.foldChanges R.energyChange Y P V‖ ≤ d P) ∧
        SiteLe T R.M s id d (J * (‖R.shift‖ * E))) ∧
    (∃ d : Finset G → ℝ,
      (∀ P V, ‖R.changeOn T F P V -
        R.shift * ∑ Y ∈ P, T.foldChanges R.energyChange Y P V‖ ≤ d P) ∧
        SiteLe T R.M s id d (J * (Real.exp (2*(s+1)) * (F₀+C₀) + A))) := by
  have ht : 0 ≤ s+1 := by linarith
  let H := he.fold (T := T) hM ht
  let G₀ := (hF.sub (hC.fold (T := T) hM ht)).gatherChanges ht
  let A₀ := ha.fold (T := T) hM ht
  have HB := H.site hM
  let B := Real.exp (2*(s+1)) * (F₀+C₀) + A
  let J := 49 * (R.M : ℝ)^2 * (∑' h : ℕ, (1 + (h : ℝ))^2 * Real.exp (-(h : ℝ)))
  change (∃ d, _ ∧ SiteLe T R.M s id d (J * (‖R.shift‖ * E))) ∧
      (∃ d, _ ∧ SiteLe T R.M s id d (J * B))
  constructor
  · obtain ⟨d, hd, hsite⟩ := HB
    refine ⟨fun P => ‖R.shift‖ * d P, ?_, ?_⟩
    · intro P V
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hd P V) (norm_nonneg _)
    · intro y S hy
      change (∑ P ∈ S, Real.exp (s * T.load R.M P) * (‖R.shift‖ * d P)) ≤ _
      calc
        _ = ‖R.shift‖ * ∑ P ∈ S, Real.exp (s * T.load R.M P) * d P := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro P _
          ring
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left (hsite y S hy) (norm_nonneg R.shift)
          convert h using 1
          dsimp [J]
          ring
  · let a (Y : G) (P : Finset G) := G₀.a Y P + A₀.a Y P
    refine ⟨fun P => ∑ Y ∈ P, a Y P, ?_, ?_⟩
    · intro P V
      rw [remaining_eq R ht ha he F P V]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun Y _ =>
        (norm_add_le _ _).trans (add_le_add (G₀.value Y P V) (A₀.value Y P V)))
    · have hbudget (Y : G) (S : Finset (Finset G)) :
          ∑ P ∈ S, Real.exp ((s+1)*T.load R.M P) * a Y P ≤ B := by
        simp only [a, mul_add, Finset.sum_add_distrib]
        exact add_le_add (G₀.budget Y S) (A₀.budget Y S)
      have hB : 0 ≤ B := by simpa using hbudget 0 ∅
      have h := anchor_to_site T hM hB a
        (fun Y P => add_nonneg (G₀.nonneg Y P) (A₀.nonneg Y P)) hbudget
      convert h using 1; dsimp [J]; ring

end SigmaModel.ChangeBudget
