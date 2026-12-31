module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import SigmaModel.Statements.Model.Trace

/-!
# Cyclic row partition integral

`RowPartitionCycle` expands the row kernel of Paper 1, L275–L284, into the
bond energy of L203–L208.

-/

public section

open MeasureTheory

namespace SigmaModel

private theorem cycleNext_eq_add_one {T : ℕ} (i : Fin (T + 1)) : Bg.cycleNext i = i + 1 := by
  apply Fin.ext
  simp [Bg.cycleNext, Fin.val_add]

private noncomputable def rowEnergy {n W : ℕ} (r : Config (Fin (W + 1)) n) : ℝ :=
  ∑ j, ‖(r j : Amb n) - (r (j + 1) : Amb n)‖ ^ 2

private theorem step_first {T W : ℕ} (i : Fin (T + 1)) (j : Fin (W + 1)) :
    ((i, j) : Site (T + 1) (W + 1)) + step (T + 1) (W + 1) 0 = (i + 1, j) := by
  change ((i + 1 : Fin (T + 1)), (j + 0 : Fin (W + 1))) = (i + 1, j)
  rw [add_zero]

private theorem step_second {T W : ℕ} (i : Fin (T + 1)) (j : Fin (W + 1)) :
    ((i, j) : Site (T + 1) (W + 1)) + step (T + 1) (W + 1) 1 = (i, j + 1) := by
  change ((i + 0 : Fin (T + 1)), (j + 1 : Fin (W + 1))) = (i, j + 1)
  rw [add_zero]

private theorem torusEnergy_eq_rowEnergy {n T W : ℕ} (β : ℝ)
    (q : Fin (T + 1) → Config (Fin (W + 1)) n) :
    torusEnergy (t := T + 1) (w := W + 1) β (fun x => q x.1 x.2) =
      β / 2 * ∑ i, ∑ j, ‖(q i j : Amb n) - (q (i + 1) j : Amb n)‖ ^ 2 +
        β / 2 * ∑ i, rowEnergy (q i) := by
  unfold torusEnergy energyOn
  rw [Fin.sum_univ_two, bondsMeeting_univ, bondsMeeting_univ]
  have sum_sites (f : Site (T + 1) (W + 1) → ℝ) :
      ∑ x, f x = ∑ i : Fin (T + 1), ∑ j : Fin (W + 1), f (i, j) :=
    Fintype.sum_prod_type f
  rw [sum_sites, sum_sites]
  simp only [bondEnergy, step_first, step_second, rowEnergy, Finset.mul_sum]

private theorem prod_rowTransferKernel {n T W : ℕ} (β : ℝ)
    (q : Fin (T + 1) → Config (Fin (W + 1)) n) :
    (∏ i : Fin (T + 1), rowTransferKernel β (q i, q (Bg.cycleNext i))) =
      (Real.exp (-torusEnergy (t := T + 1) (w := W + 1) β (fun x => q x.1 x.2)) : ℂ) := by
  have h2 : ∑ i : Fin (T + 1), rowEnergy (q (i + 1)) = ∑ i, rowEnergy (q i) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (T + 1))) fun i => rowEnergy (q i)
  unfold rowTransferKernel
  rw [← Complex.ofReal_prod, ← Real.exp_sum]
  congr 2
  rw [torusEnergy_eq_rowEnergy, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [cycleNext_eq_add_one, Finset.sum_add_distrib]
  change -(_ + β / 4 * (∑ i, rowEnergy (q i) + ∑ i, rowEnergy (q (i + 1)))) = _
  rw [h2]
  ring

private theorem map_productUnif_uncurry {n T W : ℕ} (hn : 1 ≤ n) :
    (Measure.pi fun _ : Fin (T + 1) => productUnif (Fin (W + 1)) n).map
      (MeasurableEquiv.curry (Fin (T + 1)) (Fin (W + 1)) (Sph n)).symm =
      Measure.pi fun _ : Fin (T + 1) × Fin (W + 1) => sphUnif n := by
  have := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif (Fin (W + 1)) n) := by
    unfold productUnif
    infer_instance
  symm
  refine Measure.pi_eq fun s _ => ?_
  rw [MeasurableEquiv.map_apply]
  have preimage_pi :
      (MeasurableEquiv.curry (Fin (T + 1)) (Fin (W + 1)) (Sph n)).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) := by
    ext q
    simp [MeasurableEquiv.curry, Function.uncurry]
  rw [preimage_pi, Measure.pi_pi]
  simp only [productUnif, Measure.pi_pi]
  rw [Fintype.prod_prod_type]

theorem RowPartitionCycle.proof : RowPartitionCycle.Stmt := by
  intro n hn β t w ht hw
  obtain ⟨T, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.out
  obtain ⟨W, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.out
  have := isProbabilityMeasure_sphUnif hn
  intro ν g
  have hν : IsProbabilityMeasure ν := by
    unfold ν productUnif
    infer_instance
  let density (q : Config (Site (T + 1) (W + 1)) n) := Real.exp (-torusEnergy β q)
  have hg : g = fun q => (density (fun x => q x.1 x.2) : ℂ) :=
    funext fun q => prod_rowTransferKernel β q
  have hc : Continuous g := by
    rw [hg]
    refine Complex.continuous_ofReal.comp (Real.continuous_exp.comp ?_)
    exact ((continuous_energyOn β Finset.univ).comp (continuous_pi fun x =>
      (continuous_apply x.2).comp (continuous_apply x.1))).neg
  refine ⟨hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
  let uncurryRows := (MeasurableEquiv.curry (Fin (T + 1)) (Fin (W + 1)) (Sph n)).symm
  have hmeasure : productUnif (Site (T + 1) (W + 1)) n =
      (Measure.pi fun _ : Fin (T + 1) => ν).map uncurryRows :=
    (map_productUnif_uncurry hn).symm
  have hpartition : partitionFn β (T + 1) (W + 1) n =
      ∫ q, density (uncurryRows q) ∂Measure.pi fun _ => ν := by
    rw [partitionFn, hmeasure]
    exact integral_map_equiv uncurryRows density
  rw [hpartition, hg]
  exact (integral_ofReal (𝕜 := ℂ)).symm

end SigmaModel
