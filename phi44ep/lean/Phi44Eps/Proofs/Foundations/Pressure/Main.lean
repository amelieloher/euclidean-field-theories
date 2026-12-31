module

public import Phi44Eps.Statements.Foundations.P1a.FreeStates
public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.Foundations.Pressure.Cubes
import Phi44Eps.Proofs.Foundations.Pressure.Partition
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.FreeState.Volume
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S5.Interaction.Kernel

/-!
# The pressure and the spontaneous magnetisation exist

Paper `paper/phi44eps.tex`, lines 324–328 and 4633–4637.

* `isInteractionKernel_of_isCutoff`: the kernel `-(A + λ + D_R)` is even, nonnegative off the origin and summable.
* `pressureExists`: `log Z` is superadditive and at most `K|Λ|` (`Partition`), so it has a limit per site along the boxes (`Cubes`).
* `spontaneousMagnetisationExists`: the mean of a spin in a finite set increases with the uniform field, and so does its limit; it is nonnegative.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace Pressure

private theorem laplaceKernel_neg (F : ℝ → ℝ) (x : Site) : laplaceKernel F (-x) = laplaceKernel F x := by
  have h (p : Space) : momentumDot p (-x) = -momentumDot p x := by
    simp only [momentumDot, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
  simp only [laplaceKernel, h, Real.cos_neg]

private theorem integral_heat_nonneg (ε : ℝ) (x : Site) {s : Set ℝ} (hs : MeasurableSet s) (h0 : s ⊆ Set.Ioi 0) :
    0 ≤ ∫ t in s, heatKernel t x * t ^ (-1 - alphaExp ε / 2) :=
  setIntegral_nonneg hs fun _ ht => mul_nonneg (Kernels.heatKernel_nonneg (h0 ht).le x) (Real.rpow_nonneg (h0 ht).le _)

/-- The interaction kernels of the paper, with and without cutoff, are ferromagnetic and summable. -/
theorem isInteractionKernel_of_isCutoff {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (lam : ℝ) {D : Site → ℝ} (hD : IsCutoff ε D) :
    IsInteractionKernel (interactionKernel ε lam D) := by
  have hrow := kernelRowSums ε hε
  have hA (x : Site) : kineticKernel ε (-x) = kineticKernel ε x := laplaceKernel_neg _ x
  have hs {D : Site → ℝ} (h : Summable D) : Summable (interactionKernel ε lam D) :=
    ((hrow.1.summable.add (hasSum_ite_eq (0 : Site) lam).summable).add h).neg
  rcases hD with rfl | ⟨R, hR, rfl⟩
  · refine ⟨fun x => by simp only [interactionKernel, hA, neg_eq_zero, Pi.zero_apply], fun x hx => ?_, hs summable_zero⟩
    rw [Interaction.interactionKernel_of_ne hx, (hrow.2.1 x hx).2, Pi.zero_apply, sub_zero]
    exact mul_nonneg (Interaction.subordConst_pos hε).le (integral_heat_nonneg ε x measurableSet_Ioi le_rfl)
  · have hDn (x : Site) : cutKernel ε R (-x) = cutKernel ε R x := by simp only [cutKernel, heatKernel, laplaceKernel_neg]
    refine ⟨fun x => by simp only [interactionKernel, hA, hDn, neg_eq_zero], fun x hx => ?_, hs (hrow.2.2.1 R hR).2.summable⟩
    rw [Interaction.interactionKernel_eq_integral hε lam hx]
    exact mul_nonneg (Interaction.subordConst_pos hε).le (integral_heat_nonneg ε x measurableSet_Ioc Set.Ioc_subset_Ioi_self)

/-- The mean of the spin at the origin as a moment. -/
private theorem spinMoment_origin (μ : Measure Field) : spinMoment μ univ (fun _ : Fin 1 => (0 : Site)) = fieldMean μ 0 := by
  simp [spinMoment, fieldMean]

/-- The mean of the spin at the origin in a finite set is nonnegative and increases with the uniform field. -/
private theorem boxLaw_origin_mono {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ} (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {h h' : ℝ} (hh : 0 ≤ h)
    (hhh : h ≤ h') (Λ : Finset Site) :
    0 ≤ spinMoment (boxLaw g b J Λ fun _ => h) univ (fun _ : Fin 1 => (0 : Site)) ∧
    spinMoment (boxLaw g b J Λ fun _ => h) univ (fun _ : Fin 1 => (0 : Site)) ≤
      spinMoment (boxLaw g b J Λ fun _ => h') univ (fun _ : Fin 1 => (0 : Site)) := by
  have hF := isFerromagnetic_kernelMatrix hJ Λ
  by_cases h0 : (0 : Site) ∈ Λ
  · have e (c : ℝ) : spinMoment (boxLaw g b J Λ fun _ => c) univ (fun _ : Fin 1 => (0 : Site)) =
        spinMoment (ferroLaw g b (kernelMatrix J Λ) fun _ => c) univ fun _ : Fin 1 => (⟨0, h0⟩ : Λ) := by
      rw [spinMoment, FreeState.integral_boxLaw _ _ _ _ _ (by fun_prop)]
      simp only [extendZero, h0, dite_true, spinMoment, finiteLaw]
    rw [e, e]
    exact ⟨(griffithsInequalities_ferroLaw hgb.1 b hF (fun _ => hh) 1 1 _ fun _ => ⟨0, h0⟩).1,
      spinMoment_mono hgb hF hF (fun _ => hh) le_rfl (fun _ _ => le_rfl) (fun _ => hhh) _⟩
  · have e (c : ℝ) : spinMoment (boxLaw g b J Λ fun _ => c) univ (fun _ : Fin 1 => (0 : Site)) = 0 := by
      rw [spinMoment, FreeState.integral_boxLaw _ _ _ _ _ (by fun_prop)]
      simp [extendZero, h0]
    rw [e, e]
    exact ⟨le_rfl, le_rfl⟩

end Pressure

open Pressure

/-- **The pressure exists** (e.magn.pressure, line 4637), with or without cutoff, in a uniform field `h ≥ 0`. -/
theorem pressureExists : Phi44Eps.PressureExists.Stmt := by
  intro ε g lam h D hε0 hε1 hg _ hh hD
  have hJ : IsInteractionKernel (pressureKernel ε g lam D) := isInteractionKernel_of_isCutoff ⟨hε0, hε1⟩ _ hD
  obtain ⟨K, hK⟩ := exists_logPartition_le hg (-lam) hJ.2.2 h
  exact tendsto_nhds_limUnder (tendsto_box_of_superadditive (logPartition_empty hg (-lam) _ h) (logPartition_union hg (-lam) hJ hh)
    (logPartition_image_add hg (-lam) _ h) hK)

/-- **The spontaneous magnetisation exists** (line 328): `M(λ,h)` does not decrease in `h > 0`, and it is nonnegative. -/
theorem spontaneousMagnetisationExists : Phi44Eps.SpontaneousMagnetisationExists.Stmt := by
  intro ε g lam hε0 hε1 hg hlam
  have hgb : IsFerroParam g (-lam) := ⟨hg, fun h => neg_pos.2 (hlam h)⟩
  have hJ : IsInteractionKernel (interactionKernel ε lam 0) := isInteractionKernel_of_isCutoff ⟨hε0, hε1⟩ lam (Or.inl rfl)
  have hlim {h : ℝ} (hh : 0 ≤ h) := FreeState.freeState_limit hgb hJ (h := fun _ => h) (H := h) (fun _ => hh) fun _ => le_rfl
  have hconv {h : ℝ} (hh : 0 ≤ h) : Tendsto (fun Λ : Finset Site => spinMoment (boxLaw g (-lam) (interactionKernel ε lam 0) Λ fun _ => h) univ
      (fun _ : Fin 1 => (0 : Site))) atTop (𝓝 (magnetisation ε g lam 0 h)) := by
    have := (hlim hh).2.2.2 1 fun _ => 0
    rwa [spinMoment_origin] at this
  have hmono : MonotoneOn (magnetisation ε g lam 0) (Set.Ioi 0) := fun h hh h' hh' hle =>
    le_of_tendsto_of_tendsto' (hconv (le_of_lt hh)) (hconv (le_of_lt hh')) fun Λ => (boxLaw_origin_mono hgb hJ (le_of_lt hh) hle Λ).2
  refine ⟨fun h hh => (hlim hh.le).1, hmono, tendsto_nhds_limUnder ⟨_, hmono.tendsto_nhdsGT ⟨0, ?_⟩⟩⟩
  rintro _ ⟨h, hh, rfl⟩
  exact ge_of_tendsto' (hconv (le_of_lt hh)) fun Λ => (boxLaw_origin_mono hgb hJ (le_of_lt hh) le_rfl Λ).1

end Phi44Eps.Proofs
