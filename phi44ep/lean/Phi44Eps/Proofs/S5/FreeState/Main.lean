module

public import Phi44Eps.Statements.Foundations.P1a.FreeStates
public import Phi44Eps.Statements.S5.FreeStateStatements
import Phi44Eps.Proofs.Foundations.Convergence.Targets
import Phi44Eps.Proofs.Foundations.Convergence.Uniqueness
import Phi44Eps.Proofs.S5.FreeState.Bounds
import Phi44Eps.Proofs.S5.FreeState.Determined
import Phi44Eps.Proofs.S5.FreeState.Volume
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# The free state exists

Paper `paper/phi44eps.tex`, line 983. The moments of the free laws in finite sets increase with the set (`Volume`) and are bounded (`Bounds`), so they converge along the
directed set of all finite sets. By `localLimitExists` the laws converge, locally with all exponential moments and weakly. The boxes `[-n,n]³` exhaust `ℤ³`, so the
weak limit is `freeState`. All this holds in every bounded field `h ≥ 0`.

* `freeState_limit`: the convergence, for a bounded field `h ≥ 0`.
* `freeStateExistence`, `freeStateLimit`: the targets.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

/-- The boxes `[-n,n]³` exhaust `ℤ³`. -/
theorem FreeState.tendsto_box : Tendsto box atTop atTop := by
  refine tendsto_atTop_finset_of_monotone (fun n n' hn => Fintype.piFinset_subset _ _ fun _ => Finset.Icc_subset_Icc (by omega) (by omega)) fun x => ?_
  refine ⟨∑ k, (x k).natAbs, Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 ?_⟩
  have := Finset.single_le_sum (f := fun k => (x k).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  omega

private theorem integral_mono_of_abs_le_exp {μ : Measure Field} {F G : Field → ℝ} {C : ℝ} (h : ∀ φ, |F φ| ≤ C * G φ) (hG : Integrable G μ) :
    ∫ φ, F φ ∂μ ≤ ∫ φ, C * G φ ∂μ :=
  (Real.le_norm_self _).trans (norm_integral_le_of_norm_le (hG.const_mul C) (ae_of_all _ fun φ => (Real.norm_eq_abs _).trans_le (h φ)))

/-- In a bounded field `h ≥ 0` the free state exists, has exponential moments, and is the limit of the free laws along all finite sets; the moments increase to its
moments. -/
theorem FreeState.freeState_limit {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ} (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {h : Field} {H : ℝ}
    (hh : ∀ x, 0 ≤ h x) (hH : ∀ x, h x ≤ H) :
    FreeStateExists g b J h ∧ HasExpMoments (freeState g b J h) ∧
    ConvergesLocally (fun Λ : Finset Site => boxLaw g b J Λ h) atTop (freeState g b J h) ∧
    ∀ (m : ℕ) (x : Fin m → Site), Tendsto (fun Λ : Finset Site => spinMoment (boxLaw g b J Λ h) univ x) atTop (𝓝 (spinMoment (freeState g b J h) univ x)) := by
  have hH' : ∀ x, |h x| ≤ H := fun x => (abs_of_nonneg (hh x)).trans_le (hH x)
  have hmono {m : ℕ} (x : Fin m → Site) := FreeState.monotone_spinMoment_boxLaw hgb hJ hh x
  have hconv (m : ℕ) (x : Fin m → Site) : ∃ a : ℝ, Tendsto (fun Λ : Finset Site => spinMoment (boxLaw g b J Λ h) univ x) atTop (𝓝 a) := by
    obtain ⟨s, C, hC⟩ := Convergence.monomial_expBound x
    obtain ⟨K, hK⟩ := FreeState.exists_expBound_boxLaw hgb hJ hH' s C
    have hC0 : 0 ≤ C := by
      by_contra! hneg
      exact absurd ((abs_nonneg _).trans (hC 0)) (not_le.2 (mul_neg_of_neg_of_pos hneg (Real.exp_pos _)))
    refine ⟨_, tendsto_atTop_ciSup (hmono x) ⟨C * K, ?_⟩⟩
    rintro _ ⟨Λ, rfl⟩
    calc spinMoment (boxLaw g b J Λ h) univ x ≤ ∫ φ, C * Real.exp (C * ∑ y ∈ s, |φ y|) ∂boxLaw g b J Λ h :=
          integral_mono_of_abs_le_exp hC (hK Λ).1
      _ ≤ C * K := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hK Λ).2 hC0
  obtain ⟨ν, hν, hloc, hweak⟩ := localLimitExists (Finset Site) atTop (fun Λ => boxLaw g b J Λ h) (FreeState.hasUniformExpMoments_boxLaw hgb hJ hH' _) hconv
  have hPν := hν.1
  have hfree : freeState g b J h = ν :=
    freeState_eq_of_tendsto (ν := ⟨ν, inferInstance⟩)
      (FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun F => (hweak F).comp FreeState.tendsto_box)
  rw [FreeStateExists, hfree]
  refine ⟨⟨hν.1, fun s F hF hb => ?_⟩, hν, hloc, fun m x => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hloc s F hF hb
    exact ⟨h1, FreeState.tendsto_box.eventually h2, h3.comp FreeState.tendsto_box⟩
  · classical
    have hx (i : Fin m) : x i ∈ univ.image x := mem_image_of_mem x (mem_univ i)
    have h1 := hloc (univ.image x) (fun z => ∏ i, z ⟨x i, hx i⟩) (by fun_prop) ?_
    · exact h1.2.2
    · obtain ⟨s, C, hC⟩ := Convergence.monomial_expBound (X := (univ.image x : Finset Site)) fun i => ⟨x i, hx i⟩
      have hC0 : 0 ≤ C := by
        by_contra! hneg
        exact absurd ((abs_nonneg _).trans (hC 0)) (not_le.2 (mul_neg_of_neg_of_pos hneg (Real.exp_pos _)))
      refine ⟨C, fun z => (hC z).trans ?_⟩
      gcongr
      exact subset_univ s

/-- **The free state exists** in every uniform field `h ≥ 0` (lines 164, 983, 4637). -/
theorem freeStateExistence : Phi44Eps.FreeStateExistence.Stmt := fun _ _ _ hg hb hJ hJ0 hJs _ hh =>
  (FreeState.freeState_limit ⟨hg, hb⟩ ⟨hJ, hJ0, hJs⟩ (fun _ => hh) fun _ => le_rfl).1

/-- **The free state** (line 983): convergence along all finite sets, monotonicity in the volume, and determination by the moments. -/
theorem freeStateLimit : Phi44Eps.FreeStateLimit.Stmt := fun g b J hgb hJ => by
  obtain ⟨h1, h2, h3, h4⟩ := FreeState.freeState_limit hgb hJ (h := 0) (H := 0) (fun _ => le_rfl) fun _ => le_rfl
  refine ⟨h1, h2, h3, fun m x => ?_, fun ν hν hm => ?_⟩
  · have hmono := FreeState.monotone_spinMoment_boxLaw hgb hJ (h := 0) (fun _ => le_rfl) x
    exact ⟨hmono, fun Λ => hmono.ge_of_tendsto (h4 m x) Λ⟩
  · exact lawDeterminedByMoments Site ν _ (FreeState.hasExpMoments_of_spinMoment_eq h2 hν hm) h2 fun m x => (hm m x).2

end Phi44Eps.Proofs
