module

public import SigmaModel.Defs.Spin.Harmonic
public import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Site derivatives under restriction

L3704–L3715. A lifted test is differentiated by summing over the
labels in the fibre of the torus projection.
-/

public section

namespace SigmaModel.SpinCovarianceProof

open scoped ENNReal

/-- A finite coordinate readout preserves the site differential bound with
the site weights summed over each label fibre. -/
theorem siteDeriv_readout_le {S G E : Type} [Fintype S] [Fintype G]
    [DecidableEq S] [DecidableEq G] [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (ι : S → G) (F : (S → Amb n) → E) (q : Config G n)
    (hF : DifferentiableAt ℝ F (Bg.ambientConfig (q ∘ ι)))
    (w : S → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hb : ∀ s, spinSiteDeriv F (q ∘ ι) s ≤ ENNReal.ofReal (w s))
    (y : G) :
    spinSiteDeriv (fun v : G → Amb n => F (v ∘ ι)) q y ≤
      ENNReal.ofReal (∑ s ∈ Finset.univ.filter (fun s => ι s = y), w s) := by
  let R : (G → Amb n) →L[ℝ] (S → Amb n) :=
    ContinuousLinearMap.pi fun s => ContinuousLinearMap.proj (ι s)
  have hR (v : G → Amb n) : R v = v ∘ ι := rfl
  have hcomp : fderiv ℝ (fun v : G → Amb n => F (v ∘ ι)) (Bg.ambientConfig q) =
      (fderiv ℝ F (Bg.ambientConfig (q ∘ ι))).comp R := by
    have hF' : DifferentiableAt ℝ F (R (Bg.ambientConfig q)) := hF
    exact (hF'.hasFDerivAt.comp _ R.hasFDerivAt).fderiv
  refine iSup_le fun v => iSup_le fun hv => iSup_le fun ht => ?_
  rw [hcomp, ContinuousLinearMap.comp_apply]
  have hsum : R (Pi.single y v) =
      ∑ s ∈ Finset.univ.filter (fun s => ι s = y), Pi.single s v := by
    funext s
    change (Pi.single (M := fun _ : G => Amb n) y v) (ι s) = _
    rw [Finset.sum_apply]
    by_cases hs : ι s = y
    · rw [hs, Pi.single_eq_same]
      rw [Finset.sum_eq_single s]
      · simp
      · intro t _ hts
        simp [Pi.single_eq_of_ne hts.symm]
      · simp [hs]
    · rw [Pi.single_eq_of_ne hs]
      symm
      apply Finset.sum_eq_zero
      intro t ht'
      have htne : s ≠ t := by
        intro hst
        exact hs (hst ▸ (Finset.mem_filter.mp ht').2)
      simp [Pi.single_eq_of_ne htne]
  rw [hsum, map_sum]
  refine ENNReal.ofReal_le_ofReal ((norm_sum_le _ _).trans ?_)
  apply Finset.sum_le_sum
  intro s hs
  have hs' := (Finset.mem_filter.mp hs).2
  have htan : inner ℝ ((q ∘ ι) s : Amb n) v = 0 := by simpa [hs'] using ht
  have h := (le_iSup_of_le v (le_iSup_of_le hv (le_iSup_of_le htan le_rfl))).trans (hb s)
  exact (ENNReal.ofReal_le_ofReal_iff (hw s)).1 h

end SigmaModel.SpinCovarianceProof
