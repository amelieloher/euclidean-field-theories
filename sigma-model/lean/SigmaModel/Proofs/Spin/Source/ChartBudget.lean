module

public import SigmaModel.Proofs.Spin.Source.ChartMoments

/-!
# Uniform readout budget
L3483–L3489 and L3500. Subtract the constant harmonic, and estimate
both the value and its fixed-pole direction with the same series budget.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory

/-- First absolute moments and the errors after the leading one or two degrees. -/
structure ScalarReadoutBudget {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f df u du T dT : Ω → ℝ) (g M C : ℝ) (r : ℕ) : Prop where
  fInt : Integrable f μ
  dfInt : Integrable df μ
  uInt : Integrable u μ
  duInt : Integrable du μ
  TInt : Integrable T μ
  dTInt : Integrable dT μ
  fMoment : (∫ z, |f z| ∂μ) ≤ C * g ^ r * M ^ 4
  dfMoment : (∫ z, |df z| ∂μ) ≤ C * g ^ r * M ^ 4
  fHigher : (∫ z, |f z - u z| ∂μ) ≤ C * g ^ (r + 1) * M ^ 4
  dfHigher : (∫ z, |df z - du z| ∂μ) ≤ C * g ^ (r + 1) * M ^ 4
  fBase : (∫ z, |f z - T z| ∂μ) ≤ C * g ^ (r + 2) * M ^ 4
  dfBase : (∫ z, |df z - dT z| ∂μ) ≤ C * g ^ (r + 2) * M ^ 4

/-- Assemble the scalar readout budgets from the polynomial moments and the
integrated error. -/
theorem chart_budget_of_series {X : Type} [Fintype X] {n l : ℕ}
    {e : Sph n} {σ : ℝ} {p : X → ℝ} {L : Tensor n l →L[ℝ] ℝ}
    (J : ScalarChartJet e σ p L) (μ : Measure (X × Fin n → ℝ))
    (g M C : ℝ) (hM : 1 ≤ M) (hC : 0 ≤ C) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hp : ∑ x, p x = 1) (hσ : 0 < σ)
    (r : Fin 5) (hr : r = 1 ∨ r = 2)
    (hodd : r = 2 → spinWickEval (J.scalar 1) = 0 ∧ spinWickEval (J.scalar 3) = 0)
    (F : (X × Fin n → ℝ) → ℝ) (hF : ContDiff ℝ 1 F) (h : X × Fin n → ℝ)
    (HU : ScalarSeriesBudget μ (fun m => spinWickEval (J.scalar m)) M C)
    (HdU : ScalarSeriesBudget μ (fun m z => fderiv ℝ (spinWickEval (J.scalar m)) z h) M C)
    (R : (X × Fin n → ℝ) → ℝ)
    (hR : R = fun z => F z - ∑ m : Fin 5, g ^ m.val * spinWickEval (J.scalar m) z)
    (hI : Integrable (fun z => |R z| + |fderiv ℝ R z h|) μ)
    (hRm : (∫ z, |R z| + |fderiv ℝ R z h| ∂μ) ≤ C * g ^ 4) :
    let f := fun z => F z - L (harmonic l (e : Amb n))
    let df := fun z => fderiv ℝ F z h
    let u := fun z => g ^ r.val * spinWickEval (J.scalar r) z
    let du := fun z => g ^ r.val * fderiv ℝ (spinWickEval (J.scalar r)) z h
    let T := fun z => g * spinWickEval (J.scalar 1) z + g ^ 2 * spinWickEval (J.scalar 2) z
    let dT := fun z => g * fderiv ℝ (spinWickEval (J.scalar 1)) z h +
      g ^ 2 * fderiv ℝ (spinWickEval (J.scalar 2)) z h
    ScalarReadoutBudget μ f df u du T dT g M (6 * C) r.val := by
  intro f df u du T dT
  let U (m : Fin 5) := spinWickEval (J.scalar m)
  let dU (m : Fin 5) := fun z => fderiv ℝ (spinWickEval (J.scalar m)) z h
  let dR := fun z => fderiv ℝ R z h
  have hS : ContDiff ℝ 1 (fun z => ∑ m : Fin 5, g ^ m.val * U m z) := ContDiff.sum fun m _ =>
    contDiff_const.mul ((scalar_wick_smooth (J.scalar m)).of_le (by norm_num))
  have hRs : ContDiff ℝ 1 R := hR.symm ▸ hF.sub hS
  have hRd : Continuous dR := (hRs.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hRi : Integrable R μ := hI.mono' hRs.continuous.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; linarith [abs_nonneg (dR z)])
  have hdRi : Integrable dR μ := hI.mono' hRd.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; linarith [abs_nonneg (R z)])
  have hRmom : (∫ z, |R z| ∂μ) ≤ C * g ^ 4 :=
    (integral_mono hRi.abs hI fun z => by linarith [abs_nonneg (dR z)]).trans hRm
  have hdRmom : (∫ z, |dR z| ∂μ) ≤ C * g ^ 4 :=
    (integral_mono hdRi.abs hI fun z => by linarith [abs_nonneg (R z)]).trans hRm
  have hU₀ : U 0 = fun _ => L (harmonic l (e : Amb n)) := funext (J.zero hσ hp)
  have hdU₀ : dU 0 = 0 := by
    funext z
    change fderiv ℝ (U 0) z h = 0
    rw [hU₀]
    simp
  have hf : f = fun z => (∑ m ∈ Finset.univ.erase 0, g ^ m.val * U m z) + R z := by
    funext z
    have hs := Finset.sum_erase_add (s := Finset.univ)
      (f := fun m : Fin 5 => g ^ m.val * U m z) (Finset.mem_univ 0)
    rw [hR]
    change F z - L (harmonic l (e : Amb n)) =
      (∑ m ∈ Finset.univ.erase 0, g ^ m.val * U m z) +
        (F z - ∑ m : Fin 5, g ^ m.val * U m z)
    rw [← hs, hU₀]
    simp
    ring
  have hdf : df = fun z => (∑ m ∈ Finset.univ.erase 0, g ^ m.val * dU m z) + dR z := by
    funext z
    have hs := Finset.sum_erase_add (s := Finset.univ)
      (f := fun m : Fin 5 => g ^ m.val * dU m z) (Finset.mem_univ 0)
    change fderiv ℝ F z h = _ + fderiv ℝ R z h
    rw [hR]
    change _ = _ + fderiv ℝ (F - fun z => ∑ m : Fin 5,
      g ^ m.val * spinWickEval (J.scalar m) z) z h
    rw [fderiv_sub (hF.differentiable one_ne_zero z) (hS.differentiable one_ne_zero z),
      sub_apply, scalar_taylor_direction J.scalar Finset.univ g z h]
    change _ = _ + (_ - ∑ m : Fin 5, g ^ m.val * dU m z)
    rw [← hs, hdU₀]
    simp
  have hdodd (hr : r = 2) : dU 1 = 0 ∧ dU 3 = 0 := by
    obtain ⟨h1, h3⟩ := hodd hr
    constructor <;> funext z
    · change fderiv ℝ (spinWickEval (J.scalar 1)) z h = 0
      rw [h1]
      simp
    · change fderiv ℝ (spinWickEval (J.scalar 3)) z h = 0
      rw [h3]
      simp
  have V := scalar_series_errors μ U R M C g hM hC hg hg' HU hRi hRmom r hr hodd
  have D := scalar_series_errors μ dU dR M C g hM hC hg hg' HdU hdRi hdRmom r hr hdodd
  rw [← hf] at V
  rw [← hdf] at D
  exact ⟨V.1, D.1, V.2.1, D.2.1, V.2.2.1, D.2.2.1, V.2.2.2.1, D.2.2.2.1,
    V.2.2.2.2.1, D.2.2.2.2.1, V.2.2.2.2.2, D.2.2.2.2.2⟩

end SigmaModel.SpinSource
