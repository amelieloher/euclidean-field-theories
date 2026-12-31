module

public import SigmaModel.Proofs.Spin.Divergence.SourceDerivative
public import SigmaModel.Proofs.Spin.Grouped.Derivative

/-!
# Site derivatives of restricted tests (L3572–L3575)

The pullback estimate also permits a derivative budget depending on the
configuration, as required for the affine envelope of the projected source.
-/

public section

namespace SigmaModel.SpinErrorFieldsBounds

open Bg SpinDivergence SpinContraction LiftFlatScore
open scoped ENNReal RealInnerProductSpace

theorem restrict_cOne {S G E : Type} [Fintype S] [Fintype G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (ι : S → G) (f : (S → Amb n) → E) (hf : SpinCOne f) :
    SpinCOne (fun v : G → Amb n => f (fun y => v (ι y))) := by
  obtain ⟨U,hU,hF,hmem⟩ := hf
  let L : (G → Amb n) →L[ℝ] (S → Amb n) :=
    ContinuousLinearMap.pi fun y => ContinuousLinearMap.proj (ι y)
  refine ⟨L ⁻¹' U, hU.preimage L.continuous, ?_, fun q => hmem (fun y => q (ι y))⟩
  exact hF.comp L.contDiff.contDiffOn (fun _ h => h)

/-- Pulling back through a finite site map adds the bounds over each fibre. -/
theorem siteDeriv_restrict_le {S G E : Type} [Fintype S] [Fintype G]
    [DecidableEq S] [DecidableEq G] [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (ι : S → G) (f : (S → Amb n) → E) (hf : SpinCOne f)
    (q : Config G n) (x : G) (m : S → ℝ)
    (hm : ∀ y, 0 ≤ m y) (hd : ∀ y, spinSiteDeriv f (fun y => q (ι y)) y ≤
      ENNReal.ofReal (m y)) :
    spinSiteDeriv (fun v : G → Amb n => f (fun y => v (ι y))) q x ≤
      ENNReal.ofReal (∑ y ∈ Finset.univ.filter (fun y => ι y = x), m y) := by
  let L : (G → Amb n) →L[ℝ] (S → Amb n) :=
    ContinuousLinearMap.pi fun y => ContinuousLinearMap.proj (ι y)
  let Q : Config S n := fun y => q (ι y)
  have hF := SpinGrouped.cOne_diff hf Q
  unfold spinSiteDeriv
  refine iSup_le fun v => iSup_le fun hv => iSup_le fun ht => ?_
  change ENNReal.ofReal ‖fderiv ℝ (f ∘ L) (ambientConfig q) (Pi.single x v)‖ ≤ _
  rw [fderiv_comp (ambientConfig q) hF L.differentiableAt, L.fderiv, ContinuousLinearMap.comp_apply]
  change ENNReal.ofReal ‖fderiv ℝ f (ambientConfig Q) (L (Pi.single x v))‖ ≤ _
  have he (y : S) : L (Pi.single x v) y = if ι y = x then v else 0 := by
    simp [L, Pi.single_apply]
  have hb (y : S) : ‖L (Pi.single x v) y‖ ≤ if ι y = x then 1 else 0 := by
    rw [he]
    split <;> simp_all
  have hT (y : S) : inner ℝ (Q y : Amb n) (L (Pi.single x v) y) = 0 := by
    rw [he]
    split <;> simp_all [Q]
  refine (differential_le_weighted_sites f Q _ hT _ hb).trans ?_
  refine (Finset.sum_le_sum fun y _ => mul_le_mul_right (hd y) _).trans_eq ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => hm y), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : ι y = x <;> simp [hy]

private theorem siteVector_single_norm {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (x : X) (i : X × Fin n) :
    ‖siteVector x (Pi.single i (1 : ℝ))‖ ≤ if x = i.1 then 1 else 0 := by
  obtain ⟨y,k⟩ := i
  by_cases hx : x = y
  · subst y
    have he : siteVector x (Pi.single (x,k) (1 : ℝ)) =
        (EuclideanSpace.single k 1 : Amb n) := by
      ext j
      simp [siteVector_apply, Pi.single_apply]
    rw [he, ite_eq_left rfl]
    simp
  · have he : siteVector x (Pi.single (y,k) (1 : ℝ)) = (0 : Amb n) := by
      ext j
      simp [siteVector_apply, hx]
    simp [hx, he]

/-- Pulling a C¹ test back through the chart retains its C¹ regularity
and bounds the coordinate derivative by the sum of site bounds with that label. -/
theorem variable_source_derivative {X S : Type} [Fintype X] [DecidableEq X]
    [Fintype S] [DecidableEq S] {n : ℕ}
    (e : Sph n) (g σ : ℝ) (hg : 0 ≤ g) (hσ : 0 < σ) (hsmall : g * (2 * σ ^ 20) ≤ 1 / 2)
    (ι : S → X) (f : (S → Amb n) → ℝ) (hf : SpinCOne f) (m : Config S n → S → ℝ)
    (hm : ∀ q y, 0 ≤ m q y) (hsite : ∀ q : Config S n, ∀ y,
      spinSiteDeriv f q y ≤ ENNReal.ofReal (m q y))
    (B : ℝ) (hB : 0 ≤ B)
    (hv : ∀ (z v : X × Fin n → ℝ) (x : X),
      let q := spinChartReadAmbient e g σ z
      let d := fderiv ℝ (fun w => (spinChartReadAmbient e g σ w x : Amb n)) z v
      inner ℝ (q x : Amb n) d = 0 ∧ ‖d‖ ≤ B * |g| * ‖siteVector x v‖) :
    let F := fun z => f (fun y => (spinChartReadAmbient e g σ z (ι y) : Amb n))
    ContDiff ℝ 1 F ∧ ∀ z i, |coordDeriv i F z| ≤
      B * g * ∑ y ∈ Finset.univ.filter (fun y => ι y = i.1),
        m (fun y => spinChartReadAmbient e g σ z (ι y)) y := by
  intro F
  obtain ⟨U, hU, hdf, hmem⟩ := hf
  let Q := fun z : X × Fin n → ℝ => fun y : S => spinChartReadAmbient e g σ z (ι y)
  let R := fun z => Bg.ambientConfig (Q z)
  have hR : ContDiff ℝ 1 R := by
    apply contDiff_pi.mpr
    intro y
    exact ((contDiff_pi.mp (SpinOutput.chart_readout_smooth (X := X) e hg hσ
      (hsmall.trans_lt (by norm_num)))) (ι y)).of_le (by simp)
  have hF : ContDiff ℝ 1 F :=
    contDiffOn_univ.mp (hdf.comp hR.contDiffOn (fun z _ => hmem (Q z)))
  refine ⟨hF, fun z i => ?_⟩
  let v : X × Fin n → ℝ := Pi.single i (1 : ℝ)
  let w := fderiv ℝ R z v
  have hd : DifferentiableAt ℝ f (R z) :=
    (hdf.differentiableOn (by norm_num) _ (hmem (Q z))).differentiableAt
      (hU.mem_nhds (hmem (Q z)))
  have hcoord (y : S) : w y = fderiv ℝ
      (fun z => (spinChartReadAmbient e g σ z (ι y) : Amb n)) z v := by
    have h := (ContinuousLinearMap.proj y : (S → Amb n) →L[ℝ] Amb n).hasFDerivAt.comp z
      (hR.differentiable (by norm_num) z).hasFDerivAt
    exact congrArg (fun L : (X × Fin n → ℝ) →L[ℝ] Amb n => L v) h.fderiv.symm
  have ht (y : S) : inner ℝ (Q z y : Amb n) (w y) = 0 := by
    rw [hcoord]
    exact (hv z v (ι y)).1
  have hb (y : S) : ‖w y‖ ≤ if ι y = i.1 then B * g else 0 := by
    rw [hcoord]
    refine ((hv z v (ι y)).2.trans ?_)
    rw [abs_of_nonneg hg]
    split
    all_goals
      rename_i hy
      have h := siteVector_single_norm (n := n) (ι y) i
      simp only [hy, ite_true, ite_false] at h
      dsimp [v]
      simpa only [hy, mul_one, mul_zero] using mul_le_mul_of_nonneg_left h (mul_nonneg hB hg)
  have H := SpinContraction.differential_le_weighted_sites f (Q z) w ht _ hb
  have H' := H.trans (Finset.sum_le_sum fun y _ =>
    mul_le_mul' le_rfl (hsite (Q z) y))
  have he : (∑ y, ENNReal.ofReal (if ι y = i.1 then B*g else 0) * ENNReal.ofReal (m (Q z) y)) =
      ENNReal.ofReal (B*g * ∑ y ∈ Finset.univ.filter (fun y => ι y = i.1), m (Q z) y) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hB hg), ENNReal.ofReal_sum_of_nonneg (fun y _ => hm (Q z) y),
      Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : ι y = i.1 <;> simp [hy]
  rw [he] at H'
  change |fderiv ℝ (f ∘ R) z v| ≤ _
  rw [fderiv_comp z hd (hR.differentiable (by norm_num) z), ContinuousLinearMap.comp_apply]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hB hg)
    (Finset.sum_nonneg fun y _ => hm (Q z) y))).mp
  exact H'

end SigmaModel.SpinErrorFieldsBounds
