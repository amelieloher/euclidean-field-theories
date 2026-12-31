module

public import SigmaModel.Proofs.Spin.Contraction.ReadoutVelocity
public import SigmaModel.Proofs.Spin.Output.Readout
public import SigmaModel.Proofs.Spin.Contraction.SiteDerivative
public import SigmaModel.Proofs.Lift.FlatScore.ParentGeometry
public import SigmaModel.Defs.Spin.Divergence

/-!
# Site derivative envelopes for the chart source

L3312, L3356 and L3360. A source supported on a lifted window
retains its individual site derivative bounds in the auxiliary chart.
-/

public section

open scoped ENNReal RealInnerProductSpace

namespace SigmaModel.SpinDivergence

open Bg LiftFlatScore

private theorem readout_site_direction {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (e : Sph n) (g σ : ℝ) (x : X) (z v : X × Fin n → ℝ)
    (hσ : 0 < σ) (hg : |g| * (2 * σ ^ 20) ≤ 1 / 2) :
    let read := fun t : Amb n => (spinChartPoint e g σ
      (spinChartProject e (fun j : Unit × Fin n => t j.2) ()) : Amb n)
    fderiv ℝ (fun w => (spinChartReadAmbient e g σ w x : Amb n)) z v =
      fderiv ℝ read (siteVector x z) (siteVector x v) := by
  intro read
  have hread : (fun w => (spinChartReadAmbient e g σ w x : Amb n)) =
      read ∘ siteVector x := by
    funext w
    have he : (fun j : Fin n => w (x,j)) = fun j => siteVector x w j :=
      funext fun j => (siteVector_apply x w j).symm
    simp only [read, Function.comp_apply, spinChartReadAmbient, spinChartProject, he]
  have hd : DifferentiableAt ℝ read (siteVector x z) := by
    let L : Amb n →L[ℝ] (Unit × Fin n → ℝ) :=
      ContinuousLinearMap.pi fun j => EuclideanSpace.proj j.2
    have hs := SpinContraction.ambientChartReadout_smooth (X := Unit) (n := n) hσ
      (hg.trans_lt (by norm_num))
    have H : ContDiff ℝ 1 (fun t : Amb n =>
        SpinContraction.ambientChartReadout g σ ((e : Amb n), L t) ()) :=
      (contDiff_apply ℝ _ ()).comp (hs.comp (contDiff_const.prodMk L.contDiff))
    apply (H.differentiable (by norm_num) _).congr_of_eventuallyEq
    filter_upwards with t
    exact (congrFun (SpinContraction.ambientChartReadout_agrees e hσ
      (hg.trans_lt (by norm_num)) (L t)) ()).symm
  rw [hread, fderiv_comp _ hd (siteVector x).differentiableAt, (siteVector x).fderiv]
  rfl

/-- The differential at a site depends only on the velocity at that site,
with one factor of the noise scale. -/
theorem chart_site_derivative_bound (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ {X : Type} [Fintype X] [DecidableEq X] (e : Sph n) (g σ : ℝ),
      0 < σ → |g| * (2 * σ ^ 20) ≤ 1 / 2 →
      ∀ (z v : X × Fin n → ℝ) (x : X),
      let q := spinChartReadAmbient e g σ z
      let d := fderiv ℝ (fun w => (spinChartReadAmbient e g σ w x : Amb n)) z v
      inner ℝ (q x : Amb n) d = 0 ∧ ‖d‖ ≤ B * |g| * ‖siteVector x v‖ := by
  obtain ⟨B, hB, h⟩ := SpinContraction.chart_velocity_uniform n
  refine ⟨B, hB, ?_⟩
  intro X _ _ e g σ hσ hg z v x q d
  obtain ⟨_, ht, hb⟩ := h e g σ hσ hg (siteVector x z) (siteVector x v)
  have he : (q x : Amb n) = (spinChartPoint e g σ
      (spinChartProject e (fun j : Unit × Fin n => siteVector x z j.2) ()) : Amb n) := by
    have he : (fun j : Fin n => z (x,j)) = fun j => siteVector x z j :=
      funext fun j => (siteVector_apply x z j).symm
    simp only [q, spinChartReadAmbient, spinChartProject, he]
  rw [show d = _ from readout_site_direction e g σ x z v hσ hg, he]
  exact ⟨ht,hb⟩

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
theorem source_derivative_envelope {X S : Type} [Fintype X] [DecidableEq X]
    [Fintype S] [DecidableEq S] {n : ℕ}
    (e : Sph n) (g σ : ℝ) (hg : 0 ≤ g) (hσ : 0 < σ) (hsmall : g * (2 * σ ^ 20) ≤ 1 / 2)
    (ι : S → X) (f : (S → Amb n) → ℝ) (hf : SpinCOne f) (m : S → ℝ)
    (hm : ∀ y, 0 ≤ m y) (hsite : ∀ q : Config S n, ∀ y,
      spinSiteDeriv f q y ≤ ENNReal.ofReal (m y))
    (B : ℝ) (hB : 0 ≤ B)
    (hv : ∀ (z v : X × Fin n → ℝ) (x : X),
      let q := spinChartReadAmbient e g σ z
      let d := fderiv ℝ (fun w => (spinChartReadAmbient e g σ w x : Amb n)) z v
      inner ℝ (q x : Amb n) d = 0 ∧ ‖d‖ ≤ B * |g| * ‖siteVector x v‖) :
    let F := fun z => f (fun y => (spinChartReadAmbient e g σ z (ι y) : Amb n))
    ContDiff ℝ 1 F ∧ ∀ z i, |coordDeriv i F z| ≤
      B * g * ∑ y ∈ Finset.univ.filter (fun y => ι y = i.1), m y := by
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
  have he : (∑ y, ENNReal.ofReal (if ι y = i.1 then B*g else 0) * ENNReal.ofReal (m y)) =
      ENNReal.ofReal (B*g * ∑ y ∈ Finset.univ.filter (fun y => ι y = i.1), m y) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hB hg), ENNReal.ofReal_sum_of_nonneg (fun y _ => hm y),
      Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : ι y = i.1 <;> simp [hy]
  rw [he] at H'
  change |fderiv ℝ (f ∘ R) z v| ≤ _
  rw [fderiv_comp z hd (hR.differentiable (by norm_num) z), ContinuousLinearMap.comp_apply]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hB hg)
    (Finset.sum_nonneg fun y _ => hm y))).mp
  exact H'

end SigmaModel.SpinDivergence
