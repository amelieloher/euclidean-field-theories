module

public import SigmaModel.Proofs.Spin.Contraction.ChartChords
public import SigmaModel.Proofs.Spin.Contraction.GraphVelocity

/-!
# Differentiating the clipped readout for SpinCentredContraction

L3456–L3459. The graph derivative is uniformly bounded by the input
motion and equals its tangent-linear term up to a quadratic normal error
on the clipping plateau.
-/

public section

namespace SigmaModel.SpinContraction

open Bg Filter
open scoped Topology RealInnerProductSpace NNReal

private theorem spinProj_add_smul {n : ℕ} (e z h : Amb n) (t : ℝ) :
    spinProj e (z + t • h) = spinProj e z + t • spinProj e h := by
  simp only [spinProj, inner_add_right, real_inner_smul_right, add_smul, smul_sub, smul_smul]
  abel

private theorem coord_readout_smooth {n : ℕ} (e : Sph n) {g σ : ℝ}
    (hσ : 0 < σ) (hg : |g| * (2 * σ ^ 20) < 1) :
    ContDiff ℝ 1 (fun z : Amb n => (spinChartPoint e g σ
      (spinChartProject e (fun j : Unit × Fin n => z j.2) ()) : Amb n)) := by
  let read (z : Amb n) := ambientChartReadout (X := Unit) g σ
    ((e : Amb n), fun j => z j.2)
  have hread : ContDiff ℝ 1 read :=
    (ambientChartReadout_smooth hσ hg).comp
      (contDiff_const.prodMk (contDiff_pi.mpr fun j => (EuclideanSpace.proj (𝕜 := ℝ) j.2).contDiff))
  have he : (fun z : Amb n => (spinChartPoint e g σ
      (spinChartProject e (fun j : Unit × Fin n => z j.2) ()) : Amb n)) =
      fun z => read z () := by
    funext z
    exact (congrFun (ambientChartReadout_agrees e hσ hg (fun j : Unit × Fin n => z j.2)) ()).symm
  rw [he]
  exact (contDiff_apply ℝ _ ()).comp hread

/-- Uniform derivative bound and tangency of the clipped chart readout. -/
theorem chart_velocity_uniform (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (e : Sph n) (g σ : ℝ), 0 < σ →
      |g| * (2 * σ ^ 20) ≤ 1 / 2 → ∀ z h : Amb n,
      let read := fun t : Amb n => (spinChartPoint e g σ
        (spinChartProject e (fun j : Unit × Fin n => t j.2) ()) : Amb n)
      let v := fderiv ℝ read z h
      HasDerivAt (fun t : ℝ => read (z + t • h)) v 0 ∧
        inner ℝ (read z) v = 0 ∧ ‖v‖ ≤ B * |g| * ‖h‖ := by
  obtain ⟨B, hB, hc⟩ := chart_chord_le (n := n)
  refine ⟨B, hB, fun e g σ hσ hg z h => ?_⟩
  intro read v
  have hd : DifferentiableAt ℝ read z :=
    (coord_readout_smooth e hσ (hg.trans_lt (by norm_num))).differentiable (by simp) z
  have ha : HasDerivAt (fun t : ℝ => z + t • h) h 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const h |>.const_add z
  have he : HasDerivAt (fun t : ℝ => read (z + t • h)) v 0 := by
    have hh := hd.hasFDerivAt
    have hz : z + (0 : ℝ) • h = z := by simp
    rw [← hz] at hh
    change HasDerivAt (read ∘ fun t : ℝ => z + t • h) v 0
    simpa only [v, hz] using hh.comp_hasDerivAt 0 ha
  refine ⟨he, ?_, ?_⟩
  · have hnorm : (fun t : ℝ => ‖read (z + t • h)‖ ^ 2) = fun _ => (1 : ℝ) := by
      funext t
      change ‖(spinChartPoint e g σ
        (spinChartProject e (fun j : Unit × Fin n => (z + t • h) j.2) ()) : Amb n)‖ ^ 2 = 1
      simp
    have H := he.norm_sq
    rw [hnorm, zero_smul, add_zero] at H
    have hh := H.deriv.symm.trans (hasDerivAt_const 0 (1 : ℝ)).deriv
    linarith only [hh]
  · let C : ℝ≥0 := ⟨B * |g|, mul_nonneg hB (abs_nonneg _)⟩
    have HL : LipschitzWith C read := LipschitzWith.of_dist_le_mul fun x y => by
      simp only [dist_eq_norm]
      exact hc e g σ hσ hg x y
    exact ((fderiv ℝ read z).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ HL) (norm_nonneg h))

/-- The precise first-order graph derivative on the plateau. -/
theorem chart_velocity_plateau {n : ℕ} (e : Sph n) {g σ : ℝ}
    (hσ : 0 < σ) (hg : |g| * (2 * σ ^ 20) ≤ 1 / 2)
    (z h : Amb n) (hz : ‖spinProj (e : Amb n) z‖ < σ ^ 20) :
    let read := fun t : Amb n => (spinChartPoint e g σ
      (spinChartProject e (fun j : Unit × Fin n => t j.2) ()) : Amb n)
    ‖fderiv ℝ read z h - g • spinProj (e : Amb n) h‖ ≤
      2 * g ^ 2 * ‖spinProj (e : Amb n) z‖ * ‖spinProj (e : Amb n) h‖ := by
  intro read
  let v := spinProj (e : Amb n) z
  let k := spinProj (e : Amb n) h
  have hR : |g| * ‖v‖ ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg g)).trans hg
    exact hz.le.trans (by nlinarith only [pow_nonneg hσ.le 20] : σ ^ 20 ≤ 2 * σ ^ 20)
  obtain ⟨hd, hb⟩ := affine_graph_deriv e v k hR
  have hloc : ∀ᶠ t : ℝ in 𝓝 0, ‖v + t • k‖ < σ ^ 20 := by
    have hc : Continuous (fun t : ℝ => ‖v + t • k‖) := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hz)
  have he : (fun t : ℝ => read (z + t • h)) =ᶠ[𝓝 0]
      fun t => √(1 - g ^ 2 * ‖v + t • k‖ ^ 2) • (e : Amb n) + g • (v + t • k) := by
    filter_upwards [hloc] with t ht
    change (spinChartPoint e g σ (spinChartProject e
      (fun j : Unit × Fin n => (z + t • h) j.2) ()) : Amb n) = _
    rw [chartPoint_eq_clipped_graph e hσ (hg.trans_lt (by norm_num))]
    have hp : ((spinChartProject e (fun j : Unit × Fin n => (z + t • h) j.2) () :
      SpinTangent e) : Amb n) = v + t • k := spinProj_add_smul _ _ _ _
    have hclip : spinChartClip σ (spinChartProject e
        (fun j : Unit × Fin n => (z + t • h) j.2) ()) =
        spinChartProject e (fun j : Unit × Fin n => (z + t • h) j.2) () := by
      apply radialClip_eq_self (pow_pos hσ 20)
      change ‖((spinChartProject e (fun j : Unit × Fin n => (z + t • h) j.2) () :
        SpinTangent e) : Amb n)‖ ≤ σ ^ 20
      rw [hp]
      exact ht.le
    rw [hclip, spinGraphChart]
    let u := spinChartProject e (fun j : Unit × Fin n => (z + t • h) j.2) ()
    change Real.sqrt (1 - ‖g • (u : Amb n)‖ ^ 2) • (e : Amb n) + g • (u : Amb n) = _
    change (u : Amb n) = v + t • k at hp
    rw [hp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hder := hd.congr_of_eventuallyEq he
  have ha : HasDerivAt (fun t : ℝ => z + t • h) h 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const h |>.const_add z
  have hdiff := (coord_readout_smooth e hσ (hg.trans_lt (by norm_num))).differentiable (by simp) z
  have hh := hdiff.hasFDerivAt
  have hz' : z + (0 : ℝ) • h = z := by simp
  rw [← hz'] at hh
  have H := hh.comp_hasDerivAt 0 ha
  rw [hz'] at H
  rw [H.unique hder]
  exact hb

end SigmaModel.SpinContraction
