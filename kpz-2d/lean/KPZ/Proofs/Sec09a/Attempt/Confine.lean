module

public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec08.SampledPath.Tilt
import KPZ.Proofs.Foundations.Measurability.Mass
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The confinement and heat-kernel losses in the proof of Lemma 9.14.
The argument uses the sampled path's probability kernel and the exact
relation between its probability of staying in the disk and restricted mass. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Attempt

private theorem square_distance {c x y : Plane} {R : ℝ}
    (hx : x ∈ closedSquare c (R / 16)) (hy : y ∈ closedSquare c (R / 16)) :
    ‖y - x‖ ^ 2 ≤ 2 * (R / 16) ^ 2 := by
  have hc (j : Fin 2) : |y j - x j| ≤ R / 16 := by
    calc |y j - x j| = |(y j - c j) + -(x j - c j)| := by congr 1; ring
      _ ≤ |y j - c j| + |-(x j - c j)| := abs_add_le _ _
      _ ≤ R / 16 := by rw [abs_neg]; linarith only [hx j, hy j]
  have hs (j : Fin 2) : (y j - x j) ^ 2 ≤ (R / 16) ^ 2 :=
    sq_le_sq' (neg_le_of_abs_le (hc j)) (le_of_abs_le (hc j))
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  exact add_le_add (hs 0) (hs 1) |>.trans_eq (by ring)

private theorem free_loss {s b : ℝ} (hs : 0 < s) (hb : 0 < b) {c x y : Plane}
    (hx : x ∈ closedSquare c (Real.sqrt (s * b) / 16))
    (hy : y ∈ closedSquare c (Real.sqrt (s * b) / 16)) :
    -Real.log (2 * Real.pi) - Real.log s - b / 256 ≤ Real.log (heatKernel s (y - x)) := by
  have h := square_distance hx hy
  have hsq := Real.sq_sqrt (mul_nonneg hs.le hb.le)
  have he : ‖y - x‖ ^ 2 / (2 * s) ≤ b / 256 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [h, hsq]
  have hp : 0 < 2 * Real.pi := by positivity
  unfold heatKernel
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_inv, Real.log_exp,
    Real.log_mul hp.ne' hs.ne']
  rw [neg_div]
  linarith only [he]

private theorem ratio_eq {Ω : Type} [MeasurableSpace Ω] {η : Mollifier} {d v s : ℝ}
    {ξ : NoiseSpace ⊤ → Ω → ℝ} {x y : Plane} {U : Set Plane}
    {ω : Ω} {K : Kernel Ω Path}
    (hK : K ω = (bridge 0 s x y).withDensity (fun X =>
      ENNReal.ofReal (Real.exp (-twoEndedHeight η d v ξ 0 s x y ω)) *
      ENNReal.ofReal (weight η d v ξ (Icc 1 (s - 1) ∩ Icc 0 s) X ω)))
    (hW : Measurable fun X : Path =>
      ENNReal.ofReal (weight η d v ξ (Icc 1 (s - 1) ∩ Icc 0 s) X ω))
    (hE : MeasurableSet {X : Path | ∀ r ∈ Icc 1 (s - 1) ∩ Icc 0 s, X r ∈ U}) :
    K ω {X : Path | ∀ r ∈ Icc 1 (s - 1) ∩ Icc 0 s, X r ∈ U} =
      ENNReal.ofReal (Real.exp (-twoEndedHeight η d v ξ 0 s x y ω)) *
      restrictedMass η d v ξ (Icc 1 (s - 1)) 0 s
        (Kernel.const Ω (Measure.dirac (x, y))) U ω := by
  rw [hK, withDensity_apply _ hE, restrictedMass, Kernel.const_apply, lintegral_dirac,
    lintegral_indicator hE, lintegral_const_mul _ hW]

/-- At prescribed ends, a large height yields the desired restricted-mass event
except for the Markov loss in the proof of Lemma 9.14. -/
public theorem confine {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {d v s b L γ C c : ℝ}
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 < v) (hC : 0 ≤ C) (hs : 2 ≤ s) (hb : 0 < b) (hL : 1 ≤ L)
    (hA : twoEndedGrowthSize η d v P ξ s ≤ b)
    (hloss : Real.log 2 + Real.log (2 * Real.pi) + Real.log s ≤ (0.005 - 1 / 256) * b)
    (hsmall : 2 * (C * Real.exp (-(c * L ^ 2))) ≤ Real.exp (-(0.88 * L)))
    {o x y : Plane} (hx : x ∈ closedSquare o (Real.sqrt (s * b) / 16))
    (hy : y ∈ closedSquare o (Real.sqrt (s * b) / 16))
    (hpath : sampledLaw η d v P ξ (Icc 1 (s - 1)) 0 s
        (Kernel.const Ω (Measure.dirac (x, y)))
        {p | ∃ r ∈ Icc 0 s, L * Real.sqrt (s * twoEndedGrowthSize η d v P ξ s) <
          ‖p.2 r - x - (r / s) • (y - x)‖} ≤ ENNReal.ofReal (C * Real.exp (-(c * L ^ 2))))
    (hheight : 2 * Real.exp (-(0.88 * L)) ≤
      P.real {ω | γ + 0.09 * b < twoEndedHeight η d v ξ 0 s x y ω}) :
    Real.exp (-(0.88 * L)) ≤ P.real {ω |
      ENNReal.ofReal (Real.exp (γ + 0.085 * b) / heatKernel s (y - x)) ≤
        restrictedMass η d v ξ (Icc 1 (s - 1)) 0 s
          (Kernel.const Ω (Measure.dirac (x, y))) (Metric.closedBall x (2 * L * Real.sqrt (s * b))) ω} := by
  have hs₀ : 0 < s := by linarith
  have hst : 0 + 2 ≤ s := by linarith
  let R := Real.sqrt (s * b)
  let U := Metric.closedBall x (2 * L * R)
  let E : Set Path := {X | ∀ r ∈ Icc 1 (s - 1) ∩ Icc 0 s, X r ∈ U}
  have hE : MeasurableSet E := by
    have hc : IsClosed E := by
      have he : E = ⋂ r : (Icc 1 (s - 1) ∩ Icc 0 s : Set ℝ), (fun X : Path => X r) ⁻¹' U := by
        ext X
        simp [E]
      rw [he]
      exact isClosed_iInter fun r => Metric.isClosed_closedBall.preimage
        (continuous_eval_const (r : ℝ))
    exact hc.measurableSet
  have hxy : ‖y - x‖ ≤ L * R := by
    have hh := square_distance hx hy
    change ‖y - x‖ ^ 2 ≤ 2 * (R / 16) ^ 2 at hh
    have hR : 0 ≤ R := Real.sqrt_nonneg _
    have h₀ : ‖y - x‖ ≤ R := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hR
      nlinarith only [hh, sq_nonneg R]
    exact h₀.trans (le_mul_of_one_le_left hR hL)
  have hsubset :
      (univ ×ˢ Eᶜ : Set (Ω × Path)) ⊆
        {p | ∃ r ∈ Icc 0 s, L * Real.sqrt (s * twoEndedGrowthSize η d v P ξ s) <
          ‖p.2 r - x - (r / s) • (y - x)‖} := by
    intro p hp
    have hp' : ¬ ∀ r ∈ Icc 1 (s - 1) ∩ Icc 0 s, p.2 r ∈ U := hp.2
    push Not at hp'
    obtain ⟨r, hr, hU⟩ := hp'
    refine ⟨r, hr.2, ?_⟩
    have hr₀ : 0 ≤ r / s := div_nonneg hr.2.1 hs₀.le
    have hr₁ : r / s ≤ 1 := (div_le_one hs₀).mpr hr.2.2
    have hchord : ‖(r / s) • (y - x)‖ ≤ L * R := by
      rw [norm_smul, Real.norm_of_nonneg hr₀]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr₁).trans hxy
    have hdist : 2 * L * R < ‖p.2 r - x‖ := by
      simpa only [U, Metric.mem_closedBall, dist_eq_norm, not_le] using hU
    have ht' := norm_add_le (p.2 r - x - (r / s) • (y - x)) ((r / s) • (y - x))
    rw [sub_add_cancel] at ht'
    have hR : L * Real.sqrt (s * twoEndedGrowthSize η d v P ξ s) ≤ L * R :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hA hs₀.le))
        (by linarith)
    linarith only [hdist, ht', hR, hchord]
  obtain ⟨K, hK, hlaw, hfiber⟩ := SampledPath.sampledPath_fiber (η := η)
    (x := x) (y := y) hd hv.le le_top hξ.toIsWhiteNoise hst
  let : IsMarkovKernel K := hK
  have hm := K.measurable_coe hE.compl
  have hmark := mul_meas_ge_le_lintegral (μ := P) hm (1 / 2)
  have hbound := (measure_mono hsubset).trans hpath
  simp only [zero_add] at hlaw
  rw [hlaw, Measure.compProd_apply_prod MeasurableSet.univ hE.compl, setLIntegral_univ] at hbound
  have hbad : P.real {ω | 1 / 2 ≤ K ω Eᶜ} ≤ Real.exp (-(0.88 * L)) := by
    have hh := ENNReal.toReal_mono (by simp) (hmark.trans hbound)
    rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at hh
    have hnn : 0 ≤ C * Real.exp (-(c * L ^ 2)) := by positivity
    rw [ENNReal.toReal_ofReal hnn] at hh
    change 1 / 2 * P.real {ω | 1 / 2 ≤ K ω Eᶜ} ≤ _ at hh
    linarith only [hh, hsmall]
  let B : Set Ω := {ω | 1 / 2 ≤ K ω Eᶜ}
  let H : Set Ω := {ω | γ + 0.09 * b < twoEndedHeight η d v ξ 0 s x y ω}
  let G : Set Ω := {ω | ENNReal.ofReal (Real.exp (γ + 0.085 * b) / heatKernel s (y - x)) ≤
    restrictedMass η d v ξ (Icc 1 (s - 1)) 0 s (Kernel.const Ω (Measure.dirac (x, y))) U ω}
  have hsub : ∀ᵐ ω ∂P, ω ∈ H \ B → ω ∈ G := by
    filter_upwards [hfiber] with ω hω hmem
    have hhalf : (1 / 2 : ℝ≥0∞) ≤ K ω E := by
      have hsum : K ω E + K ω Eᶜ = 1 := by rw [measure_add_measure_compl hE, measure_univ]
      have hlt : K ω Eᶜ < 1 / 2 := lt_of_not_ge hmem.2
      by_contra! hlt'
      have h := ENNReal.add_lt_add hlt' hlt
      rw [hsum] at h
      rw [← two_mul, one_div, ENNReal.mul_inv_cancel (by norm_num) (by simp)] at h
      exact (lt_irrefl _ h)
    let F := twoEndedHeight η d v ξ 0 s x y ω
    have hweight := Foundations.Measurability.measurable_factor η hd hv.le (by simp)
      hξ.measurable_uncurry (I := Icc 1 (s - 1)) measurableSet_Icc 0 s
      (G := 1) measurable_const
    have hW : Measurable fun X : Path =>
        ENNReal.ofReal (weight η d v ξ (Icc 1 (s - 1) ∩ Icc 0 s) X ω) := by
      simpa only [Function.comp_def, id_eq, Pi.one_apply, one_mul] using
        hweight.comp (measurable_id.prodMk (measurable_const (a := ω)))
    rw [ratio_eq (by simpa only [zero_add] using hω) hW (show MeasurableSet E from hE)] at hhalf
    have hp : 0 < heatKernel s (y - x) := by unfold heatKernel; positivity
    have he : Real.exp (γ + 0.085 * b) / heatKernel s (y - x) ≤ Real.exp F / 2 := by
      rw [← Real.exp_log hp, ← Real.exp_sub, ← Real.exp_log (by norm_num : (0 : ℝ) < 2),
        ← Real.exp_sub, Real.exp_le_exp]
      have hg := free_loss hs₀ hb hx hy
      have hm' : γ + 0.09 * b < F := hmem.1
      linarith only [hg, hm', hloss]
    change ENNReal.ofReal _ ≤ _
    refine (ENNReal.ofReal_le_ofReal he).trans ?_
    have h := mul_le_mul_right hhalf (ENNReal.ofReal (Real.exp F))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos F).le, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv]
    simpa only [ENNReal.ofReal_ofNat, one_div, mul_comm] using h
  have hle : P.real (H \ B) ≤ P.real G :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  have hcover : P.real H ≤ P.real (H \ B) + P.real B :=
    (measureReal_mono (by intro ω hω; by_cases hB : ω ∈ B <;> simp [hω, hB])).trans
      (measureReal_union_le _ _)
  change Real.exp (-(0.88 * L)) ≤ P.real G
  change 2 * Real.exp (-(0.88 * L)) ≤ P.real H at hheight
  change P.real B ≤ Real.exp (-(0.88 * L)) at hbad
  linarith only [hheight, hbad, hcover, hle]

end KPZ.Attempt
