module

public import Phi44.Proofs.S1314.Generator.GeneratorCutoff
public import Phi44.Proofs.S1314.Generator.BoxFlow
import all Phi44.Proofs.S1314.Generator.GeneratorCutoff
import Phi44.Proofs.S1314.Generator.CompactMollification

/-! Approximation of a twice differentiable box average by smooth cylinder tests. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

namespace Phi44.Proofs.Generator

private theorem compact_cutoff_jet_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [HasContDiffBump E] {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (b : E → ℝ) (hb : ∀ j ≤ 2, ∀ u, ‖iteratedFDeriv ℝ j f u‖ ≤ b u) :
    ∃ (fₙ : ℕ → E → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ k, ContDiff ℝ 2 (fₙ k) ∧ HasCompactSupport (fₙ k)) ∧
      (∀ k j, j ≤ 2 → ∀ u, ‖iteratedFDeriv ℝ j (fₙ k) u‖ ≤ C * b u) ∧
      ∀ u, ∀ᶠ k in atTop, fₙ k =ᶠ[𝓝 u] f := by
  let ψ := cutoffBump E
  let ψₙ (k : ℕ) : E → ℝ := ψ ∘ cutoffMap E k
  let fₙ (k : ℕ) (u : E) := ψₙ k u * f u
  have hs : ContDiff ℝ ∞ (ψ : E → ℝ) := ψ.contDiff
  have hs' (k : ℕ) : ContDiff ℝ ∞ (ψₙ k) := hs.comp (cutoffMap E k).contDiff
  have hc' (k : ℕ) : HasCompactSupport (ψₙ k) :=
    ψ.hasCompactSupport.comp_homeomorph (Homeomorph.smul (Units.mk0 (cutoffScale k) (cutoffScale_pos k).ne'))
  obtain ⟨M, hM, hBM⟩ := ψ.hasCompactSupport.exists_bound_iteratedFDeriv hs 2
  have hψbound (k j : ℕ) (hj : j ≤ 2) (u : E) : ‖iteratedFDeriv ℝ j (ψₙ k) u‖ ≤ M := by
    unfold ψₙ
    rw [(cutoffMap E k).iteratedFDeriv_comp_right hs u (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    apply (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hBM j hj _)
    rw [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg _) (cutoffMap_norm k)
  refine ⟨fₙ, 4 * M, by positivity, fun k => ⟨((hs' k).of_le (by simp)).mul hf, (hc' k).mul_right⟩, ?_, ?_⟩
  · intro k j hj u
    have H := norm_iteratedFDeriv_mul_le ((hs' k).of_le (by simp)) hf u (n := j) (by exact_mod_cast hj)
    have hbu := (norm_nonneg _).trans (hb 0 (by decide) u)
    refine H.trans (le_trans (b := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M * b u) ?_ ?_)
    · apply Finset.sum_le_sum
      intro i hi
      have hji : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hψbound k i (hji.trans hj) u) (by positivity))
        (hb (j - i) ((Nat.sub_le _ _).trans hj) u) (norm_nonneg _) (by positivity)
    · rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      have hp : (2 : ℝ) ^ j ≤ 4 := (pow_le_pow_right₀ (by norm_num) hj).trans_eq (by norm_num)
      push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hM) hbu
  · intro u
    have hscale : Tendsto cutoffScale atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hu : Tendsto (fun k => cutoffMap E k u) atTop (𝓝 0) := by
      simpa only [cutoffMap, smul_apply, ContinuousLinearMap.id_apply, zero_smul] using hscale.smul_const u
    filter_upwards [hu.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with k hk
    have h := (ψ.eventuallyEq_one_of_mem_ball hk).comp_tendsto ((cutoffMap E k).continuous.tendsto u)
    exact h.mono fun v hv => by
      change ψ (cutoffMap E k v) * f v = f v
      rw [show ψ (cutoffMap E k v) = 1 from hv, one_mul]

private theorem smooth_generator_error {S : Finset Site} {g : ℝ} {μ : Measure Field}
    {f u : BoxE S → ℝ} (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h₀ : ∀ x, ‖u x - f x‖ ≤ δ)
    (h₁ : ∀ x, ‖fderiv ℝ u x - fderiv ℝ f x‖ ≤ δ)
    (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ f) x‖ ≤ δ) :
    let R (v : BoxE S → ℝ) (φ : Field) := v (spinVec S φ) - itoCylinderDrift S (criticalMass g) g v φ
    let W (φ : Field) := 1 + ‖spinVec S (langevinDrift (criticalMass g) g φ)‖ + S.card
    eLpNorm (R u - R f) 2 μ ≤ ENNReal.ofReal δ * eLpNorm W 2 μ := by
  let R (v : BoxE S → ℝ) (φ : Field) := v (spinVec S φ) - itoCylinderDrift S (criticalMass g) g v φ
  let W (φ : Field) := 1 + ‖spinVec S (langevinDrift (criticalMass g) g φ)‖ + S.card
  have hc : Continuous (spinVec S) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_apply (i : Site))
  have hR {v : BoxE S → ℝ} (hv : ContDiff ℝ 2 v) : Continuous (R v) :=
    (hv.continuous.comp hc).sub (itoDrift_continuous S _ _ hv)
  have huf (x : BoxE S) : fderiv ℝ (u - f) x = fderiv ℝ u x - fderiv ℝ f x :=
    (((hu.differentiable (by norm_num) x).hasFDerivAt).sub
      (hf.differentiable (by norm_num) x).hasFDerivAt).fderiv
  have huf₂ (x : BoxE S) :
      fderiv ℝ (fderiv ℝ (u - f)) x = fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ f) x := by
    rw [funext huf]
    exact ((((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt).sub
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt).fderiv
  have he (φ : Field) : R u φ - R f φ = R (u - f) φ := by
    simp only [R, itoCylinderDrift, huf, huf₂, sub_apply, Pi.sub_apply, Finset.sum_sub_distrib]
    ring
  have hbound (φ : Field) : ‖(R u - R f) φ‖ ≤ δ * W φ := by
    rw [Pi.sub_apply, he]
    have hD₁ : ‖iteratedFDeriv ℝ 1 (u - f) (spinVec S φ)‖ ≤ δ := by
      simpa only [norm_iteratedFDeriv_one, huf] using h₁ (spinVec S φ)
    have hD₂ : ‖iteratedFDeriv ℝ 2 (u - f) (spinVec S φ)‖ ≤ δ := by
      simpa only [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, huf₂] using h₂ (spinVec S φ)
    exact ((norm_sub_le _ _).trans (add_le_add (h₀ _) (itoDrift_le S _ _ φ hδ hD₁ hD₂))).trans_eq
      (by dsimp only [W]; ring)
  refine (eLpNorm_mono_real ((hR hu).sub (hR hf)).aestronglyMeasurable hbound).trans_eq ?_
  change eLpNorm (δ • W) 2 μ = _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hδ]

/-- Every twice differentiable box function with the stated envelopes lies in the
generator graph closure of smooth compact cylinders. -/
public theorem cylinder_generator_approximation {μ : Measure Field} [IsFiniteMeasure μ]
    (S : Finset Site) (g : ℝ) {f : BoxE S → ℝ} (hf : ContDiff ℝ 2 f)
    (B : BoxE S → ℝ) (hB : ∀ j ≤ 2, ∀ u, ‖iteratedFDeriv ℝ j f u‖ ≤ B u)
    (h₀ : MemLp (B ∘ spinVec S) 2 μ)
    (h₁ : MemLp (fun φ => B (spinVec S φ) * ‖spinVec S (langevinDrift (criticalMass g) g φ)‖) 2 μ)
    (hd : MemLp (fun φ => ‖spinVec S (langevinDrift (criticalMass g) g φ)‖) 2 μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Field → ℝ, IsBoundedSmoothCylinder F S ∧
      eLpNorm (fun φ => (F φ - cylinderGenerator g S F φ) -
        (f (spinVec S φ) - itoCylinderDrift S (criticalMass g) g f φ)) 2 μ < ENNReal.ofReal ε := by
  obtain ⟨u, C, hC, hu, hb, hlim⟩ := compact_cutoff_jet_two hf B hB
  let R (v : BoxE S → ℝ) (φ : Field) := v (spinVec S φ) - itoCylinderDrift S (criticalMass g) g v φ
  let W (φ : Field) := 1 + ‖spinVec S (langevinDrift (criticalMass g) g φ)‖ + S.card
  have hW : MemLp W 2 μ := ((memLp_const (1 : ℝ)).add hd).add (memLp_const (S.card : ℝ))
  have hW₀ (φ : Field) : 0 ≤ W φ := by dsimp [W]; positivity
  have hBW : MemLp (fun φ => B (spinVec S φ) * W φ) 2 μ := by
    convert (h₀.add h₁).add (h₀.mul_const (S.card : ℝ)) using 1
    funext φ
    simp only [W, Pi.add_apply, Function.comp_apply, mul_add, mul_one]
  have hPc : Continuous (spinVec S) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_apply (i : Site))
  have hR {v : BoxE S → ℝ} (hv : ContDiff ℝ 2 v) : Continuous (R v) :=
    (hv.continuous.comp hPc).sub (itoDrift_continuous S _ _ hv)
  have hb₀ (x : BoxE S) : 0 ≤ B x := (norm_nonneg _).trans (hB 0 (by decide) x)
  have hbound {v : BoxE S → ℝ} (D : BoxE S → ℝ)
      (hD : ∀ j ≤ 2, ∀ x, ‖iteratedFDeriv ℝ j v x‖ ≤ D x) (φ : Field) :
      ‖R v φ‖ ≤ D (spinVec S φ) * W φ := by
    have hD₀ := hD 0 (by decide) (spinVec S φ)
    rw [norm_iteratedFDeriv_zero] at hD₀
    exact ((norm_sub_le _ _).trans (add_le_add hD₀
      (itoDrift_le S _ _ φ ((norm_nonneg _).trans hD₀) (hD 1 (by decide) _) (hD 2 (by decide) _)))).trans_eq
        (by unfold W; ring)
  have ht : Tendsto (fun k => eLpNorm (R (u k) - R f) 2 μ) atTop (𝓝 0) := by
    apply eLpNorm_limit_from_envelope (fun k => R (u k)) (R f)
      (fun k => (hR (hu k).1).aestronglyMeasurable) (hR hf).aestronglyMeasurable
      (fun φ => (C + 1) * (B (spinVec S φ) * W φ)) (hBW.const_mul (C + 1))
    · intro k φ
      exact (hbound _ (hb k) φ).trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (hb₀ _) (hW₀ φ)))
    · intro φ
      exact (hbound B hB φ).trans (le_mul_of_one_le_left (mul_nonneg (hb₀ _) (hW₀ φ)) (by linarith))
    · intro φ
      filter_upwards [hlim (spinVec S φ)] with k h
      unfold R itoCylinderDrift
      rw [h.eq_of_nhds, h.fderiv_eq, h.fderiv.fderiv_eq]
  have hε₂ : 0 < ε / 2 := half_pos hε
  obtain ⟨k, hk⟩ := (tendsto_order.1 ht).2 (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr hε₂) |>.exists
  let w := eLpNorm W 2 μ
  have hw : w ≠ (∞ : ℝ≥0∞) := hW.eLpNorm_ne_top
  let δ := (ε / 2) / (1 + w.toReal)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨v, hv, hvc, hvs⟩ := compact_smooth_two_approx (μ := volume) (hu k).1 (hu k).2 hδ
  have hδw : ENNReal.ofReal δ * w < ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_toReal hw, ← ENNReal.ofReal_mul hδ.le]
    apply (ENNReal.ofReal_lt_ofReal_iff hε₂).mpr ?_
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith only [hε₂]
  let F := v ∘ spinVec S
  refine ⟨F, compact_spinVec_cylinder hv hvc, ?_⟩
  have he : (fun φ => (F φ - cylinderGenerator g S F φ) -
      (f (spinVec S φ) - itoCylinderDrift S (criticalMass g) g f φ)) =
      (R v - R (u k)) + (R (u k) - R f) := by
    funext φ
    rw [← ito_drift_eq_cylinderGenerator S g v (hv.of_le (by simp))]
    simp only [F, R, Pi.add_apply, Pi.sub_apply, Function.comp_apply]
    ring
  rw [he]
  refine (eLpNorm_add_le (by norm_num)).trans_lt ?_
  have hkv := (smooth_generator_error (g := g) (μ := μ) (hu k).1 (hv.of_le (by simp))
    hδ.le (fun x => (hvs x).1) (fun x => (hvs x).2.1) (fun x => (hvs x).2.2)).trans_lt hδw
  exact (ENNReal.add_lt_add hkv hk).trans_eq (by rw [← ENNReal.ofReal_add hε₂.le hε₂.le]; congr 1; ring)

end Phi44.Proofs.Generator
