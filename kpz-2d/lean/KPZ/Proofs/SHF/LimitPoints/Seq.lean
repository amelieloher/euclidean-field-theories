module

public import KPZ.Statements.SHF.Setting
import KPZ.Proofs.SHF.LimitPoints.SeqGap
import KPZ.Proofs.SHF.Scaling
import KPZ.Proofs.Sec11.Derivative.Slutsky

/-!
# Limits along `𝒮(θ)` are θ-limit points

`KPZ.SHF.seqLimit : SeqLimit.Stmt`. Let `(ε_k, v_k) ∈ 𝒮(θ)`, let the plane
kernels `𝒵^k` of `(ε_k, v_k)` converge in law to a random flow `Z`, and let `R = R_*(θ)`,
`R_k = ε_k e^{2π/v_k} → R`, `λ_k = R_k / R → 1`. Then `Z = dilate R Z₀` with
`Z₀ = dilate R⁻¹ Z`, and `Z₀` is a reference limit point along the same strengths and noises:

* by Lemma 2.1 with the moving length `R_k` (`sameFddLaw_dilate_lengthOf`), `𝒵^k` has the
  laws of `dilate R_k` of the reference kernels `𝒴^k`, so at the tests `(R² s, R² t, f(R⁻¹ ·))`
  the pairings `R⁻² (dilate R_k 𝒴^k)_{R²s,R²t}(f(R⁻¹ ·))` converge in law to
  `R⁻² Z_{R²s,R²t}(f(R⁻¹ ·)) = Z₀_{s,t}(f)`;
* these pairings are `λ_k² 𝒴^k_{s/λ_k², t/λ_k²}(f(λ_k ·))` (`rescaled_pairing`), which differ
  from `𝒴^k_{s,t}(f)` by a gap that tends to zero in probability (`tendsto_scaleGap`: the time
  modulus and the uniform continuity of `f`);
* Slutsky's lemma on varying probability spaces (`KPZ.tendstoInDistribution_of_dist_varying`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal CompactlySupported

namespace KPZ.SHF.LimitPointsProof

/-- The pairing of `dilate L Y` at the tests moved by `R`, read at the reference times. -/
theorem rescaled_pairing {Ω : Type} (Y : Flow Ω) {R L : ℝ} (hR : 0 < R) (hL : 0 < L) (s t : ℝ)
    (f : C_c(Plane × Plane, ℝ)) (ω : Ω) :
    (R⁻¹) ^ 2 * pairing (dilate L Y) (R ^ 2 * s) (R ^ 2 * t)
        (testScale R⁻¹ (inv_ne_zero hR.ne') f) ω =
      (R⁻¹ * L) ^ 2 * pairing Y (s / (R⁻¹ * L) ^ 2) (t / (R⁻¹ * L) ^ 2)
        (testScale (R⁻¹ * L) (mul_ne_zero (inv_ne_zero hR.ne') hL.ne') f) ω := by
  rw [pairing_dilate Y hL.ne', testScale_testScale,
    show R ^ 2 * s / L ^ 2 = s / (R⁻¹ * L) ^ 2 by field_simp,
    show R ^ 2 * t / L ^ 2 = t / (R⁻¹ * L) ^ 2 by field_simp]
  ring

/-- The pairings of `dilate R⁻¹ Z` at `(s, t, f)` are those of `Z` at `(R² s, R² t, f(R⁻¹ ·))`. -/
theorem pairing_dilate_inv {Ω : Type} (Z : Flow Ω) {R : ℝ} (hR : 0 < R) (s t : ℝ)
    (f : C_c(Plane × Plane, ℝ)) (ω : Ω) :
    pairing (dilate R⁻¹ Z) s t f ω =
      (R⁻¹) ^ 2 * pairing Z (R ^ 2 * s) (R ^ 2 * t) (testScale R⁻¹ (inv_ne_zero hR.ne') f) ω := by
  rw [pairing_dilate Z (inv_ne_zero hR.ne'), show s / R⁻¹ ^ 2 = R ^ 2 * s by field_simp,
    show t / R⁻¹ ^ 2 = R ^ 2 * t by field_simp]

/-- **The reference kernels along `𝒮(θ)` converge to `dilate R_*(θ)⁻¹` of the limit.** -/
public theorem flowTendsto_ref {η : Mollifier} {θ : ℝ} {ε v : ℕ → ℝ}
    (hc : IsCriticalSequence η θ ε v) (N : NoiseSequence) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Flow Ω}
    (hconv : FlowTendsto N.P (fun k => kernelFlow η (ε k) (v k) (N.ξ k)) P Z) :
    FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P
      (dilate (unitLength η θ)⁻¹ Z) := by
  set R := unitLength η θ with hRdef
  have hR : 0 < R := Real.exp_pos _
  have hR' : R⁻¹ ≠ 0 := inv_ne_zero hR.ne'
  have hv := hc.v_pos
  have hv0 := tendsto_v_of_critical hc
  have hL : ∀ k, 0 < lengthOf (ε k) (v k) := fun k => lengthOf_pos (hc.eps_pos k)
  have hlam : ∀ k, 0 < R⁻¹ * lengthOf (ε k) (v k) := fun k => mul_pos (inv_pos.2 hR) (hL k)
  have hlam1 : Tendsto (fun k => R⁻¹ * lengthOf (ε k) (v k)) atTop (𝓝 1) := by
    have h := hc.tendsto_length.const_mul R⁻¹
    rwa [← hRdef, inv_mul_cancel₀ hR.ne'] at h
  intro n j
  let j' : Fin n → FlowTest := fun l => ⟨(R ^ 2 * (j l).1.1, R ^ 2 * (j l).1.2.1,
    testScale R⁻¹ hR' (j l).1.2.2), mul_lt_mul_of_pos_left (j l).2 (by positivity)⟩
  have hY : ∀ k (l : Fin n), AEMeasurable (fun ω => flowPairings
      (dilate (lengthOf (ε k) (v k)) (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k))) (j' l) ω)
      (N.P k) := fun k l => by
    have hL2 : 0 < lengthOf (ε k) (v k) ^ 2 := by have := hL k; positivity
    have hst : R ^ 2 * (j l).1.1 / lengthOf (ε k) (v k) ^ 2 <
        R ^ 2 * (j l).1.2.1 / lengthOf (ε k) (v k) ^ 2 :=
      div_lt_div_of_pos_right (j' l).2 hL2
    have hA := (aemeasurable_pairing (η := η) (d := refCutoff (v k)) (Real.exp_pos _)
      (hv k).le (N.white k).toIsWhiteNoise hst
      (testScale _ (hL k).ne' (j' l).1.2.2)).const_mul (lengthOf (ε k) (v k) ^ 2)
    refine hA.congr (ae_of_all _ fun ω => ?_)
    exact (pairing_dilate _ (hL k).ne' _ _ _ ω).symm
  have h2 := tendstoInDistribution_of_map_eq (hconv n j')
    (fun k => AEMeasurable.of_eval (hY k))
    (fun k => sameFddLaw_dilate_lengthOf η (hc.eps_pos k) (hv k) (N.P k) (N.ξ k) (N.white k) n j')
  have h3 := h2.continuous_comp (continuous_const_smul ((R⁻¹) ^ 2 : ℝ) :
    Continuous fun x : Fin n → ℝ => ((R⁻¹) ^ 2 : ℝ) • x)
  have h4 := h3.congr (fun k => ae_of_all _ fun ω => rfl) (T := fun ω l =>
    flowPairings (dilate R⁻¹ Z) (j l) ω) (ae_of_all _ fun ω => by
      funext l
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, flowPairings, j']
      rw [pairing_dilate_inv Z hR])
  refine KPZ.tendstoInDistribution_of_dist_varying h4 (fun k => AEMeasurable.of_eval
    fun l => aemeasurable_pairing (Real.exp_pos _) (hv k).le (N.white k).toIsWhiteNoise
      (j l).2 _) (fun δ hδ => ?_)
  have hgap := fun l : Fin n => tendsto_scaleGap η hv hv0 N hlam hlam1 (j l).2 (j l).1.2.2 hδ
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun l _ => hgap l
  simp only [Finset.sum_const_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun k => zero_le) (fun k => ?_)
  refine (measure_mono fun ω hω => ?_).trans (measure_iUnion_fintype_le _ _)
  simp only [mem_ofPred_eq] at hω ⊢
  by_contra hne
  simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hne
  refine (not_le.2 hω) ((dist_pi_le_iff hδ.le).2 fun l => ?_)
  have h := hne l
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, flowPairings, j']
  rw [Real.dist_eq, rescaled_pairing _ hR (hL k)]
  exact h

end KPZ.SHF.LimitPointsProof

namespace KPZ.SHF

open LimitPointsProof in
/-- **Limits along `𝒮(θ)` are θ-limit points**. -/
public theorem seqLimit : SeqLimit.Stmt := by
  intro η θ ε v hc Ω _ P _ Z hZ hlim
  obtain ⟨N, hconv⟩ := hlim
  have hR : 0 < unitLength η θ := Real.exp_pos _
  refine ⟨dilate (unitLength η θ)⁻¹ Z, ⟨isRandomFlow_dilate hZ (inv_ne_zero hR.ne'), v,
    hc.v_pos, tendsto_v_of_critical hc, N, flowTendsto_ref hc N hconv⟩, ?_⟩
  rw [dilate_dilate, mul_inv_cancel₀ hR.ne', dilate_one]

end KPZ.SHF
