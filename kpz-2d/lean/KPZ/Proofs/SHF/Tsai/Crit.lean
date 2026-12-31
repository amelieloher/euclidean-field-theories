module

public import KPZ.Statements.SHF.Setting
public import KPZ.Proofs.SHF.Tsai.Law
import KPZ.Proofs.SHF.LimitPoints.SeqGap
import KPZ.Proofs.SHF.LimitPoints.Exists
import KPZ.Proofs.Sec11.Derivative.Slutsky

/-!
# Limits along `𝒮(θ)` exist along subsequences

The converse direction of `KPZ.SHF.LimitPointsProof.flowTendsto_ref`. Let `(ε_k, v_k) ∈ 𝒮(θ)`,
`R = R_*(θ)`, `R_k = ε_k e^{2π/v_k} → R` and `λ_k = R_k / R → 1`. If the reference kernels
`𝒴^k` (cutoff `e^{-2π/v_k}`) converge in law to `Z₀`, then the kernels `𝒵^k` of `(ε_k, v_k)`
converge in law to `dilate R Z₀` (`flowTendsto_crit`):

* `𝒵^k` has the laws of `dilate R_k 𝒴^k` (Lemma 2.1, `sameFddLaw_dilate_lengthOf`);
* `(dilate R Z₀)_{s,t}(f) = R² Z₀_{s/R², t/R²}(f(R ·))` is the limit of
  `R² 𝒴^k_{s/R², t/R²}(f(R ·))`;
* `(dilate R_k 𝒴^k)_{s,t}(f) = R² λ_k² 𝒴^k_{s'/λ_k², t'/λ_k²}(g(λ_k ·))` with `s' = s/R²`,
  `g = f(R ·)`, which differs from `R² 𝒴^k_{s',t'}(g)` by `R²` times the gap of
  `tendsto_scaleGap`, which tends to zero in probability; Slutsky's lemma concludes.

With `RefLimitExists.Stmt`, every sequence of `𝒮(θ)` has a subsequence along which its kernels
converge in law to a θ-limit point (`exists_limitPoint_subseq`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal CompactlySupported

namespace KPZ.SHF.TsaiProof

open LimitPointsProof

/-- **`𝒮(θ)` is closed under subsequences** (along any `φ k → ∞`). -/
public theorem isCriticalSequence_comp {η : Mollifier} {θ : ℝ} {ε v : ℕ → ℝ}
    (hc : IsCriticalSequence η θ ε v) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    IsCriticalSequence η θ (fun k => ε (φ k)) (fun k => v (φ k)) where
  eps_pos k := hc.eps_pos (φ k)
  v_pos k := hc.v_pos (φ k)
  tendsto_eps := hc.tendsto_eps.comp hφ
  tendsto_length := hc.tendsto_length.comp hφ

/-- Scaled tests with equal factors are equal. -/
theorem testScale_congr {a b : ℝ} (h : a = b) (ha : a ≠ 0) (hb : b ≠ 0)
    (f : C_c(Plane × Plane, ℝ)) : testScale a ha f = testScale b hb f := by
  subst h
  rfl

/-- The pairing of `dilate L Y` written with the factor `λ = R⁻¹ L` at the tests of
`dilate R`. -/
theorem pairing_dilate_lam {Ω : Type} (Y : Flow Ω) {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    (s t : ℝ) (f : C_c(Plane × Plane, ℝ)) (ω : Ω) :
    pairing (dilate L Y) s t f ω =
      R ^ 2 * ((R⁻¹ * L) ^ 2 * pairing Y ((s / R ^ 2) / (R⁻¹ * L) ^ 2)
        ((t / R ^ 2) / (R⁻¹ * L) ^ 2)
        (testScale (R⁻¹ * L) (mul_ne_zero (inv_ne_zero hR.ne') hL.ne')
          (testScale R hR.ne' f)) ω) := by
  rw [pairing_dilate Y hL.ne', testScale_testScale,
    testScale_congr (show R * (R⁻¹ * L) = L by field_simp) _ hL.ne',
    show s / R ^ 2 / (R⁻¹ * L) ^ 2 = s / L ^ 2 by field_simp,
    show t / R ^ 2 / (R⁻¹ * L) ^ 2 = t / L ^ 2 by field_simp]
  have : R ^ 2 * (R⁻¹ * L) ^ 2 = L ^ 2 := by field_simp
  rw [← mul_assoc, this]

/-- **The kernels along `𝒮(θ)` converge to `dilate R_*(θ)` of the limit of the reference
kernels.** -/
public theorem flowTendsto_crit {η : Mollifier} {θ : ℝ} {ε v : ℕ → ℝ}
    (hc : IsCriticalSequence η θ ε v) (N : NoiseSequence) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z₀ : Flow Ω}
    (hconv : FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P Z₀) :
    FlowTendsto N.P (fun k => kernelFlow η (ε k) (v k) (N.ξ k)) P
      (dilate (unitLength η θ) Z₀) := by
  set R := unitLength η θ with hRdef
  have hR : 0 < R := Real.exp_pos _
  have hv := hc.v_pos
  have hv0 := tendsto_v_of_critical hc
  have hL : ∀ k, 0 < lengthOf (ε k) (v k) := fun k => lengthOf_pos (hc.eps_pos k)
  have hlam : ∀ k, 0 < R⁻¹ * lengthOf (ε k) (v k) := fun k => mul_pos (inv_pos.2 hR) (hL k)
  have hlam1 : Tendsto (fun k => R⁻¹ * lengthOf (ε k) (v k)) atTop (𝓝 1) := by
    have h := hc.tendsto_length.const_mul R⁻¹
    rwa [← hRdef, inv_mul_cancel₀ hR.ne'] at h
  intro n j
  let j' : Fin n → FlowTest := fun l => dilateTest R hR.ne' (j l)
  -- `R²` times the reference pairings at the moved tests converge to the pairings of the limit
  have h1 := (hconv n j').continuous_comp (continuous_const_smul (R ^ 2 : ℝ) :
    Continuous fun x : Fin n → ℝ => (R ^ 2 : ℝ) • x)
  have h2 := h1.congr (fun k => ae_of_all _ fun ω => rfl) (T := fun ω l =>
    flowPairings (dilate R Z₀) (j l) ω) (ae_of_all _ fun ω => by
      funext l
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
      exact (flowPairings_dilate Z₀ hR.ne' (j l) ω).symm)
  -- the pairings of `dilate R_k` of the reference kernels
  have hY : ∀ k (l : Fin n), AEMeasurable (fun ω => flowPairings
      (dilate (lengthOf (ε k) (v k)) (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k))) (j l) ω)
      (N.P k) := fun k l => by
    have hL2 : 0 < lengthOf (ε k) (v k) ^ 2 := by have := hL k; positivity
    have hst : (j l).1.1 / lengthOf (ε k) (v k) ^ 2 < (j l).1.2.1 / lengthOf (ε k) (v k) ^ 2 :=
      div_lt_div_of_pos_right (j l).2 hL2
    have hA := (aemeasurable_pairing (η := η) (d := refCutoff (v k)) (Real.exp_pos _)
      (hv k).le (N.white k).toIsWhiteNoise hst
      (testScale _ (hL k).ne' (j l).1.2.2)).const_mul (lengthOf (ε k) (v k) ^ 2)
    refine hA.congr (ae_of_all _ fun ω => ?_)
    exact (pairing_dilate _ (hL k).ne' _ _ _ ω).symm
  have h3 := KPZ.tendstoInDistribution_of_dist_varying h2 (fun k => AEMeasurable.of_eval (hY k))
    (fun δ hδ => ?_)
  · exact tendstoInDistribution_of_map_eq h3
      (fun k => AEMeasurable.of_eval fun l => aemeasurable_pairing (hc.eps_pos k) (hv k).le
        (N.white k).toIsWhiteNoise (j l).2 _)
      (fun k => (sameFddLaw_dilate_lengthOf η (hc.eps_pos k) (hv k) (N.P k) (N.ξ k)
        (N.white k) n j).symm)
  have hR2 : 0 < R ^ 2 := by positivity
  have hgap := fun l : Fin n => tendsto_scaleGap η hv hv0 N hlam hlam1 (j' l).2
    (j' l).1.2.2 (div_pos hδ hR2)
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
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, flowPairings, j', dilateTest]
    at h ⊢
  rw [Real.dist_eq, pairing_dilate_lam _ hR (hL k), ← mul_sub, abs_mul, abs_of_pos hR2,
    abs_sub_comm]
  rw [le_div_iff₀ hR2] at h
  linarith

/-- **Limits along subsequences of `𝒮(θ)`.** Every sequence of `𝒮(θ)` has a subsequence along
which its kernels converge in law to a θ-limit point. -/
public theorem exists_limitPoint_subseq {η : Mollifier} {θ : ℝ} {ε v : ℕ → ℝ}
    (hc : IsCriticalSequence η θ ε v) (N : NoiseSequence) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Z : Flow Ω), IsLimitPoint η θ P Z ∧
      FlowTendsto (fun k => N.P (φ k))
        (fun k => kernelFlow η (ε (φ k)) (v (φ k)) (N.ξ (φ k))) P Z := by
  have hv0 := tendsto_v_of_critical hc
  obtain ⟨φ, hφ, Ω, _, P, _, Z₀, hZ₀, hconv⟩ := refLimitExists η v hc.v_pos hv0 N
  have hφt := hφ.tendsto_atTop
  exact ⟨φ, hφ, Ω, _, P, _, dilate (unitLength η θ) Z₀,
    ⟨Z₀, ⟨hZ₀, fun k => v (φ k), fun k => hc.v_pos _, hv0.comp hφt, subNoise N φ, hconv⟩, rfl⟩,
    flowTendsto_crit (isCriticalSequence_comp hc hφt) (subNoise N φ) hconv⟩

end KPZ.SHF.TsaiProof
