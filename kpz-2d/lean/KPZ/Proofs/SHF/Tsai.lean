module

public import KPZ.Statements.SHF.Tsai
import KPZ.Proofs.SHF.Tsai.Law
import KPZ.Proofs.SHF.Tsai.Crit
import KPZ.Proofs.SHF.Tsai.Gain
import KPZ.Proofs.SHF.Transfer.Unconditional
import KPZ.Proofs.SHF.LimitPoints.SeqGap

/-!
# The Tsai-conditional corollaries (SHF paper)

Source: `paper-shf/sections/02-setting.tex:65-76` ((T1)-(T3)), `01-introduction.tex:192-194`
(Theorem C(a), second sentence), `01-introduction.tex:232-249` (Theorem D, (e.D.exchange)),
`06-fluctuations.tex:231` (Theorem 6.3(c)). Each statement takes `TsaiFacts` as a hypothesis.

* `tsai_convergence` (`Tsai.convergence.Stmt`, P7.1). Along a subsequence of every subsequence
  of `(ε_k, v_k) ∈ 𝒮(θ)` the kernels converge in law to a θ-limit point
  (`exists_limitPoint_subseq`: `RefLimitExists`, Lemma 2.1 and the converse of `SeqLimit`); by
  `TsaiFacts θ` all these limits have the finite-dimensional laws of one of them, `Z`; by the
  subsequence principle the whole sequence converges in law to `Z`.
* `tsai_velocityLimit`, `tsai_exchange` (P7.2). With `TsaiFacts θ_*` every sequence `v_k → 0`
  has a subsequence along which the reference kernels converge in law to the given reference
  limit point `Z₀` (`exists_subseq_flowTendsto_ref`); along it `γ(v_k) → γ_*` and
  `E[G_T] → E[G^*_T]` (Proposition 2.4(i), `transfer_partSequence`). A contradiction argument
  (`uniform_of_subseq`) gives the limits as `v → 0`, uniformly in the realisation of the noise.
  `γ₀ e^{-c_ρ} = γ_*` (`gammaZero_thetaStar_mul`), and `E[G^*_T]/T → γ_*` is Proposition 2.4(ii)
  (`transfer_partBounds`).
* `tsai_mollifierIndependence_of` (P7.3, conditional on `TheoremD.Stmt`). For reference limit
  points `Z₁` (mollifier `η₁`) and `Z₂` (`η₂`), `dilate R_{*,1}(θ) Z₁` and `dilate R_{*,2}(θ) Z₂`
  are θ-limit points, so they have the same laws (`TsaiFacts θ`), hence the same laws of the
  gains `G^1_{0,T}(0,0)` (`identDistrib_flowGain_dilate`). By Theorem D(a) with `b = 1`,
  `E[G^1_{0,T}]/T → γ₀ e^θ` for both, so the two `γ₀` agree.
* `tsai_sizeFunction` (P7.4). Two θ-limit points for one mollifier have the same laws
  (`TsaiFacts θ`), hence gains with the same law (`identDistrib_flowGain_dilate`), hence the same
  variance and size `A_θ(T)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace KPZ.SHF

open LimitPointsProof TsaiProof

/-- **Convergence of the whole sequence from `TsaiFacts`** (T2): along every sequence of
`𝒮(θ)` the kernels converge in law to a θ-limit point. -/
public theorem tsai_convergence : Tsai.convergence.Stmt := by
  intro θ hT η ε v hc N
  obtain ⟨φ₀, -, Ω, _, P, _, Z, hZ, hconv₀⟩ := exists_limitPoint_subseq hc N
  refine ⟨Ω, _, P, _, Z, hZ, fun n j => ⟨fun k => ?_, (hconv₀ n j).aemeasurable_limit, ?_⟩⟩
  · exact AEMeasurable.of_eval fun l => aemeasurable_pairing (hc.eps_pos k) (hc.v_pos k).le
      (N.white k).toIsWhiteNoise (j l).2 _
  · refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ms, -, Ω', _, P', _, Z', hZ', hconv'⟩ :=
      exists_limitPoint_subseq (isCriticalSequence_comp hc hns) (subNoise N ns)
    have hs := hT η η Ω' Ω P' P Z' Z hZ' hZ
    exact ⟨ms, (flowTendsto_of_sameFddLaw hconv' hs (aemeasurable_of_isLimitPoint hZ) n j).tendsto⟩

/-- **`lim_{v→0} γ(v) = γ₀ e^{-c_ρ}` from `TsaiFacts θ_*`** ((e.gammastar), Theorem 6.3(c)). -/
public theorem tsai_velocityLimit : Tsai.velocityLimit.Stmt := by
  intro η hT Ω₀ _ P₀ _ Z₀ hZ₀ γ e he
  have hγ : γ = flowFreeEnergy P₀ Z₀ 1 := gammaZero_thetaStar_mul η P₀ Z₀
  refine uniform_of_subseq (fun v Ω _ P ξ => velocity η (refCutoff v) v P ξ) γ
    (fun v hv hv0 N => ?_) e he
  obtain ⟨φ, hφ, hconv⟩ := exists_subseq_flowTendsto_ref hT hZ₀ hv hv0 N
  refine ⟨φ, ?_⟩
  rw [hγ]
  exact (transfer_partSequence η (fun k => v (φ k)) (fun k => hv _)
    (hv0.comp hφ.tendsto_atTop) (subNoise N φ) Ω₀ P₀ Z₀ hZ₀.1 hconv).2

/-- **(e.D.exchange) from `TsaiFacts θ_*`**: `e(T) = lim_{v→0} E[G_T]/T` exists uniformly over
the realisations, and `e(T) → γ₀ e^{-c_ρ}`. -/
public theorem Tsai.exchange.proof : Tsai.exchange.Stmt := by
  intro η hT Ω₀ _ P₀ _ Z₀ hZ₀ γ
  have hγ : γ = flowFreeEnergy P₀ Z₀ 1 := gammaZero_thetaStar_mul η P₀ Z₀
  refine ⟨fun T => (∫ ω, flowGain Z₀ 1 0 T 0 0 ω ∂P₀) / T, ?_, fun T hT2 e he => ?_⟩
  · rw [hγ]
    obtain ⟨δ, T₀, C, c, -, -, -, -, -, Cpα, -, hb⟩ := transfer_partBounds.2 η
    exact (hb Ω₀ P₀ Z₀ hZ₀).1
  · refine uniform_of_subseq (fun v Ω _ P ξ => meanHeight η (refCutoff v) v P ξ T / T)
      ((∫ ω, flowGain Z₀ 1 0 T 0 0 ω ∂P₀) / T) (fun v hv hv0 N => ?_) e he
    obtain ⟨φ, hφ, hconv⟩ := exists_subseq_flowTendsto_ref hT hZ₀ hv hv0 N
    exact ⟨φ, (((transfer_partSequence η (fun k => v (φ k)) (fun k => hv _)
      (hv0.comp hφ.tendsto_atTop) (subNoise N φ) Ω₀ P₀ Z₀ hZ₀.1 hconv).1 T hT2).1).div_const T⟩

/-- Theorem D(a) with `b = 1` and `p = 1` gives the means: `E[G^1_{0,T}(0,0)]/T → γ₀ e^θ` for the
θ-limit point `dilate R_*(θ) Z₀`. -/
theorem tendsto_mean_of_theoremD (hD : TheoremD.Stmt) {η : Mollifier} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z₀ : Flow Ω}
    (hZ₀ : IsRefLimitPoint η P Z₀) (θ : ℝ) :
    Tendsto (fun T => (∫ ω, flowGain (dilate (unitLength η θ) Z₀) 1 0 T 0 0 ω ∂P) / T) atTop
      (𝓝 (gammaZero η (thetaStar η) P Z₀ * Real.exp θ)) := by
  obtain ⟨C, T₀, -, Cp, -, hD'⟩ := hD η
  have ha := ((hD' Ω P Z₀ hZ₀).2 θ).2.1 1 1 one_pos le_rfl
  exact (tendsto_integral_of_eLpNorm ha).congr fun T => integral_div _ _

/-- **`γ₀` does not depend on the mollifier**, from `TsaiFacts θ` at one `θ` and Theorem D. -/
public theorem tsai_mollifierIndependence_of (hD : TheoremD.Stmt) :
    Tsai.mollifierIndependence.Stmt := by
  intro θ hT η₁ η₂ Ω₁ Ω₂ _ _ P₁ P₂ _ _ Z₁ Z₂ hZ₁ hZ₂
  have hR₁ : 0 < unitLength η₁ θ := Real.exp_pos _
  have hL₁ : IsLimitPoint η₁ θ P₁ (dilate (unitLength η₁ θ) Z₁) := ⟨Z₁, hZ₁, rfl⟩
  have hL₂ : IsLimitPoint η₂ θ P₂ (dilate (unitLength η₂ θ) Z₂) := ⟨Z₂, hZ₂, rfl⟩
  have hs := hT η₁ η₂ Ω₁ Ω₂ P₁ P₂ _ _ hL₁ hL₂
  have heq : ∀ᶠ T in atTop,
      (∫ ω, flowGain (dilate (unitLength η₁ θ) Z₁) 1 0 T 0 0 ω ∂P₁) / T =
        (∫ ω, flowGain (dilate (unitLength η₂ θ) Z₂) 1 0 T 0 0 ω ∂P₂) / T := by
    filter_upwards [eventually_gt_atTop 2] with T hT2
    rw [(identDistrib_flowGain_dilate hZ₁ hR₁ (isRandomFlow_of_isLimitPoint hL₂)
      (aemeasurable_of_isLimitPoint hL₂) hs one_pos (by linarith)).integral_eq]
  have h := tendsto_nhds_unique ((tendsto_mean_of_theoremD hD hZ₁ θ).congr' heq)
    (tendsto_mean_of_theoremD hD hZ₂ θ)
  exact mul_right_cancel₀ (Real.exp_pos θ).ne' h

/-- **Theorem C(a), second sentence, from `TsaiFacts θ`**: `A_θ(T)` is the same for all θ-limit
points of one mollifier. -/
public theorem Tsai.sizeFunction.proof : Tsai.sizeFunction.Stmt := by
  intro η θ hT Ω₁ Ω₂ _ _ P₁ P₂ _ _ Z₁ Z₂ hZ₁ hZ₂ T
  have hs := hT η η Ω₁ Ω₂ P₁ P₂ Z₁ Z₂ hZ₁ hZ₂
  have hR : 0 < unitLength η θ := Real.exp_pos _
  obtain ⟨Y₁, hY₁, rfl⟩ := hZ₁
  unfold flowSize
  split_ifs with hTb
  · rw [(identDistrib_flowGain_dilate hY₁ hR (isRandomFlow_of_isLimitPoint hZ₂)
      (aemeasurable_of_isLimitPoint hZ₂) hs (by positivity) hTb).variance_eq]
  · rfl

end KPZ.SHF
