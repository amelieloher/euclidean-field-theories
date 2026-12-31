module

public import KPZ.Proofs.SHF.Transfer.Basic
import KPZ.Proofs.SHF.LimitProps
import KPZ.Proofs.SHF.LimitProps.Law
import KPZ.Proofs.SHF.KernelLimit.All

/-!
# Theorem C(d) of the SHF paper: translation in time of a reference limit point

Source: `paper-shf/sections/06-fluctuations.tex:51` and `:65` ("by the invariance (T.inv) under
translations of time"), used in the proof of Theorem C(d).

For a reference limit point `Z₀` and `s : ℝ`, the flow `translate s 0 Z₀` (`Z'_{a,c} = Z₀_{a+s,c+s}`)
is again a reference limit point, the limit of the same sequence of kernels (`LimitInvariance`
gives the finite-dimensional laws, `flowTendsto_of_sameFddLaw`). So the gains of `Z'` over
`[0, T]`, which are the gains of `Z₀` over `[s, s+T]` at every sample point (`flowGain_translate`),
have the moments of the gains of `Z₀` over `[0, T]` (Lemma 2.3(d) and the uniqueness of limits,
`integral_flowGain_translate`); in particular the same sizes and free energies
(`flowSize_translate`, `flowFreeEnergy_translate`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.TheoremCProof

variable {Ω : Type} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
theorem translate_zero_apply (Z : Flow Ω) (τ s t : ℝ) (ω : Ω) :
    translate τ 0 Z s t ω = Z (s + τ) (t + τ) ω := by
  simp only [translate, sub_zero]
  exact Measure.map_id

theorem isRandomFlow_translate {Z : Flow Ω} (hZ : IsRandomFlow Z) (τ : ℝ) :
    IsRandomFlow (translate τ 0 Z) where
  measurable s t := by
    have : translate τ 0 Z s t = Z (s + τ) (t + τ) := funext fun ω => translate_zero_apply Z τ s t ω
    rw [this]
    exact hZ.measurable _ _
  locallyFinite s t hst ω := by
    rw [translate_zero_apply]
    exact hZ.locallyFinite _ _ (by linarith) ω

omit [MeasurableSpace Ω] in
/-- The gains of the translated flow. -/
theorem flowGain_translate (Z : Flow Ω) (τ b T : ℝ) (x y : Plane) :
    flowGain (translate τ 0 Z) b 0 T x y = flowGain Z b τ (τ + T) x y := by
  funext ω
  have h1 : 0 + b + τ = τ + b := by ring
  have h2 : T - b + τ = τ + T - b := by ring
  have h3 : (0 + 2 * b < T) ↔ (τ + 2 * b < τ + T) := by constructor <;> intro h <;> linarith
  have h4 : τ + T - τ = T - 0 := by ring
  simp only [flowGain, flowKernel, translate_zero_apply, h1, h2, h3, h4]

/-- A limit in finite-dimensional law may be replaced by a family with the same laws. -/
theorem fddTendsto_of_sameFddLaw {J : Type*} {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)]
    {Pk : ∀ k, Measure (Ωk k)} [∀ k, IsProbabilityMeasure (Pk k)] {X : ∀ k, J → Ωk k → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y Y' : J → Ω → ℝ} (h : FddTendsto Pk X P Y)
    (hlaw : SameFddLaw P Y' P Y) (hY' : ∀ q, AEMeasurable (Y' q) P) : FddTendsto Pk X P Y' := by
  intro n j
  have h1 := h n j
  have hl := hlaw n j
  have hm : AEMeasurable (fun ω (i : Fin n) => Y' (j i) ω) P :=
    AEMeasurable.of_eval fun i => hY' (j i)
  refine ⟨h1.forall_aemeasurable, hm, ?_⟩
  have heq : (⟨P.map (fun ω (i : Fin n) => Y' (j i) ω), inferInstance⟩ :
      ProbabilityMeasure (Fin n → ℝ)) = ⟨P.map (fun ω (i : Fin n) => Y (j i) ω), inferInstance⟩ :=
    Subtype.ext hl
  rw [heq]
  exact h1.tendsto

variable {η : Mollifier} {v : ℕ → ℝ} {N : NoiseSequence} {P : Measure Ω} [IsProbabilityMeasure P]
  {Z₀ : Flow Ω}

omit [MeasurableSpace Ω] in
/-- The pairings of the translated flow are pairings of the flow. -/
theorem flowPairings_translate_zero (Z : Flow Ω) (τ : ℝ) (q : FlowTest) :
    flowPairings (translate τ 0 Z) q =
      flowPairings Z ⟨(q.1.1 + τ, q.1.2.1 + τ, q.1.2.2), by linarith [q.2]⟩ := by
  funext ω
  simp only [flowPairings, pairing, translate_zero_apply]

/-- The translated limit point is the limit of the same sequence. -/
theorem refSeqLimit_translate (h : Transfer.RefSeqLimit η v N P Z₀) (τ : ℝ) :
    Transfer.RefSeqLimit η v N P (translate τ 0 Z₀) :=
  ⟨h.1, h.2.1, isRandomFlow_translate h.2.2.1 τ,
    fddTendsto_of_sameFddLaw h.2.2.2 ((limitInvariance η Ω P Z₀ h.isRefLimitPoint).1 τ 0)
      fun q => by
        rw [flowPairings_translate_zero]
        exact LimitProps.aemeasurable_of_fddTendsto h.2.2.2 _⟩

theorem isRefLimitPoint_translate (hZ₀ : IsRefLimitPoint η P Z₀) (τ : ℝ) :
    IsRefLimitPoint η P (translate τ 0 Z₀) := by
  obtain ⟨v, N, h⟩ := Transfer.exists_refSeqLimit hZ₀
  exact (refSeqLimit_translate h τ).isRefLimitPoint

/-- **The moments of the gains over `[τ, τ+T]` are those over `[0, T]`.** -/
theorem integral_flowGain_translate (hZ₀ : IsRefLimitPoint η P Z₀) (τ : ℝ) (q : SmoothingTriple)
    (hq : q.1.2.1 = 0) (x y : Plane) (Ψ : ℝ → ℝ) (C₀ : ℝ) (n : ℕ) (hΨ : Continuous Ψ)
    (hb : ∀ g, |Ψ g| ≤ C₀ * (1 + |g| ^ n)) :
    ∫ ω, Ψ (flowGain Z₀ q.1.1 τ (τ + q.1.2.2) x y ω) ∂P =
      ∫ ω, Ψ (flowGain Z₀ q.1.1 q.1.2.1 q.1.2.2 x y ω) ∂P := by
  obtain ⟨v, N, h⟩ := Transfer.exists_refSeqLimit hZ₀
  have h' := refSeqLimit_translate h τ
  have hm := kernelLimit_partMoments.1 η v h.1 h.2.1 N Ω P Z₀ h.2.2.1 h.2.2.2 q x y Ψ C₀ n hΨ hb
  have hm' := kernelLimit_partMoments.1 η v h'.1 h'.2.1 N Ω P _ h'.2.2.1 h'.2.2.2 q x y Ψ C₀ n
    hΨ hb
  rw [hq] at hm hm' ⊢
  rw [flowGain_translate] at hm'
  exact tendsto_nhds_unique hm' hm

/-- The smoothing triple `(1, 0, T)`. -/
def tripleOne' (T : ℝ) (hT : 2 < T) : SmoothingTriple :=
  ⟨(1, 0, T), one_pos, by linarith⟩

theorem mean_translate (hZ₀ : IsRefLimitPoint η P Z₀) (τ T : ℝ) (hT : 2 < T) :
    ∫ ω, flowGain Z₀ 1 τ (τ + T) 0 0 ω ∂P = ∫ ω, flowGain Z₀ 1 0 T 0 0 ω ∂P :=
  integral_flowGain_translate hZ₀ τ (tripleOne' T hT) rfl 0 0 id 1 1 continuous_id
    fun g => by simp only [id, pow_one, one_mul]; linarith [abs_nonneg g]

theorem sq_mean_translate (hZ₀ : IsRefLimitPoint η P Z₀) (τ T : ℝ) (hT : 2 < T) :
    ∫ ω, (flowGain Z₀ 1 τ (τ + T) 0 0 ω) ^ 2 ∂P = ∫ ω, (flowGain Z₀ 1 0 T 0 0 ω) ^ 2 ∂P :=
  integral_flowGain_translate hZ₀ τ (tripleOne' T hT) rfl 0 0 (fun g => g ^ 2) 1 2
    (continuous_pow 2) fun g => by rw [abs_pow]; simp only [one_mul]; linarith [sq_nonneg |g|]

/-- **The size of the translated limit point.** -/
theorem flowSize_translate (hZ₀ : IsRefLimitPoint η P Z₀) (τ T : ℝ) :
    flowSize P (translate τ 0 Z₀) 1 T = flowSize P Z₀ 1 T := by
  unfold flowSize
  split_ifs with hT
  · rw [mul_one] at hT
    have hZ' := isRefLimitPoint_translate hZ₀ τ
    have h1 := Transfer.memLp_two_flowGain kernelLimit_partMoments hZ' (tripleOne' T hT) 0 0
    have h2 := Transfer.memLp_two_flowGain kernelLimit_partMoments hZ₀ (tripleOne' T hT) 0 0
    change MemLp (flowGain (translate τ 0 Z₀) 1 0 T 0 0) 2 P at h1
    change MemLp (flowGain Z₀ 1 0 T 0 0) 2 P at h2
    rw [variance_eq_sub h1, variance_eq_sub h2, flowGain_translate]
    simp only [Pi.pow_apply]
    rw [mean_translate hZ₀ τ T hT, sq_mean_translate hZ₀ τ T hT]
  · rfl

/-- **The free energy of the translated limit point.** -/
theorem flowFreeEnergy_translate (hZ₀ : IsRefLimitPoint η P Z₀) (τ : ℝ) {γ : ℝ}
    (hγ : Tendsto (fun T : ℝ => (∫ ω, flowGain Z₀ 1 0 T 0 0 ω ∂P) / T) atTop (𝓝 γ)) :
    Tendsto (fun T : ℝ => (∫ ω, flowGain (translate τ 0 Z₀) 1 0 T 0 0 ω ∂P) / T) atTop (𝓝 γ) ∧
      flowFreeEnergy P (translate τ 0 Z₀) 1 = γ := by
  have hev : (fun T : ℝ => (∫ ω, flowGain Z₀ 1 0 T 0 0 ω ∂P) / T) =ᶠ[atTop]
      fun T : ℝ => (∫ ω, flowGain (translate τ 0 Z₀) 1 0 T 0 0 ω ∂P) / T := by
    filter_upwards [eventually_gt_atTop 2] with T hT
    rw [flowGain_translate, mean_translate hZ₀ τ T hT]
  have ht := hγ.congr' hev
  exact ⟨ht, ht.limUnder_eq⟩

end KPZ.SHF.TheoremCProof
