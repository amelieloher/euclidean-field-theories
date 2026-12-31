module

public import KPZ.Proofs.SHF.Polymer.ProductLaw
import KPZ.Proofs.SHF.Tools.ApproxInLaw
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Theorem E(a), Step 1: products of pieces with different numbers of factors, jointly

Source: `paper-shf/sections/07-polymer.tex:39-45` (proof of Lemma 7.1) and `07:47-51` (Step 1 of
Theorem E(a), where the kernel `K^1_{0,T}(0,0) = N^0(1)` is used jointly with the gap integrals).

`fddTendsto_piecesIntegral` (`Polymer/ProductLaw.lean`) gives the joint convergence in law of the
integrals of compactly supported tests against `⊗_{i<r} Z_{I_i}` for a fixed number `r` of
factors. Step 1 of Theorem E(a) needs the kernel `K^{Z,1}_{0,T}(0,0)` (one factor, the piece
`Z_{1,T-1}`) jointly with the gap integrals `N^ς(ψ)` (`m + 1` factors). The proof of
`fddTendsto_piecesIntegral` is the same for an index that carries its own number of factors: this
file repeats it for the index `Σ r, PiecesTest r` (`fddTendsto_piecesIntegralSigma`). The private
helpers of `ProductLaw.lean` are copied, not moved.
-/

open MeasureTheory Filter Topology
open scoped ENNReal CompactlySupported

namespace KPZ.SHF.TheoremEProof

open PolymerProof

section Helpers

/-- A copy of `PolymerProof.aemeasurable_repr` (private there). -/
theorem aemeasurable_repr' {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} {n : ℕ}
    {Ψ : (Fin n → ℝ) → ℝ} (hΨ : Continuous Ψ) {V : Fin n → Ω₀ → ℝ}
    (hV : ∀ l, AEMeasurable (V l) μ) : AEMeasurable (fun ω => Ψ (fun l => V l ω)) μ :=
  hΨ.measurable.comp_aemeasurable (AEMeasurable.of_eval hV)

/-- A copy of `PolymerProof.approx_of_le` (private there). -/
theorem approx_of_le' {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {X : ℕ → Ω₀ → ℝ} {Y W : Ω₀ → ℝ} (hX : ∀ M, AEMeasurable (X M) μ)
    (hle : ∀ᵐ ω ∂μ, ∀ M : ℕ, |X M ω - Y ω| ≤ 1 / (M + 1) * W ω) :
    AEMeasurable Y μ ∧ ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ M in atTop,
      μ {ω | δ ≤ |X M ω - Y ω|} ≤ ENNReal.ofReal ε := by
  have htends : ∀ᵐ ω ∂μ, Tendsto (fun M : ℕ => X M ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [hle] with ω hω
    have h0 : Tendsto (fun M : ℕ => 1 / ((M : ℝ) + 1) * W ω) atTop (𝓝 (0 * W ω)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _
    rw [zero_mul] at h0
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun M => dist_nonneg) (fun M => ?_) h0)
    rw [Real.dist_eq]
    exact hω M
  have hY : AEMeasurable Y μ := aemeasurable_of_tendsto_metrizable_ae' hX htends
  refine ⟨hY, fun δ hδ ε hε => ?_⟩
  have hm := tendstoInMeasure_of_tendsto_ae (fun M => (hX M).aestronglyMeasurable) htends
  have := (tendsto_order.1 (tendstoInMeasure_iff_dist.1 hm δ hδ)).2 _ (ENNReal.ofReal_pos.2 hε)
  filter_upwards [this] with M hM
  simpa only [Real.dist_eq] using hM.le

/-- A copy of `PolymerProof.bound_repr` (private there). -/
theorem bound_repr' {r : ℕ} {Ω₀ : Type*} (Z₀ : Flow Ω₀) (ω : Ω₀) (I : Fin r → TimeInterval)
    {F : (Fin r → Plane × Plane) → ℝ} (hF : Continuous F ∧ HasCompactSupport F)
    {G : (Fin r → Plane × Plane) → ℝ} (hG : G ∈ prodSpan r) {χ : C_c(Plane × Plane, ℝ)} {ε : ℝ}
    (hle : ∀ z, |F z - G z| ≤ ε * prodTest (fun _ => χ) z) {n : ℕ}
    {q : Fin n → Fin r × C_c(Plane × Plane, ℝ)} {Ψ : (Fin n → ℝ) → ℝ}
    (hΨ : ∀ μ : Fin r → Measure (Plane × Plane), (∀ i, IsLocallyFiniteMeasure (μ i)) →
      ∫ z, G z ∂(Measure.pi μ) = Ψ (fun l => ∫ x, (q l).2 x ∂(μ (q l).1)))
    (hlf : ∀ i, IsLocallyFiniteMeasure (Z₀ (I i).1.1 (I i).1.2 ω)) :
    |Ψ (fun l => flowPairings Z₀ (pieceTest I (q l)) ω) - ∫ z, F z ∂(piecesMeasure Z₀ I ω)| ≤
      ε * ∏ i, flowPairings Z₀ (pieceTest I (i, χ)) ω := by
  have e := hΨ (fun i => Z₀ (I i).1.1 (I i).1.2 ω) hlf
  have hb := abs_integral_sub_le (μ := fun i => Z₀ (I i).1.1 (I i).1.2 ω) hF hG hle
  have e' : Ψ (fun l => flowPairings Z₀ (pieceTest I (q l)) ω) =
      ∫ z, G z ∂(Measure.pi fun i => Z₀ (I i).1.1 (I i).1.2 ω) := e.symm
  rw [e', abs_sub_comm]
  exact hb

end Helpers

variable {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)] {Pk : ∀ k, Measure (Ωk k)}
  [∀ k, IsProbabilityMeasure (Pk k)] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Zk : ∀ k, Flow (Ωk k)} {Z : Flow Ω}

/-- The integrals of compactly supported tests against products of pieces, the index carrying
its number of factors. -/
@[expose] public noncomputable def piecesIntegralSigma {Ω₀ : Type*} (Z₀ : Flow Ω₀)
    (j : Σ r, PiecesTest r) (ω : Ω₀) : ℝ :=
  piecesIntegral Z₀ j.2 ω

/-- **The integrals of compactly supported continuous tests against products of pieces, with any
numbers of factors, converge jointly in finite-dimensional law** (the proof of
`fddTendsto_piecesIntegral`, for the index `Σ r, PiecesTest r`). -/
public theorem fddTendsto_piecesIntegralSigma (hconv : FlowTendsto Pk Zk P Z)
    (hZ : ∀ s t, s < t → ∀ ω, IsLocallyFiniteMeasure (Z s t ω))
    (hZk : ∀ k s t, s < t → ∀ᵐ ω ∂Pk k, IsLocallyFiniteMeasure (Zk k s t ω)) :
    FddTendsto Pk (fun k => piecesIntegralSigma (Zk k)) P (piecesIntegralSigma Z) := by
  choose χ hχ0 hG using fun j : Σ r, PiecesTest r => exists_prodSpan_approx j.2.2.2.1 j.2.2.2.2
  choose G hGmem hGle using fun (j : Σ r, PiecesTest r) (M : ℕ) =>
    hG j (1 / ((M : ℝ) + 1)) (by positivity)
  choose n q Ψ hΨc hΨ using fun (j : Σ r, PiecesTest r) (M : ℕ) => exists_integral_repr (hGmem j M)
  set X : ℕ → ∀ k, (Σ r, PiecesTest r) → Ωk k → ℝ := fun M k j ω =>
    Ψ j M (fun l => flowPairings (Zk k) (pieceTest j.2.1 (q j M l)) ω) with hXdef
  set X' : ℕ → (Σ r, PiecesTest r) → Ω → ℝ := fun M j ω =>
    Ψ j M (fun l => flowPairings Z (pieceTest j.2.1 (q j M l)) ω) with hX'def
  set W : ∀ k, (Σ r, PiecesTest r) → Ωk k → ℝ := fun k j ω =>
    ∏ i, flowPairings (Zk k) (pieceTest j.2.1 (i, χ j)) ω with hWdef
  set W' : (Σ r, PiecesTest r) → Ω → ℝ := fun j ω =>
    ∏ i, flowPairings Z (pieceTest j.2.1 (i, χ j)) ω with hW'def
  have hmeas : ∀ q : FlowTest, (∀ k, AEMeasurable (flowPairings (Zk k) q) (Pk k)) ∧
      AEMeasurable (flowPairings Z q) P := fun q => by
    have h := hconv 1 fun _ => q
    exact ⟨fun k => (measurable_pi_apply 0).comp_aemeasurable (h.forall_aemeasurable k),
      (measurable_pi_apply 0).comp_aemeasurable h.aemeasurable_limit⟩
  have hXm : ∀ M k j, AEMeasurable (X M k j) (Pk k) := fun M k j =>
    aemeasurable_repr' (hΨc j M) fun l => (hmeas _).1 k
  have hX'm : ∀ M j, AEMeasurable (X' M j) P := fun M j =>
    aemeasurable_repr' (hΨc j M) fun l => (hmeas _).2
  have hlimit : ∀ j, AEMeasurable (piecesIntegralSigma Z j) P ∧ ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ,
      0 < ε → ∀ᶠ M in atTop, P {ω | δ ≤ |X' M j ω - piecesIntegralSigma Z j ω|} ≤
        ENNReal.ofReal ε :=
    fun j => approx_of_le' (W := W' j) (fun M => hX'm M j) (ae_of_all _ fun ω M =>
      bound_repr' Z ω j.2.1 j.2.2.2 (hGmem j M) (hGle j M) (hΨ j M)
        (fun i => hZ _ _ (j.2.1 i).2 ω))
  have hlf : ∀ k (j : Σ r, PiecesTest r), ∀ᵐ ω ∂Pk k,
      ∀ i, IsLocallyFiniteMeasure (Zk k (j.2.1 i).1.1 (j.2.1 i).1.2 ω) :=
    fun k j => ae_all_iff.2 fun i => hZk k _ _ (j.2.1 i).2
  have hprelimit : ∀ k j, AEMeasurable (piecesIntegralSigma (Zk k) j) (Pk k) := fun k j =>
    (approx_of_le' (W := W k j) (fun M => hXm M k j) (by
      filter_upwards [hlf k j] with ω hω
      exact fun M => bound_repr' (Zk k) ω j.2.1 j.2.2.2 (hGmem j M) (hGle j M) (hΨ j M) hω)).1
  refine fddTendsto_of_approx X X' (fun k => piecesIntegralSigma (Zk k)) (piecesIntegralSigma Z)
    (fun M => fddTendsto_of_repr hconv (fun j => n j M) (fun j l => pieceTest j.2.1 (q j M l))
      (fun j => Ψ j M) (fun j => hΨc j M)) ?_ ?_ hprelimit
  · refine fddTendsto_of_approx (fun _ _ => piecesIntegralSigma Z) (fun _ => piecesIntegralSigma Z)
      X' (piecesIntegralSigma Z) (fun _ => fddTendsto_self fun j => (hlimit j).1)
      (fddTendsto_self fun j => (hlimit j).1) ?_ (fun M j => hX'm M j)
    intro j δ hδ ε hε
    refine Eventually.of_forall fun _ => ?_
    filter_upwards [(hlimit j).2 δ hδ ε hε] with M hM
    simpa only [abs_sub_comm] using hM
  · intro j δ hδ ε hε
    have hW : TendstoInDistribution (fun k ω => W k j ω) atTop (fun ω => W' j ω) Pk P := by
      have h := (hconv j.1 fun i => pieceTest j.2.1 (i, χ j)).continuous_comp
        (g := fun v : Fin j.1 → ℝ => ∏ i, v i)
        (continuous_finsetProd _ fun i _ => continuous_apply i)
      exact h
    obtain ⟨R, hR⟩ := exists_tight hW hε
    have hM : ∀ᶠ M : ℕ in atTop, R ≤ δ * ((M : ℝ) + 1) := by
      have : Tendsto (fun M : ℕ => δ * ((M : ℝ) + 1)) atTop atTop :=
        Tendsto.const_mul_atTop hδ (tendsto_atTop_add_const_right _ 1
          tendsto_natCast_atTop_atTop)
      exact this.eventually_ge_atTop R
    filter_upwards [hM] with M hMR
    filter_upwards [hR] with k hk
    refine le_trans (measure_mono_ae ?_) hk
    filter_upwards [hlf k j] with ω hω hδω
    have hb := bound_repr' (Zk k) ω j.2.1 j.2.2.2 (hGmem j M) (hGle j M) (hΨ j M) hω
    have h1 : δ ≤ 1 / ((M : ℝ) + 1) * W k j ω := hδω.trans hb
    have hpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos] at h1
    linarith

end KPZ.SHF.TheoremEProof
