module

public import KPZ.Statements.SHF.Polymer
public import KPZ.Proofs.SHF.Polymer.CM1.Prelimit
import KPZ.Proofs.SHF.Polymer.FixedGaps
import KPZ.Proofs.SHF.Tools.ApproxInLaw
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# (CM1) at limit points: the flow with gaps is Cauchy in `L²` as the gap tends to zero

Source: `paper-shf/sections/07-polymer.tex:13` ((CM1): "As `ς → 0`, `Z^{θ,ς}_{t_0,…,t_m}(Φ)`
converges in `L²` to `Z^θ_{t_0,…,t_m}(Φ)` …"), used at `07-polymer.tex:50` ("by (CM1),
`N^{*,ς}(ψ_i) → N^*(ψ_i)` in `L²` as `ς → 0`"), and its replacement for limit points (decision
to work with them): Corollary 3.5 (through (e.N.junction),
`07-polymer.tex:30-33`), the joint convergence in law of `(N^ς(ψ), N^{ς'}(ψ))` (Lemma 7.1 for two
gaps at once) and the lower semicontinuity of the `L²` norm under convergence in law.

Clark–Mian's flow at several times is not used: for a reference limit point `Z₀` the variables
`N^{*,ς}(ψ) = gapIntegral Z₀ b ς t ψ` are shown to be Cauchy in `L²(P)` as `ς → 0⁺`; their limit
(in probability) is the replacement of `N^*(ψ) = Z^{θ_*}_{t_0,…,t_m}(p_b ⊗ ψ ⊗ p_b)`, used by
the construction of the polymer (`PolymerExists.Stmt`).

Statements (not paper results with a printed label, so they are stated here, not in
`Statements/SHF/`; the bound is the paper's (e.N.junction) passed to the limit):
* `GapCauchy.partBound.Stmt`: for a constant `C = C(ρ)`, every reference limit point, `b > 0`,
  times with gaps `≥ Δ₀ > 0`, gaps `0 < ς, ς' ≤ min(2Δ₀/3, 2)` and bounded continuous `ψ`,
  `E[(N^{*,ς}(ψ) - N^{*,ς'}(ψ))²] ≤ 2 K² (1/(1 + log(2/ς)) + 1/(1 + log(2/ς'))) ‖p_b‖⁴_{L²} ‖ψ‖²_∞`,
  `K = C m e^{C(t_{m+1} - t_0)}` (there are `m + 1` intervals, the paper's `m`; Corollary 3.5's
  factor `m - 1` is our `m`);
* `GapCauchy.partCauchy.Stmt`: the qualitative form, for strictly increasing times: for every
  `ε > 0` there is `δ > 0` with `E[(N^{*,ς}(ψ) - N^{*,ς'}(ψ))²] ≤ ε` for `0 < ς, ς' < δ`;
* `GapCauchy.partMeasurable.Stmt`: each `N^{*,ς}(ψ)` is almost everywhere measurable.
The case `ψ = 1` (`N^{*,ς}(1)`) is the constant bounded continuous function.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF

/-- **(CM1) at reference limit points, quantitative.** See the module docstring. -/
@[expose] public def GapCauchy.partBound.Stmt : Prop :=
  ∀ η : Mollifier, ∃ C : ℝ, 0 < C ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z₀ : Flow Ω),
    IsRefLimitPoint η P Z₀ →
  ∀ (b : ℝ), 0 < b → ∀ (m : ℕ) (t : Fin (m + 2) → ℝ) (Δ₀ : ℝ), 0 < Δ₀ →
    (∀ i : Fin (m + 1), Δ₀ ≤ t i.succ - t i.castSucc) →
  ∀ ς ς' : ℝ, 0 < ς → ς ≤ 2 * Δ₀ / 3 → ς ≤ 2 → 0 < ς' → ς' ≤ 2 * Δ₀ / 3 → ς' ≤ 2 →
  ∀ ψ : (Fin (m + 2) → Plane) →ᵇ ℝ,
    ∫⁻ ω, ENNReal.ofReal ((gapIntegral Z₀ b ς t ψ ω - gapIntegral Z₀ b ς' t ψ ω) ^ 2) ∂P ≤
      ENNReal.ofReal (2 * (C * m * Real.exp (C * (t (Fin.last (m + 1)) - t 0))) ^ 2 *
        (1 / (1 + Real.log (2 / ς)) + 1 / (1 + Real.log (2 / ς'))) *
        (∫ x, heatKernel b x ^ 2) ^ 2 * ‖ψ‖ ^ 2)

/-- **(CM1) at reference limit points**: `ς ↦ N^{*,ς}(ψ)` is Cauchy in `L²` as `ς → 0⁺`. -/
@[expose] public def GapCauchy.partCauchy.Stmt : Prop :=
  ∀ (η : Mollifier) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ →
  ∀ (b : ℝ), 0 < b → ∀ (m : ℕ) (t : Fin (m + 2) → ℝ), StrictMono t →
  ∀ ψ : (Fin (m + 2) → Plane) →ᵇ ℝ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ ς ς' : ℝ, 0 < ς → ς < δ → 0 < ς' → ς' < δ →
      ∫⁻ ω, ENNReal.ofReal ((gapIntegral Z₀ b ς t ψ ω - gapIntegral Z₀ b ς' t ψ ω) ^ 2) ∂P ≤
        ENNReal.ofReal ε

/-- The gap integrals of a reference limit point are almost everywhere measurable. -/
@[expose] public def GapCauchy.partMeasurable.Stmt : Prop :=
  ∀ (η : Mollifier) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ →
  ∀ (b : ℝ), 0 < b → ∀ (m : ℕ) (t : Fin (m + 2) → ℝ), StrictMono t →
  ∀ ς : ℝ, 0 < ς → (∀ i : Fin (m + 1), ς < t i.succ - t i.castSucc) →
  ∀ ψ : (Fin (m + 2) → Plane) →ᵇ ℝ, AEMeasurable (gapIntegral Z₀ b ς t ψ) P

end KPZ.SHF

namespace KPZ.SHF.PolymerProof.CM1

section Fatou

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [HasOuterApproxClosed E]
  {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)] {Pk : ∀ k, Measure (Ωk k)}
  [∀ k, IsProbabilityMeasure (Pk k)] {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
  [IsProbabilityMeasure Q] {X : ∀ k, Ωk k → E} {Y : Ω' → E}

/-- **Fatou under convergence in law**, for a continuous `f ≥ 0` (the argument of
`FixedGaps.lean`, for values in any space). -/
theorem lintegral_le_liminf_of_tendsto (h : TendstoInDistribution X atTop Y Pk Q) {f : E → ℝ}
    (hf : Continuous f) (hf0 : 0 ≤ f) :
    ∫⁻ ω, ENNReal.ofReal (f (Y ω)) ∂Q ≤
      liminf (fun k => ∫⁻ ω, ENNReal.ofReal (f (X k ω)) ∂Pk k) atTop := by
  have hmY := h.aemeasurable_limit
  have hmX := h.forall_aemeasurable
  have hfm : Measurable fun g => ENNReal.ofReal (f g) :=
    ENNReal.measurable_ofReal.comp hf.measurable
  have key := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := Q.map Y) (μs := fun k => (Pk k).map (X k)) hf hf0 (fun G hG => by
      rw [Measure.map_apply_of_aemeasurable hmY hG.measurableSet]
      simp_rw [Measure.map_apply_of_aemeasurable (hmX _) hG.measurableSet]
      exact KPZ.SHF.TendstoInDistribution.measure_preimage_open_le_liminf h hG)
  rw [lintegral_map' hfm.aemeasurable hmY] at key
  simpa only [lintegral_map' hfm.aemeasurable (hmX _)] using key

end Fatou

/-- The equation in units of `R_*` with `v ≤ 1` lies in the window `𝔉(1)` (as
`Modulus.window_one_refCutoff`). -/
theorem window_refCutoff {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) : Window 1 (refCutoff v) v where
  d_pos := Real.exp_pos _
  v_pos := hv
  v_le := hv1
  log_le := by
    rw [one_div, Real.log_inv, refCutoff, Real.log_exp, neg_neg]
    have : (2 * Real.pi)⁻¹ * (2 * Real.pi / v) = 1 / v := by
      field_simp
    linarith

end KPZ.SHF.PolymerProof.CM1

namespace KPZ.SHF

open PolymerProof PolymerProof.CM1

/-- The gap integrals of a reference limit point are almost everywhere measurable. -/
public theorem gapCauchy_partMeasurable : GapCauchy.partMeasurable.Stmt := by
  intro η Ω _ P _ Z₀ hZ₀ b hb m t hmono ς hς hgap ψ
  obtain ⟨hZ, v, hvpos, -, N, hconv⟩ := hZ₀
  have hfdd := fddTendsto_gapIntegral (d := fun k => refCutoff (v k)) (fun k => Real.exp_pos _)
    (fun k => (hvpos k).le) hconv hZ hmono hb
  exact (measurable_pi_apply 0).comp_aemeasurable
    (hfdd 1 fun _ => (⟨ς, hς, hgap⟩, ψ)).aemeasurable_limit

/-- **(CM1) at reference limit points, quantitative.** -/
public theorem gapCauchy_partBound : GapCauchy.partBound.Stmt := by
  intro η
  obtain ⟨C, hC, hpre⟩ := lintegral_sq_gapIntegral_sub_le η
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ Z₀ hZ₀ b hb m t Δ₀ hΔ hgapΔ ς ς' hς hς1 hς2 hς' hς'1 hς'2 ψ
  obtain ⟨hZ, v, hvpos, hv0, N, hconv⟩ := hZ₀
  have hmono : StrictMono t := Fin.strictMono_iff_lt_succ.2 fun i => by linarith [hgapΔ i]
  have hgap : ∀ ς₀, ς₀ ≤ 2 * Δ₀ / 3 → ∀ i : Fin (m + 1), ς₀ < t i.succ - t i.castSucc :=
    fun ς₀ h i => by linarith [hgapΔ i]
  have hfdd := fddTendsto_gapIntegral (d := fun k => refCutoff (v k)) (fun k => Real.exp_pos _)
    (fun k => (hvpos k).le) hconv hZ hmono hb
  set j : Fin 2 → GapTest t := ![(⟨ς, hς, hgap ς hς1⟩, ψ), (⟨ς', hς', hgap ς' hς'1⟩, ψ)] with hj
  have hT := hfdd 2 j
  have hF := lintegral_le_liminf_of_tendsto hT (f := fun y : Fin 2 → ℝ => (y 0 - y 1) ^ 2)
    (by fun_prop) (fun y => sq_nonneg _)
  set B := 2 * junctionBound C b m (t (Fin.last (m + 1)) - t 0) ς ‖ψ‖ +
    2 * junctionBound C b m (t (Fin.last (m + 1)) - t 0) ς' ‖ψ‖ with hB
  have hev : ∀ᶠ k in atTop, ∫⁻ ω, ENNReal.ofReal
      (((fun i => gapIntegral (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) b (j i).1.1 t (j i).2
        ω) 0 -
        (fun i => gapIntegral (kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) b (j i).1.1 t (j i).2
          ω) 1) ^ 2) ∂N.P k ≤ ENNReal.ofReal B := by
    filter_upwards [hv0.eventually (gt_mem_nhds one_pos)] with k hk
    have hmA := fun i : Fin 2 => (measurable_pi_apply i).comp_aemeasurable
      (hT.forall_aemeasurable k)
    exact hpre _ _ (window_refCutoff (hvpos k) hk.le) (N.Ω k) (N.P k) (N.ξ k) (N.white k) b hb m t
      Δ₀ hΔ hgapΔ ς ς' hς hς1 hς2 hς' hς'1 hς'2 ψ (hmA 0) (hmA 1)
  refine (hF.trans (liminf_le_of_frequently_le' hev.frequently)).trans_eq ?_
  congr 1
  rw [hB]
  unfold junctionBound
  ring

/-- **(CM1) at reference limit points**: `ς ↦ N^{*,ς}(ψ)` is Cauchy in `L²` as `ς → 0⁺`. -/
public theorem gapCauchy_partCauchy : GapCauchy.partCauchy.Stmt := by
  intro η Ω _ P _ Z₀ hZ₀ b hb m t hmono ψ ε hε
  obtain ⟨C, hC, hbd⟩ := gapCauchy_partBound η
  -- The smallest gap.
  obtain ⟨Δ₀, hΔ, hgapΔ⟩ : ∃ Δ₀ : ℝ, 0 < Δ₀ ∧ ∀ i : Fin (m + 1), Δ₀ ≤ t i.succ - t i.castSucc :=
    ⟨Finset.univ.inf' Finset.univ_nonempty fun i : Fin (m + 1) => t i.succ - t i.castSucc,
      (Finset.lt_inf'_iff _).2 fun i _ => sub_pos.2 (hmono (Fin.castSucc_lt_succ (i := i))),
      fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  set A := 2 * (C * m * Real.exp (C * (t (Fin.last (m + 1)) - t 0))) ^ 2 *
    (∫ x, heatKernel b x ^ 2) ^ 2 * ‖ψ‖ ^ 2 with hA
  have hA0 : 0 ≤ A := by
    have := integral_nonneg (μ := (volume : Measure Plane)) fun x => sq_nonneg (heatKernel b x)
    positivity
  -- `A/(1 + log(2/ς)) ≤ ε/2` for `ς < 2 e^{-2A/ε}`.
  have key : ∀ ς : ℝ, 0 < ς → ς < 2 * Real.exp (-(2 * A / ε)) →
      A * (1 / (1 + Real.log (2 / ς))) ≤ ε / 2 := by
    intro ς h0 h1
    have hL : 2 * A / ε < Real.log (2 / ς) := by
      rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ h0]
      calc Real.exp (2 * A / ε) * ς < Real.exp (2 * A / ε) * (2 * Real.exp (-(2 * A / ε))) :=
            mul_lt_mul_of_pos_left h1 (Real.exp_pos _)
        _ = 2 := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hL0 : 0 ≤ Real.log (2 / ς) := le_trans (by positivity) hL.le
    have h2 : 2 * A < Real.log (2 / ς) * ε := (div_lt_iff₀ hε).1 hL
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨min (min (2 * Δ₀ / 3) 2) (2 * Real.exp (-(2 * A / ε))), by positivity, ?_⟩
  intro ς ς' hς hςδ hς' hς'δ
  simp only [lt_min_iff] at hςδ hς'δ
  refine (hbd Ω P Z₀ hZ₀ b hb m t Δ₀ hΔ hgapΔ ς ς' hς hςδ.1.1.le hςδ.1.2.le hς' hς'δ.1.1.le
    hς'δ.1.2.le ψ).trans (ENNReal.ofReal_le_ofReal ?_)
  have he : 2 * (C * m * Real.exp (C * (t (Fin.last (m + 1)) - t 0))) ^ 2 *
      (1 / (1 + Real.log (2 / ς)) + 1 / (1 + Real.log (2 / ς'))) *
      (∫ x, heatKernel b x ^ 2) ^ 2 * ‖ψ‖ ^ 2 =
      A * (1 / (1 + Real.log (2 / ς))) + A * (1 / (1 + Real.log (2 / ς'))) := by
    rw [hA]
    ring
  rw [he]
  linarith [key ς hς hςδ.2, key ς' hς' hς'δ.2]

end KPZ.SHF
