module

public import KPZ.Statements.SHF.Fluctuations

/-!
# Statements: the free energy of the flow and of the mollified equation (SHF paper)

Source: `paper-shf/sections/01-introduction.tex:232-249` (Theorem D `t.D`),
`01-introduction.tex:252-264` ((e.BCT), Corollary 1.2 `c.BCT`), `06-fluctuations.tex:222-234`
(Theorem 6.3 `t.moll`).

Conventions as in `KPZ.Statements.SHF.Fluctuations`. For a reference limit point `Z₀`, the flow of
parameter `θ` is `dilate (R_*(θ)) Z₀`, and `γ₀ = gammaZero η θ_* P Z₀ = γ_* e^{c_ρ}` (e.gamma0).

Departures from print:
* Theorem D: "`γ₀` is well defined" is: for every reference limit point `Z₀` the limit defining
  `γ₀` exists (part (a)) and is the same number read at every `θ` from `dilate (R_*(θ)) Z₀`;
  `γ₀ < 0`. "It does not depend on the mollifier" needs (T1) and is
  `KPZ.SHF.Tsai.mollifierIndependence.Stmt`, as is the full (e.D.exchange)
  (`KPZ.SHF.Tsai.exchange.Stmt`); here (e.D.exchange) holds along every sequence `v_k → 0` along
  which the kernels converge to `Z₀` (`TheoremD.partExchange.Stmt`).
* Corollary 1.2: `𝒵^ϑ_t(B) = Z^θ_{0,t/2}(B × ℝ²)` with `θ = ϑ - γ_E + log 2` is taken as the
  definition of BCT's flow for a limit point; the identification with the flow of Berger,
  Caravenna and Turchi needs (T1) and their characterisation.
* Theorem 6.3(c): along sequences as above (`MollifiedFreeEnergy.partAsymptotics.Stmt`); the
  limit over all `v → 0` is `KPZ.SHF.Tsai.velocityLimit.Stmt`.
* "In every `L^p`" is `‖X_T/T - p‖_p → 0` for every `p ≥ 1`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF

/-- **Theorem D (Free energy of the flow)**, parts (a)-(d) and "well defined and negative", with
constants depending only on `ρ` and serving every reference limit point. -/
def TheoremD.Stmt : Prop :=
  ∀ η : Mollifier, ∃ C T₀ : ℝ, 0 < C ∧ ∃ Cp : ℝ → ℝ, (∀ p, 0 < Cp p) ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z₀ : Flow Ω),
    IsRefLimitPoint η P Z₀ →
    let γ₀ := gammaZero η (thetaStar η) P Z₀
    γ₀ < 0 ∧
    ∀ θ : ℝ,
      let Z := dilate (unitLength η θ) Z₀
      let R2 := unitLength η θ ^ 2
      let A := flowSize P Z R2
      let G : ℝ → Ω → ℝ := fun T => flowGain Z R2 0 T 0 0
      gammaZero η θ P Z = γ₀ ∧
      -- (a)
      (∀ b p : ℝ, 0 < b → 1 ≤ p →
        Tendsto (fun T => eLpNorm (fun ω => flowGain Z b 0 T 0 0 ω / T - γ₀ * Real.exp θ)
          (ENNReal.ofReal p) P) atTop (𝓝 0)) ∧
      -- (b)
      (∀ T : ℝ, 2 * R2 < T →
        -C ≤ γ₀ * Real.exp θ * T - ∫ ω, G T ω ∂P ∧
        γ₀ * Real.exp θ * T - ∫ ω, G T ω ∂P ≤ C * min (A T) ((T / R2) ^ (3 / 5 : ℝ)) ∧
        ∀ p : ℝ, 1 ≤ p → eLpNorm (fun ω => G T ω - γ₀ * Real.exp θ * T) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Cp p * A T)) ∧
      -- (c)
      (∀ T z : ℝ, T₀ * R2 ≤ T → 0 ≤ z →
        ENNReal.ofReal (Real.exp (-C * (1 + z) ^ 2)) ≤
          P {ω | γ₀ * Real.exp θ * T + z * A T ≤ G T ω}) ∧
      -- (d)
      ∀ d p : ℝ, 0 < d → 1 ≤ p →
        Tendsto (fun t => eLpNorm (fun ω => diskLog Z t (d * Real.sqrt t) ω / t -
          γ₀ * Real.exp θ) (ENNReal.ofReal p) P) atTop (𝓝 0)

/-- **Theorem D, (e.D.exchange) along a sequence.** Along strengths `v_k → 0` along which the
kernels in units of `R_*` converge to `Z₀`: `γ(v_k) → γ₀ e^{-c_ρ}`, and
`lim_{T→∞} lim_k E[G_T]/T = γ₀ e^{-c_ρ}`. -/
def TheoremD.partExchange.Stmt : Prop :=
  ∀ (η : Mollifier) (v : ℕ → ℝ), (∀ k, 0 < v k) → Tendsto v atTop (𝓝 0) →
  ∀ (N : NoiseSequence) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ →
    FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P Z₀ →
    let γ := gammaZero η (thetaStar η) P Z₀ * Real.exp (-tuningConst η)
    Tendsto (fun k => velocity η (refCutoff (v k)) (v k) (N.P k) (N.ξ k)) atTop (𝓝 γ) ∧
    ∃ e : ℝ → ℝ, (∀ T, Tendsto (fun k => meanHeight η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) T / T)
      atTop (𝓝 (e T))) ∧ Tendsto e atTop (𝓝 γ)

/-- **Corollary 1.2 (Large disks).** For a reference limit point `Z₀`, `γ₀` as above,
`c_# = ½|γ₀|e^{-γ_E}` and `𝒵^ϑ_t(B) = Z^θ_{0,t/2}(B × ℝ²)` with `θ = ϑ - γ_E + log 2`
((e.BCT)): for every `c > c_#` and `0 < δ' < 2(c - c_#)` there is `C` such that
`P[𝒵^ϑ_t(B_{e^{c t e^ϑ} √t}) ≥ t e^{δ' t e^ϑ}] ≥ 1 - C(t e^ϑ)^{-1/2}` whenever `t e^ϑ ≥ C`. -/
def LargeDisks.Stmt : Prop :=
  ∀ (η : Mollifier) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ →
    let γ₀ := gammaZero η (thetaStar η) P Z₀
    let cs := |γ₀| * Real.exp (-Real.eulerMascheroniConstant) / 2
    ∀ c δ' : ℝ, cs < c → 0 < δ' → δ' < 2 * (c - cs) → ∃ C : ℝ,
    ∀ ϑ t : ℝ, 0 < t → C ≤ t * Real.exp ϑ →
      let θ := ϑ - Real.eulerMascheroniConstant + Real.log 2
      let Z := dilate (unitLength η θ) Z₀
      ENNReal.ofReal (1 - C * (t * Real.exp ϑ) ^ (-(1 / 2 : ℝ))) ≤
        P {ω | ENNReal.ofReal (t * Real.exp (δ' * t * Real.exp ϑ)) ≤
          Z 0 (t / 2) ω (Metric.closedBall (0 : Plane)
            (Real.exp (c * t * Real.exp ϑ) * Real.sqrt t) ×ˢ Set.univ)}

/-- The three variables `P^pp_T, P^pl_T, P^fl_T` of (e.E.P). -/
def freeEnergyVariable (i : Fin 3) (η : Mollifier) (d v : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (T : ℝ) (ω : Ω) : ℝ :=
  ![pointToPoint η d v ξ T ω, pointToPlane η d v ξ T ω, flatToPoint η d v ξ T ω] i

/-- **Theorem 6.3(a), (b), (d) (Free energy of the mollified equation).** With the smoothing
length one and `p_ρ(v) = γ(v) e^{-4π/v}` (`γ(v)` the free energy in units of `R_*`):
(a) for every `v > 0` each `P_T/T → p_ρ(v)` in every `L^p` and almost surely along the integers;
for `0 < v ≤ V` and `T ≥ 2e^{4π/v}`, `‖P_T - p_ρ(v) T‖_p ≤ C(p)(1/v + A_v(T e^{-4π/v}))`, and
`A_v(S) ≤ C S^{1/2-δ}`;
(b) `-C e^{-4π/v} ≤ p_ρ(v) ≤ -c e^{-4π/v}` for `0 < v ≤ V`;
(d) for the smoothing length `ε` the three limits exist and equal `ε^{-2} p_ρ(v)`. -/
def MollifiedFreeEnergy.Stmt : Prop :=
  (∀ (η : Mollifier) (v ε : ℝ), 0 < v → 0 < ε →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      let pρ := velocity η (refCutoff v) v P ξ * Real.exp (-(4 * Real.pi / v))
      ∀ i : Fin 3,
        (∀ p : ℝ, 1 ≤ p → Tendsto (fun T => eLpNorm (fun ω =>
          freeEnergyVariable i η ε v ξ T ω / T - (ε ^ 2)⁻¹ * pρ) (ENNReal.ofReal p) P)
            atTop (𝓝 0)) ∧
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => freeEnergyVariable i η ε v ξ n ω / n) atTop
          (𝓝 ((ε ^ 2)⁻¹ * pρ))) ∧
  ∀ (η : Mollifier) (V : ℝ), 0 < V → ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧
    ∃ Cp : ℝ → ℝ, (∀ p, 0 < Cp p) ∧
    ∀ v : ℝ, 0 < v → v ≤ V →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      let pρ := velocity η (refCutoff v) v P ξ * Real.exp (-(4 * Real.pi / v))
      let A := twoEndedGrowthSize η (refCutoff v) v P ξ
      (∀ (i : Fin 3) (T p : ℝ), 2 * Real.exp (4 * Real.pi / v) ≤ T → 1 ≤ p →
        eLpNorm (fun ω => freeEnergyVariable i η 1 v ξ T ω - pρ * T) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Cp p * (1 / v + A (T * Real.exp (-(4 * Real.pi / v)))))) ∧
      (∀ S : ℝ, 2 ≤ S → A S ≤ C * S ^ (1 / 2 - δ)) ∧
      -C * Real.exp (-(4 * Real.pi / v)) ≤ pρ ∧ pρ ≤ -c * Real.exp (-(4 * Real.pi / v))

/-- **Theorem 6.3(c) along a sequence.** Along strengths `v_k → 0` along which the kernels in
units of `R_*` converge to `Z₀`, `p_ρ(v_k) e^{4π/v_k} → γ₀ e^{-c_ρ}`. -/
def MollifiedFreeEnergy.partAsymptotics.Stmt : Prop :=
  ∀ (η : Mollifier) (v : ℕ → ℝ), (∀ k, 0 < v k) → Tendsto v atTop (𝓝 0) →
  ∀ (N : NoiseSequence) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ →
    FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P Z₀ →
    Tendsto (fun k => velocity η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) *
        Real.exp (-(4 * Real.pi / v k)) * Real.exp (4 * Real.pi / v k)) atTop
      (𝓝 (gammaZero η (thetaStar η) P Z₀ * Real.exp (-tuningConst η)))

end KPZ.SHF
