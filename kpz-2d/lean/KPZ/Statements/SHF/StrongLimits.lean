module

public import KPZ.Statements.SHF.Transfer
public import KPZ.Defs.SHF.Landscape

/-!
# Statements: limits of the flow at large times (SHF paper, Section 7.3 and Theorem F)

Source: `paper-shf/sections/07-polymer.tex:135-154` (Lemma 7.3 `l.approx`, Lemma 7.4
`l.modulus`), `01-introduction.tex:293-314` ((e.L.star), Theorem F `t.lim`).

Conventions. `𝓛^{*,T} = flowLandscape P Z₀ T` for a reference limit point `Z₀`,
`𝓛^θ = flowLandscapeAt η θ P Z`, `𝓛^{v,T}`, `𝓛^{v,T,L} = mollifiedLandscape …`, all as elements
of `KernelSlice = C(ℝ² × ℝ², ℝ)` (locally uniform convergence). Strong limits are
`KPZ.IsStrongLimit η 1` (Section 11, `ALstrong` Theorem 8.1, window constant `V = 1`).

Departures from print:
* Theorem F: for every reference limit point `Z₀`; the subsequence and the strong limit depend on
  `Z₀`. The `𝓛^θ` part is stated with the same subsequence and the same strong limit (the two
  differ by `log T_k / A_*(T_k) → 0`), for the dilations `dilate (R_*(θ_k)) Z₀`.
* "Consequently every limit `𝓛` in (a) has the properties of `ALstrong` Theorems 8.1 and C" is
  Section 11 applied to `IsStrongLimit`, and is not restated.
* Lemma 7.3(i): "in probability" for random elements of a Polish space is written as the
  convergence in law of the pair (torus, plane) to the pair (plane, plane), which is equivalent.
  The noises are coupled as in (O3), through the conclusion of `Foundations.CellCoupling`: the
  restricted masses on `B_{L/4}` agree almost surely.
* Lemma 7.3(ii): along sequences `v_k → 0` along which the kernels converge to `Z₀`.
* Lemma 7.4: `limsup_{T→∞} ‖Ω^{*,T}‖_p ≤ C(p,n) q² τ^{δ/4}` is written: for every `ε > 0`,
  for large `T`, a random variable dominating the supremum has `L^p` norm at most
  `C(p,n) q² τ^{δ/4} + ε`. The exponent `δ` is that of Proposition 2.4 (a number in `(0, 1/4)`
  depending on `ρ`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF

/-- **Lemma 7.3(i).** For fixed `v ∈ (0, 1]`, `T` and times, with the torus noises of sides
`L_j → ∞` coupled with the plane noise (restricted masses on `B_{L_j/4}` agree almost surely),
`𝓛^{v,T,L_j}_𝐭 → 𝓛^{v,T}_𝐭` in probability in `C(ℝ⁴)^n`. -/
def TwoApprox.partTorus.Stmt : Prop :=
  ∀ (η : Mollifier) (v T : ℝ), 0 < v → v ≤ 1 → 0 < T →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
  ∀ (L : ℕ → ℝ), Tendsto L atTop atTop → (∀ j, 8 ≤ L j) →
  ∀ (ξL : ∀ j, NoiseSpace (ENNReal.ofReal (L j)) → Ω → ℝ),
    (∀ j, IsRegularWhiteNoise (ENNReal.ofReal (L j)) (ξL j) P) →
    (∀ j (s t : ℝ), s < t → ∀ I : Set ℝ, IsActiveSet I → ∀ x y : Plane,
      restrictedMass η (refCutoff v) v (ξL j) I s t (Kernel.const Ω (Measure.dirac (x, y)))
          (Metric.closedBall 0 (L j / 4)) =ᵐ[P]
        restrictedMass η (refCutoff v) v ξ I s t (Kernel.const Ω (Measure.dirac (x, y)))
          (Metric.closedBall 0 (L j / 4))) →
  ∀ (n : ℕ) (st : Fin n → OrderedTimes),
    TendstoInDistribution
      (fun j ω => ((fun i => mollifiedLandscape η (refCutoff v) v P ξ (ξL j) T (st i) ω),
        fun i => mollifiedLandscape η (refCutoff v) v P ξ ξ T (st i) ω)) atTop
      (fun ω => ((fun i => mollifiedLandscape η (refCutoff v) v P ξ ξ T (st i) ω),
        fun i => mollifiedLandscape η (refCutoff v) v P ξ ξ T (st i) ω)) (fun _ => P) P

/-- **Lemma 7.3(ii).** Along strengths `v_k → 0` along which the kernels converge to `Z₀`,
`𝓛^{v_k,T}_𝐭 → 𝓛^{*,T}_𝐭` in law in `C(ℝ⁴)^n`, for fixed `T > 0` and times. -/
def TwoApprox.partFlow.Stmt : Prop :=
  ∀ (η : Mollifier) (v : ℕ → ℝ), (∀ k, 0 < v k) → Tendsto v atTop (𝓝 0) →
  ∀ (N : NoiseSequence) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ →
    FlowTendsto N.P (fun k => kernelFlow η (refCutoff (v k)) (v k) (N.ξ k)) P Z₀ →
  ∀ (T : ℝ), 0 < T → ∀ (n : ℕ) (st : Fin n → OrderedTimes),
    TendstoInDistribution
      (fun k ω i => mollifiedLandscape η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) (N.ξ k) T
        (st i) ω) atTop
      (fun ω i => flowLandscape P Z₀ T (st i) ω) N.P P

/-- **Lemma 7.4 (Modulus of continuity).** For integers `n ≥ 1`, `q ≥ 1`, `1 ≤ p < ∞`, `s < t`,
`s' < t'` with `1/n ≤ t - s ≤ n` and `|s - s'| + |t - t'| ≤ τ ≤ 1/(2n)`, the supremum `Ω^{*,T}` of
`|𝓛^{*,T}_{s,t}(x,y) - 𝓛^{*,T}_{s',t'}(x',y')|` over `x, y, x', y' ∈ B_q` with
`|x - x'| + |y - y'| ≤ τ` satisfies `limsup_{T→∞} ‖Ω^{*,T}‖_p ≤ C(p,n) q² τ^{δ/4}`, for every
reference limit point. -/
def Modulus.Stmt : Prop :=
  ∀ η : Mollifier, ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ ∃ C : ℝ → ℕ → ℝ, (∀ p n, 0 < C p n) ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z₀ : Flow Ω),
    IsRefLimitPoint η P Z₀ →
  ∀ (n : ℕ) (q p τ : ℝ), 1 ≤ n → 1 ≤ q → 1 ≤ p → 0 < τ → τ ≤ 1 / (2 * n) →
  ∀ st st' : OrderedTimes, 1 / (n : ℝ) ≤ st.1.2 - st.1.1 → st.1.2 - st.1.1 ≤ n →
    |st.1.1 - st'.1.1| + |st.1.2 - st'.1.2| ≤ τ →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∃ M : Ω → ℝ,
    (∀ᵐ ω ∂P, ∀ x y x' y' : Plane, ‖x‖ ≤ q → ‖y‖ ≤ q → ‖x'‖ ≤ q → ‖y'‖ ≤ q →
      ‖x - x'‖ + ‖y - y'‖ ≤ τ →
      |flowLandscape P Z₀ T st ω (x, y) - flowLandscape P Z₀ T st' ω (x', y')| ≤ M ω) ∧
    eLpNorm M (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C p n * q ^ 2 * τ ^ (δ / 4) + ε)

/-- **Theorem F (Limits of the flow at large times are strong limits).** For every reference
limit point `Z₀` and every `T_k → ∞` there are a subsequence `φ` and a strong limit `(𝓛, h)` of
`ALstrong` such that
(a) for every finite list of `s_i < t_i`, `(𝓛^{*,T_{φ k}}_{s_i,t_i})_i → (𝓛_{s_i,t_i})_i` in law,
locally uniformly on `ℝ² × ℝ²`, and the same for `𝓛^{θ_{φ k}}` with `θ_k = θ_* + log T_k`;
(b) `A_*(t T_{φ k})/A_*(T_{φ k}) → Var[𝓛_{0,t}(0,0)]^{1/2}` for every `t > 0`. -/
def TheoremF.Stmt : Prop :=
  ∀ (η : Mollifier) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ →
  ∀ T : ℕ → ℝ, Tendsto T atTop atTop →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (W : Ω' → Landscape × LimitHeight), IsStrongLimit η 1 P' W ∧
      (∀ (n : ℕ) (st : Fin n → OrderedTimes),
        TendstoInDistribution (fun k ω i => flowLandscape P Z₀ (T (φ k)) (st i) ω) atTop
          (fun ω i => kernelSlice (W ω).1 (st i)) (fun _ => P) P' ∧
        TendstoInDistribution
          (fun k ω i => flowLandscapeAt η (thetaStar η + Real.log (T (φ k))) P
            (dilate (unitLength η (thetaStar η + Real.log (T (φ k)))) Z₀) (st i) ω) atTop
          (fun ω i => kernelSlice (W ω).1 (st i)) (fun _ => P) P') ∧
      ∀ (t : ℝ) (ht : 0 < t),
        Tendsto (fun k => flowSize P Z₀ 1 (t * T (φ k)) / flowSize P Z₀ 1 (T (φ k))) atTop
          (𝓝 (limitSize P' (fun ω => (W ω).1) t ht))

end KPZ.SHF
