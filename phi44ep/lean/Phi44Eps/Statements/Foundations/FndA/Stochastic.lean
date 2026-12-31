module

public import Phi44Eps.Defs.P1a.Scaling
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Process.Filtration

/-!
# Background: Gaussian processes, Itô's formula in the mean, random distributions (survey rows S1, S4–S9)

Paper `paper/phi44eps.tex`, lines 187–192, 2954, 3183–3208, 3839–3846, 3912–3938, 3972–4020.

In every stochastic equation of the paper the noise is additive with a deterministic coefficient. So no stochastic integral is needed: a solution is `Z_t = Z_0 + ∫₀ᵗ β_s ds + M_t` with a given Gaussian process `M` with independent
increments (`IsAdditiveNoise`). The statements are

* `IsonormalProcess`: the Gaussian process over a Hilbert space (white noise);
* `SmoothNoise`: Gaussian processes `M_r(z)` that are smooth in `z ∈ ℝ³`, with moments of the maxima; for `BackwardNoiseExists`, `ObservationChainExists` (Section 9);
* `SmoothNoiseVersion`: the same for a given Gaussian process; for `ObservationCoupling` (Section 11);
* `ItoMean`: Itô's formula for means, for e.src.transfer;
* `GaussianInnovation`: the replacement of Lévy's theorem in Lemma 11.4;
* `LinearProcessExists`, `RandomDistributionVersion`: the replacement of Minlos' theorem in Proposition 11.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal Topology Matrix RealInnerProductSpace Distributions

namespace Phi44Eps

/-! ### Gaussian processes -/

/-- **The isonormal Gaussian process** (S1, S7; the "white noise" of lines 192, 2954 and 3972). Over every separable real Hilbert space `H` there is a centred Gaussian process `(ξ(h))` with the covariance `⟪h,h'⟫`; it is linear in `h`
almost surely. The Gaussian processes of the paper are `ξ(h_i)` for vectors `h_i` with the required scalar products; two processes "driven by one white noise" (line 3972) are taken from one `ξ`.
Route: a countable product of standard Gaussian laws, and `ξ(h) = ∑ ⟪h,e_n⟫ξ_n` in `L²`. Port: KPZ `exists_isonormal` (`Proofs/Foundations/Noise/Isonormal.lean`), 252 lines. Size 60. -/
def IsonormalProcess.Stmt : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H],
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : H → Ω → ℝ), IsProbabilityMeasure P ∧ (∀ h, Measurable (ξ h)) ∧ IsGaussianProcess ξ P ∧
      (∀ h, ∫ ω, ξ h ω ∂P = 0) ∧ (∀ h h', ∫ ω, ξ h ω * ξ h' ω ∂P = ⟪h, h'⟫) ∧
      ∀ (a b : ℝ) (h h' : H), ξ (a • h + b • h') =ᵐ[P] fun ω => a * ξ h ω + b * ξ h' ω

/-- The covariance `∫_{max(r,r')}^b ∫ w_u(p) cos(p·(z-z')) ν(dp) du` of the noise accumulated between `b` and `r`, for a kernel with the spectral density `w_u` with respect to the measure `ν` on the momenta. -/
noncomputable def spectralNoiseCov (ν : Measure Space) (w : ℝ → Space → ℝ) (b : ℝ) (i j : ℝ × Space) : ℝ :=
  ∫ u in (max i.1 j.1)..b, ∫ p, w u p * Real.cos ⟪p, i.2 - j.2⟫ ∂ν

/-- **Smooth Gaussian noise** (S6, S8; lines 3064, 3188, 3240, 4015). Let the spectral densities `w_u ≥ 0`, `a ≤ u ≤ b`, have the moments `∫(1+|p|)^k w_u(p)ν(dp) ≤ K_k`. There is a centred Gaussian process `M_r(z)`, `r ∈ [a,b]`, `z ∈ ℝ³`, with
the covariance `spectralNoiseCov`, such that every sample is smooth in `z`, with derivatives that are continuous in `(r,z)`, and the moments of the maxima of the derivatives over `[a,b]` and a unit ball are bounded by constants which depend only on the
numbers `K_k` and an upper bound `L` of `b-a`. In particular the derivatives almost surely grow more slowly than linearly; this is the last clause.

Uses. The kernels `Q_u/u` of (e.src.path) have the spectral density `αd_u e^{-u²ω₀(p)}/u` on the Brillouin zone (on `ℤ³`; the values at the lattice points are used), on `ℝ³` the density `αd_ue^{-u²|p|²}/u`, and on a torus the measure `ν` is a
sum of point masses. It gives `BackwardNoiseExists` (Section 9), and the processes in `ObservationChainExists` for bounded intervals of lengths. For line 3972 see `SmoothNoiseVersion`.

Route: with the isonormal process over two copies of `L²(du ν(dp))` put `M_r(z) = ξ₁(1_{u≥r}√w cos(p·z)) + ξ₂(1_{u≥r}√w sin(p·z))`, and the same with the derivatives of the trigonometric functions. The increments in `(r,z)` have moments
`E|M_i - M_j|^{2m} ≤ C_m|i-j|^m`; Kolmogorov's continuity theorem on `ℝ × ℝ³` for all derivatives, and integration to identify them. Mathlib has the condition (`IsKolmogorovProcess`) but not the theorem.
Uses `IsonormalProcess`. Port: KPZ `SmoothVersion` (1,821 lines), which contains Kolmogorov's theorem. Size 500 besides the port. -/
def SmoothNoise.Stmt : Prop :=
  ∀ (K : ℕ → ℝ) (L : ℝ), ∃ C : ℕ → ℕ → ℝ, ∀ a b : ℝ, a ≤ b → b - a ≤ L → ∀ (ν : Measure Space) [SigmaFinite ν] (w : ℝ → Space → ℝ), Measurable (Function.uncurry w) → (∀ u p, 0 ≤ w u p) →
    (∀ u ∈ Set.Icc a b, ∀ k : ℕ, Integrable (fun p => (1 + ‖p‖) ^ k * w u p) ν ∧ ∫ p, (1 + ‖p‖) ^ k * w u p ∂ν ≤ K k) →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (M : Ω → ℝ → Space → ℝ), IsProbabilityMeasure P ∧
        (∀ r z, Measurable fun ω => M ω r z) ∧
        IsGaussianProcess (fun (i : Set.Icc a b × Space) ω => M ω i.1 i.2) P ∧
        (∀ r ∈ Set.Icc a b, ∀ z, ∫ ω, M ω r z ∂P = 0) ∧
        (∀ i j : ℝ × Space, i.1 ∈ Set.Icc a b → j.1 ∈ Set.Icc a b → ∫ ω, M ω i.1 i.2 * M ω j.1 j.2 ∂P = spectralNoiseCov ν w b i j) ∧
        (∀ ω, ∀ r ∈ Set.Icc a b, ∀ k : ℕ, ContDiff ℝ k (M ω r)) ∧
        (∀ ω, ∀ k : ℕ, ContinuousOn (fun i : ℝ × Space => iteratedFDeriv ℝ k (M ω i.1) i.2) (Set.Icc a b ×ˢ Set.univ)) ∧
        (∀ (k p : ℕ) (z₀ : Space), ∫⁻ ω, (⨆ r ∈ Set.Icc a b, ⨆ z ∈ Metric.closedBall z₀ 1, ENNReal.ofReal ‖iteratedFDeriv ℝ k (M ω r) z‖) ^ p ∂P ≤ ENNReal.ofReal (C k p)) ∧
        ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ c : ℝ, ∀ r ∈ Set.Icc a b, ∀ z, ‖iteratedFDeriv ℝ k (M ω r) z‖ ≤ c * (1 + ‖z‖)

/-- **A smooth version of a given Gaussian process** (S6, S8; line 3972, where the smooth process lives on the space of the white noise that drives the other one, and lines 3183–3208 for all lengths). If `M₀` is a centred Gaussian
process on a given space with the covariance `spectralNoiseCov`, then it has a version `M` with the properties of `SmoothNoise`. `SmoothNoise` follows with `IsonormalProcess`; so prove this statement first. -/
def SmoothNoiseVersion.Stmt : Prop :=
  ∀ (K : ℕ → ℝ) (L : ℝ), ∃ C : ℕ → ℕ → ℝ, ∀ a b : ℝ, a ≤ b → b - a ≤ L → ∀ (ν : Measure Space) [SigmaFinite ν] (w : ℝ → Space → ℝ), Measurable (Function.uncurry w) → (∀ u p, 0 ≤ w u p) →
    (∀ u ∈ Set.Icc a b, ∀ k : ℕ, Integrable (fun p => (1 + ‖p‖) ^ k * w u p) ν ∧ ∫ p, (1 + ‖p‖) ^ k * w u p ∂ν ≤ K k) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (M₀ : Ω → ℝ → Space → ℝ),
      IsGaussianProcess (fun (i : Set.Icc a b × Space) ω => M₀ ω i.1 i.2) P → (∀ r ∈ Set.Icc a b, ∀ z, ∫ ω, M₀ ω r z ∂P = 0) →
      (∀ i j : ℝ × Space, i.1 ∈ Set.Icc a b → j.1 ∈ Set.Icc a b → ∫ ω, M₀ ω i.1 i.2 * M₀ ω j.1 j.2 ∂P = spectralNoiseCov ν w b i j) →
      ∃ M : Ω → ℝ → Space → ℝ, (∀ r z, Measurable fun ω => M ω r z) ∧
        (∀ r ∈ Set.Icc a b, ∀ z, ∀ᵐ ω ∂P, M ω r z = M₀ ω r z) ∧
        (∀ ω, ∀ r ∈ Set.Icc a b, ∀ k : ℕ, ContDiff ℝ k (M ω r)) ∧
        (∀ ω, ∀ k : ℕ, ContinuousOn (fun i : ℝ × Space => iteratedFDeriv ℝ k (M ω i.1) i.2) (Set.Icc a b ×ˢ Set.univ)) ∧
        (∀ (k p : ℕ) (z₀ : Space), ∫⁻ ω, (⨆ r ∈ Set.Icc a b, ⨆ z ∈ Metric.closedBall z₀ 1, ENNReal.ofReal ‖iteratedFDeriv ℝ k (M ω r) z‖) ^ p ∂P ≤ ENNReal.ofReal (C k p)) ∧
        ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ c : ℝ, ∀ r ∈ Set.Icc a b, ∀ z, ‖iteratedFDeriv ℝ k (M ω r) z‖ ≤ c * (1 + ‖z‖)

/-! ### Additive noise in finite dimension -/

section Additive

variable {X : Type*} [Fintype X] {Ω : Type*} [m : MeasurableSpace Ω]

/-- `M` is a Gaussian noise on `[0,T]` with the covariance `S_t dt`, with respect to the filtration `𝓕`: `M_0 = 0`, `M_t` is `𝓕_t`-measurable and continuous in `t`, and for `s ≤ t` the increment `M_t - M_s` is independent of `𝓕_s` and
centred Gaussian with the covariance matrix `∫_s^t S_u du`, which is expressed by its characteristic function. For `S_t = Q_t` this is `∫₀ᵗ Q_u^{1/2} dB_u`. -/
structure IsAdditiveNoise (𝓕 : Filtration ℝ m) (S : ℝ → Matrix X X ℝ) (T : ℝ) (M : ℝ → Ω → X → ℝ) (P : Measure Ω) : Prop where
  zero : ∀ ω, M 0 ω = 0
  measurable : ∀ t ∈ Set.Icc 0 T, Measurable[𝓕 t] (M t)
  continuous : ∀ ω, ContinuousOn (fun t => M t ω) (Set.Icc 0 T)
  indep : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → Indep (MeasurableSpace.comap (fun ω => M t ω - M s ω) inferInstance) (𝓕 s) P
  charFun : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ ξ : X → ℝ,
    ∫ ω, Complex.exp (((∑ x, ξ x * (M t ω x - M s ω x) : ℝ) : ℂ) * Complex.I) ∂P = Complex.exp (((-(1 / 2) * ∫ u in s..t, ∑ x, ∑ y, ξ x * S u x y * ξ y : ℝ)) : ℂ)

end Additive

/-- **Itô's formula for means** (S5; e.src.transfer, line 3198: "This is Itô's formula for `ϰ_{r,R} ∂^ℓT_r(h_r)[𝒥_rq₁,…,𝒥_rq_ℓ]` as `r` decreases"). Let `Z_t = Z_0 + ∫₀ᵗ β_s ds + M_t` with an additive noise `M`, and with an adapted `β` whose moments are bounded
in `t ∈ [0,T]`. Let `G(t,z)` have the derivatives `∂_tG`, `DG`, `D²G`, continuous and of polynomial growth in `z`. Then
`E[G(T,Z_T)] = E[G(0,Z_0)] + ∫₀^T E[∂_tG + DG[β_t] + ½ ∑_{x,y} S_t(x,y) D²G[1_x,1_y]](t,Z_t) dt`, and all means exist.

Form. `X` contains the values of the source in the support of `ψ_L` (line 3200) and, as components without noise (`S = 0` there), the values of `𝒥_rq₁,…,𝒥_rq_ℓ`, so the factor of bounded variation needs no separate statement. The drift `β` is a process and not a
function of `Z`, because on `ℤ³` the drift at one site depends on the whole source. The time is `t = log(R/r)`.
Route: telescope over a partition of `[0,T]`; Taylor to second order in the increment `∫β + (M_t-M_s)`, whose second part is independent of `𝓕_s`; the error terms tend to zero by the moments and the continuity of `Z`. No stochastic integral.
Port: KPZ `ItoMean` (1,607 lines; there `S` is constant). Size 500 besides the port. -/
def ItoMean.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ m) (T : ℝ) (S : ℝ → Matrix X X ℝ)
    (M Z β : ℝ → Ω → X → ℝ) (G Gt : ℝ → (X → ℝ) → ℝ) (G₁ : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] ℝ) (G₂ : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] ℝ),
    0 ≤ T → (∀ x y, ContinuousOn (fun t => S t x y) (Set.Icc 0 T)) → IsAdditiveNoise 𝓕 S T M P →
    (∀ t ∈ Set.Icc 0 T, Measurable[𝓕 t] (Z t) ∧ Measurable[𝓕 t] (β t)) → Measurable (Function.uncurry β) →
    (∀ p : ℕ, Integrable (fun ω => ‖Z 0 ω‖ ^ p) P ∧ ∃ K : ℝ, ∀ t ∈ Set.Icc 0 T, Integrable (fun ω => ‖β t ω‖ ^ p) P ∧ ∫ ω, ‖β t ω‖ ^ p ∂P ≤ K) →
    (∀ᵐ ω ∂P, IntervalIntegrable (fun s => β s ω) volume 0 T ∧ ∀ t ∈ Set.Icc 0 T, Z t ω = Z 0 ω + (∫ s in (0 : ℝ)..t, β s ω) + M t ω) →
    (∀ t ∈ Set.Icc 0 T, ∀ z, HasDerivWithinAt (fun s => G s z) (Gt t z) (Set.Icc 0 T) t ∧ HasFDerivAt (G t) (G₁ t z) z ∧ HasFDerivAt (G₁ t) (G₂ t z) z) →
    ContinuousOn (Function.uncurry Gt) (Set.Icc 0 T ×ˢ Set.univ) → ContinuousOn (Function.uncurry G₁) (Set.Icc 0 T ×ˢ Set.univ) → ContinuousOn (Function.uncurry G₂) (Set.Icc 0 T ×ˢ Set.univ) →
    (∃ (C : ℝ) (p : ℕ), ∀ t ∈ Set.Icc 0 T, ∀ z, |Gt t z| ≤ C * (1 + ‖z‖) ^ p ∧ ‖G₁ t z‖ ≤ C * (1 + ‖z‖) ^ p ∧ ‖G₂ t z‖ ≤ C * (1 + ‖z‖) ^ p) →
      let I : ℝ → Ω → ℝ := fun t ω => Gt t (Z t ω) + G₁ t (Z t ω) (β t ω) + (∑ x, ∑ y, S t x y * G₂ t (Z t ω) (Pi.single x 1) (Pi.single y 1)) / 2
      Integrable (fun ω => G T (Z T ω)) P ∧ Integrable (fun ω => G 0 (Z 0 ω)) P ∧ (∀ t ∈ Set.Icc 0 T, Integrable (I t) P) ∧ IntervalIntegrable (fun t => ∫ ω, I t ω ∂P) volume 0 T ∧
        ∫ ω, G T (Z T ω) ∂P = (∫ ω, G 0 (Z 0 ω) ∂P) + ∫ t in (0 : ℝ)..T, ∫ ω, I t ω ∂P

/-- **The innovation is a noise with the same law** (S4; the step of the proof of Lemma 11.4, line 3936, for which the paper cites Lévy's characterisation). Let `M` be an additive noise for the filtration `𝓕`, and `γ` a process with bounded second moments such that
`N_t = M_t + ∫₀ᵗ γ_s ds` is adapted to a smaller filtration `𝓖`, and `E[γ_t | 𝓖_t] = 0`. Then `N` is an additive noise for `𝓖`, with the same covariance.

In the use `t = log(r₁/r)`, `𝓕_t` is generated by `φ` and the noise `ζ_u`, `u ≥ r`, `𝓖_t` by the observations `h_u`, `u ≥ r`, and `γ = αd_uK_u(φ - m_u(h_u))`; at the end `r₁ → ∞`. `γ_t` is measurable with respect to `𝓕_t`.
Route, without Lévy's theorem: for a bounded `𝓖_s`-measurable `A` let `f(t) = E[A e^{i⟨ξ,N_t-N_s⟩}]`. For a small step, `E[A e^{i⟨ξ,N_u-N_s⟩}(e^{i⟨ξ,N_{u+δ}-N_u⟩} - 1)] = -½δ⟨ξ,S_uξ⟩f(u) + o(δ)`, uniformly: the noise is independent of
`𝓕_u ⊇ 𝓖_u`, the term with `∫_u^{u+δ}γ` vanishes since `E[γ_v|𝓖_v] = 0` for `v ≥ u`, and the mixed and quadratic terms are `O(δ^{3/2})`. So `f' = -½⟨ξ,Sξ⟩f`. Size 400. -/
def GaussianInnovation.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 𝓖 : Filtration ℝ m) (T : ℝ) (S : ℝ → Matrix X X ℝ) (M γ : ℝ → Ω → X → ℝ),
    0 ≤ T → (∀ x y, ContinuousOn (fun t => S t x y) (Set.Icc 0 T)) → IsAdditiveNoise 𝓕 S T M P → (∀ t, 𝓖 t ≤ 𝓕 t) →
    Measurable (Function.uncurry γ) → (∃ K : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x, MemLp (fun ω => γ t ω x) 2 P ∧ ∫ ω, γ t ω x ^ 2 ∂P ≤ K) →
    (∀ ω, ∀ x, IntervalIntegrable (fun s => γ s ω x) volume 0 T) →
    (∀ t ∈ Set.Icc 0 T, ∀ x, P[fun ω => γ t ω x | 𝓖 t] =ᵐ[P] 0) →
    (∀ t ∈ Set.Icc 0 T, Measurable[𝓖 t] fun ω => M t ω + fun x => ∫ s in (0 : ℝ)..t, γ s ω x) →
      IsAdditiveNoise 𝓖 S T (fun t ω => M t ω + fun x => ∫ s in (0 : ℝ)..t, γ s ω x) P

/-! ### Random distributions -/

/-- A family of joint laws `ν_f` of `(Φ(f₁),…,Φ(f_k))`, `f_i ∈ C_c(ℝ³)`: probability measures, consistent under linear maps, with second moments of the order `sup|f|²` for `f` with support in a fixed ball. -/
structure IsLinearFamilyOfLaws (ν : (k : ℕ) → (Fin k → Space → ℝ) → Measure (Fin k → ℝ)) : Prop where
  isProbabilityMeasure : ∀ k f, (∀ i, IsCc (f i)) → IsProbabilityMeasure (ν k f)
  linear : ∀ (k l : ℕ) (A : Matrix (Fin l) (Fin k) ℝ) (f : Fin k → Space → ℝ), (∀ i, IsCc (f i)) → ν l (fun i x => ∑ j, A i j * f j x) = (ν k f).map fun y => A *ᵥ y
  second : ∀ a : ℝ, ∃ C : ℝ, ∀ (f : Space → ℝ) (b : ℝ), IsCc f → (∀ x, a < ‖x‖ → f x = 0) → (∀ x, |f x| ≤ b) →
    Integrable (fun y : Fin 1 → ℝ => y 0 ^ 2) (ν 1 fun _ => f) ∧ ∫ y : Fin 1 → ℝ, y 0 ^ 2 ∂(ν 1 fun _ => f) ≤ C * b ^ 2

/-- **A process with given laws** (S9; line 3839: "The limits are the laws of a process `Φ(f)` which is linear in `f`"). Route: a countable set `D ⊂ C_c(ℝ³)`, a vector space over `ℚ`, dense in the sense of uniform convergence with supports in a fixed ball; a law on
`ℝ^D` by Kolmogorov's theorem for a sequence of real variables (Mathlib: Ionescu-Tulcea, or a cluster point by Prokhorov); for the other `f` a limit in `L²`. Size 350. -/
def LinearProcessExists.Stmt : Prop :=
  ∀ ν : (k : ℕ) → (Fin k → Space → ℝ) → Measure (Fin k → ℝ), IsLinearFamilyOfLaws ν →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Φ : (Space → ℝ) → Ω → ℝ), IsProbabilityMeasure P ∧ (∀ f, IsCc f → Measurable (Φ f)) ∧
      ∀ (k : ℕ) (f : Fin k → Space → ℝ), (∀ i, IsCc (f i)) → P.map (fun ω i => Φ (f i) ω) = ν k f

/-- **A version with values in the distributions** (S9; line 3844: "By the theorem of Minlos the process `Φ` is a random distribution"). A process on `C_c(ℝ³)` that is linear almost surely for every pair of functions and has second moments of the order `sup|f|²` has a version `T(ω) ∈ 𝓓'(ℝ³)`:
`T(ω)(u) = Φ(u)(ω)` almost surely, for every test function `u`.

With `LinearProcessExists` it gives a law `P` with `IsScalingField ε P` (P1a): take the image of the measure under `T`; the variables `Φ(f)`, `f ∈ C_c(ℝ³)`, are limits in `L²` of values on test functions, hence functions of `T`.
Route, without Minlos' theorem: a partition of unity reduces the claim to functions with support in a cube. There `f = ∑_k f̂(k) χe_k` with a cutoff `χ` and the characters `e_k` of a larger cube; `E∑_k(1+|k|)^{-4}|Φ(χe_k)|² < ∞`, so almost surely
`|Φ(χe_k)| ≤ c(ω)(1+|k|)²`, and `T(f) = ∑_k f̂(k)Φ(χe_k)` converges and is continuous in `f` in a norm of `C^6`. Size 700. -/
def RandomDistributionVersion.Stmt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Φ : (Space → ℝ) → Ω → ℝ), (∀ f, IsCc f → Measurable (Φ f)) →
    (∀ f q, IsCc f → IsCc q → ∀ a b : ℝ, Φ (fun x => a * f x + b * q x) =ᵐ[P] fun ω => a * Φ f ω + b * Φ q ω) →
    (∀ a : ℝ, ∃ C : ℝ, ∀ (f : Space → ℝ) (b : ℝ), IsCc f → (∀ x, a < ‖x‖ → f x = 0) → (∀ x, |f x| ≤ b) →
      Integrable (fun ω => Φ f ω ^ 2) P ∧ ∫ ω, Φ f ω ^ 2 ∂P ≤ C * b ^ 2) →
      ∃ T : Ω → DistributionSample, Measurable T ∧ ∀ u : 𝓓((⊤ : Opens Space), ℝ), (fun ω => (T ω).eval u) =ᵐ[P] Φ u

end Phi44Eps
