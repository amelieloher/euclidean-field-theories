module

public import Phi44.Defs.S8b.Flow
public import Phi44.Defs.S12.WeakCalculus
public import Phi44.Defs.S12.Links
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Laws, waves, the generators, the transported Wick cube and the prediction (paper, Section 8.5, lines 2468–2489)

All objects live on the torus of depth `M` at the bare mass `λ` (`mass`) and the coupling `g`; Proposition 8.22 takes
`λ = λ⁺_{n,M}(θ')`.

* `levelLaw b Q M λ g m`: the law of `φ_m`, with density proportional to `e^{-H_m}` (line 274: "If `e^{-H_m}` is the density
  of `φ_m`"); `gibbsLaw`. For `m = 0` this is the law of `φ_0` by Proposition 7.5 (`FirstEnergyAdmissible.Stmt`).
  `spinLaw = torusGibbs` is the law of the spins `φ`. The paper's `E = E_{λ,g}` (line 2472) restricted to functions of `φ_m`
  or of `φ` is the integral against these laws; no joint law is needed, because the statements only use conditional
  expectations given a later level, written with the one-step kernels below (the Markov property, line 2488).
* `levelLaw`, `spinLaw` (`gibbsLaw`, `tilted`: the zero measure where a normaliser fails), `perpPart` (a reciprocal
  of `‖Y‖²`, Bochner inner products), `predict` (Bochner integrals) are literal formulas. The statements that read them
  conclude the conditions (probability laws, `L²` and positive norm of the waves, integrability), and at every bare mass the
  background statements `FlowDomain.Stmt`, `WavePredictionIntegrable.Stmt` (`Statements/Background/FlowDomain.lean`) do.
* `perpPart μ Y F = Π_Y^⊥ F = F - ⟨Y, F⟩ ‖Y‖⁻² Y` in `L²(μ)` (line 2476), with `l2Inner`, `sqNorm`.
* `waveCoeff N j x = (ℓ_m/L)² e^{iq·x}` and `wave N j = Y = (ℓ_m/L)² ∑_x e^{iq·x} φ_m(x)` (line 2476), for the momentum
  `q = 2πj/N` of the torus of side `N = L/ℓ_m` (`torusMomentum`, `wavePhase`); `(ℓ_m/L)² = N⁻²`. The wave `X` of
  the spins is `wave L j`.
* `generator H F = 𝓛F = ∑_x (∂_x²F - ∂_xH ∂_xF)` (line 2478), the generator of the Langevin dynamics of the law `e^{-H}`
  applied to a smooth complex `F` (classical derivatives); `𝓛_m` is `generator H_m`, `𝓛` is `generator` of the energy
  `e.gibbs` at the bare mass `λ` (`gibbsEnergy`).
* `wickCube b m N ν t j = 𝒲_m(q) = (ℓ_m/L)² ∑_{x,y} e^{iq·y} J_{0,m}(x,y) ((J_{0,m}φ_m)(x)³ - 3𝒞_m(x,x)(J_{0,m}φ_m)(x))`
  (line 2480), with `J_{0,m} = condMean b 0 m N ν t` and `𝒞_m = levelZeroCov b m N ν t`.
* `foldMomentum j`: the index at a coarser torus of side `N'` (dividing `N`) of the momentum `j`; the momentum `2πj/N` times
  `N/N'` is `2π (j mod N')/N'` modulo `2π`. Used for `ℓ_m p` (line 2484) and for `bq` (Lemma 8.21).
* `predict b Q M λ g m F = E[F(φ) | φ_m]` for a function `F` of the spins: the conditional expectation given `φ_0`
  (`spinCondExp`, the law of the spins given `φ_0`, line 2488), followed by the one-step conditional
  expectations `E[· | φ_{j+1}] = condExpStep b H_j` (the law of `φ_j` given `φ_{j+1}`, line 2486). Junk `0` for
  `m > M`.
* `predictionPerp … = U = Π_Y^⊥ E[X | φ_m]` with `Y` the wave of `φ_m` with momentum `ℓ_m p` (line 2484).
* `momNorm L j = |p|` for the representative of `p = 2πj/L` in `(-π, π]⁴` (line 2474: "Momenta of a torus are taken in
  `(-π, π]⁴`"), and `momentumLevel b |p| = i(p)` (line 2484): the least `i` with `b⁻¹ ≤ ℓ_i|p|`; for `0 < |p| < b⁻¹` it is the
  level with `b⁻¹ ≤ ℓ_i|p| < 1`, and for `|p| ≥ b⁻¹` it is `0`, as in the paper. For `p ≠ 0`
  the set in the `sInf` is nonempty and `i(p)` is its least element (`momNorm_pos`, `momentumLevel_spec`), with
  `ℓ_i|p| < 1` if `|p| < b⁻¹` (`momentumLevel_mul_lt_one`) and `i(p) = 0` if `|p| ≥ b⁻¹` (`momentumLevel_eq_zero`).
* `derivEntryC k F φ xs`: the entry `∂_{x_1} ⋯ ∂_{x_k} F(φ)` of a complex function (as `derivEntry`).
* `IsOddObservable N j r Ngr K F`: the hypotheses of Lemma 8.20 (line 2509) on `F`: smooth, odd,
  `F(φ(· + y)) = e^{-iq·y} F(φ)` for every translation `y`, and `|∂³F(φ)| ≤ K (ℓ_m/L)² ⟦1⟧_r(·; Nφ)`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff Matrix

namespace Phi44

section Generic

variable {N : ℕ} [NeZero N]

/-- `Π_Y^⊥ F = F - ⟨Y, F⟩ ‖Y‖⁻² Y` in `L²(μ)` (paper line 2476). -/
noncomputable def perpPart (μ : MeasureTheory.Measure (TorusField N)) (Y F : TorusField N → ℂ) : TorusField N → ℂ :=
  fun φ => F φ - l2Inner μ Y F / ((sqNorm μ Y).toReal : ℂ) * Y φ

/-- The symbol `Ŝ(q) = ∑_y S(0, y) e^{iq·y}` of a convolution `S` on the torus of side `N` at the momentum `q = 2πj/N`: the
eigenvalue of `S` on the plane wave `e^{iq·x}` (the convention of `GaussianReference.alias.Stmt`). For `S = C_m` it
is the paper's `Ĉ_m(q)` (line 603). -/
noncomputable def convSymbol (S : Matrix (TorusSite N) (TorusSite N) ℝ) (j : TorusSite N) : ℂ :=
  ∑ y, (S 0 y : ℂ) * Complex.exp (wavePhase j y * Complex.I)

/-- The coefficient `(ℓ_m/L)² e^{iq·x}` of the wave with momentum `q = 2πj/N` on the torus of side `N = L/ℓ_m`. -/
noncomputable def waveCoeff (j x : TorusSite N) : ℂ :=
  ((N : ℂ) ^ 2)⁻¹ * Complex.exp (wavePhase j x * Complex.I)

/-- The wave `Y = (ℓ_m/L)² ∑_x e^{iq·x} φ(x)` with momentum `q = 2πj/N` of a field on the torus of side `N = L/ℓ_m`
(paper line 2476). -/
noncomputable def wave (j : TorusSite N) (φ : TorusField N) : ℂ := ∑ x, waveCoeff j x * φ x

/-- The generator `𝓛F = ∑_x (∂_x²F - ∂_xH ∂_xF)` of the Langevin dynamics of the law `e^{-H}`, applied to a smooth complex
function `F` (paper line 2478). -/
noncomputable def generator (H : TorusField N → ℝ) (F : TorusField N → ℂ) (φ : TorusField N) : ℂ :=
  ∑ x, (partialAt (partialAt F x) x φ - (sitePartial x H φ : ℂ) * partialAt F x φ)

/-- The entry `∂_{x_1} ⋯ ∂_{x_k} F(φ)` of the `k`-th derivative of a complex function. -/
noncomputable def derivEntryC (k : ℕ) (F : TorusField N → ℂ) (φ : TorusField N) (xs : Fin k → TorusSite N) : ℂ :=
  iteratedFDeriv ℝ k F φ fun i => Pi.single (xs i) 1

/-- The index on the torus of side `N'` of the momentum `2πj/N` multiplied by `N/N'` (for `N' ∣ N`), modulo `2π`. -/
def foldMomentum {N' : ℕ} (j : TorusSite N) : TorusSite N' := fun k => (j k).cast

/-- `|p|` for the representative in `(-π, π]⁴` of the momentum `p = 2πj/N` (paper line 2474). -/
noncomputable def momNorm (j : TorusSite N) : ℝ :=
  Real.sqrt (∑ k, (2 * Real.pi * ((j k).valMinAbs : ℝ) / N) ^ 2)

/-- The hypotheses of Lemma 8.20 (paper lines 2509–2512) on a complex function `F` of the fields on the torus of side
`N = L/ℓ_m`, with the momentum index `j`, the rate `r`, the growth `Ngr` and the constant `K`: `F` is smooth and odd,
`F(φ(· + y)) = e^{-iq·y} F(φ)` for every translation `y`, and `|∂³F(φ)| ≤ K (ℓ_m/L)² ⟦1⟧_r(·; Nφ)` for all fields. -/
def IsOddObservable (j : TorusSite N) (r Ngr K : ℝ) (F : TorusField N → ℂ) : Prop :=
  ContDiff ℝ ∞ F ∧ (∀ φ, F (-φ) = -F φ) ∧
    (∀ (y : TorusSite N) (φ : TorusField N),
      F (fun x => φ (x + y)) = Complex.exp (-(wavePhase j y * Complex.I)) * F φ) ∧
    ∀ (φ : TorusField N) (xs : Fin 3 → TorusSite N),
      ‖derivEntryC 3 F φ xs‖ ≤ K * ((N : ℝ) ^ 2)⁻¹ * envGrowth r 1 xs (Ngr • φ)

end Generic

/-- `i(p)` (paper line 2484) from `|p|`: the least level `i` with `b⁻¹ ≤ ℓ_i|p|`; it is `0` if `|p| ≥ b⁻¹`, and for
`0 < |p| < b⁻¹` the level with `b⁻¹ ≤ ℓ_i|p| < 1`. Junk `0` for `p = 0`. -/
noncomputable def momentumLevel (b : ℕ) (pnorm : ℝ) : ℕ := sInf {i : ℕ | (b : ℝ)⁻¹ ≤ (b : ℝ) ^ i * pnorm}

/-- `𝒲_m(q) = (ℓ_m/L)² ∑_{x,y} e^{iq·y} J_{0,m}(x,y) ((J_{0,m}φ)(x)³ - 3𝒞_m(x,x)(J_{0,m}φ)(x))` (paper line 2480), at level
`m` of side `N`, with `J_{0,m}` and `𝒞_m` at the stiffness `ν` and the mass `t`. -/
noncomputable def wickCube (b : ℕ) [NeZero b] (m N : ℕ) [NeZero N] (ν t : ℝ) (j : TorusSite N) (φ : TorusField N) :
    ℂ :=
  ∑ x, ∑ y, waveCoeff j y * (condMean b 0 m N ν t x y : ℂ) *
    (((condMean b 0 m N ν t *ᵥ φ) x ^ 3 - 3 * levelZeroCov b m N ν t x x * (condMean b 0 m N ν t *ᵥ φ) x : ℝ) : ℂ)

/-- A complex function on the torus of side `N` read on the torus of side `N'`, for `N = N'`. -/
def transportFun {N N' : ℕ} (h : N = N') (F : TorusField N → ℂ) : TorusField N' → ℂ :=
  fun φ => F (φ ∘ siteCast h)

variable (b Q M : ℕ) [NeZero b] [NeZero Q]

/-- The law of `φ_m` on the torus of depth `M`, with density proportional to `e^{-H_m}` (paper line 274). -/
noncomputable def levelLaw (mass g : ℝ) (m : ℕ) : Measure (TorusField (levelSide Q b M m)) :=
  gibbsLaw (flowEnergy b Q M mass g m)

/-- The law of the spins on the torus of depth `M` (side `L = levelSide Q b M 0`): the Gibbs measure of `e.gibbs`. -/
noncomputable def spinLaw (mass g : ℝ) : Measure (TorusField (levelSide Q b M 0)) :=
  torusGibbs (levelSide Q b M 0) mass g

/-- `E[F(φ) | φ_m]` for a complex function `F` of the spins (paper lines 2486–2488): `E[· | φ_0]`, then the one-step
conditional expectations `E[· | φ_{j+1}]` with the laws of `φ_j` given `φ_{j+1}`. Junk `0` for `m > M`. -/
noncomputable def predict (mass g : ℝ) (F : TorusField (levelSide Q b M 0) → ℂ) :
    (m : ℕ) → TorusField (levelSide Q b M m) → ℂ
  | 0 => spinCondExp (levelSide Q b M 0) mass g F
  | m + 1 =>
    if h : m + 1 ≤ M then
      condExpStep b (stepEnergy b Q M mass g m) (transportFun (levelSide_succ Q b M m h) (predict mass g F m))
    else fun _ => 0

/-- `U = Π_Y^⊥ E[X | φ_m]` (paper line 2484): the nonlinear part of the prediction of the wave `X` of the spins with momentum
`p = 2πj/L` from `φ_m`, where `Y` is the wave of `φ_m` with momentum `ℓ_m p` modulo `2π`. -/
noncomputable def predictionPerp (mass g : ℝ) (m : ℕ) (j : TorusSite (levelSide Q b M 0)) :
    TorusField (levelSide Q b M m) → ℂ :=
  perpPart (levelLaw b Q M mass g m) (wave (foldMomentum j)) (predict b Q M mass g (wave j) m)

/-- The moment bounds of Lemma 8.19 (paper line 2491) with the constant `C` at the bare mass `mass`, for the levels `j ≤ n`:
`E[|φ_j(x)|^s]^{1/s} ≤ C√s` and `E[|φ(x)|^s]^{1/s} ≤ C√s` for all sites and `s ≥ 2`, as lower integrals (no junk value). -/
def SubGaussianMoments (C mass g : ℝ) (n : ℕ) : Prop :=
  ∀ s : ℝ, 2 ≤ s →
    (∀ j ≤ n, ∀ x : TorusSite (levelSide Q b M j),
      (∫⁻ φ, ‖φ x‖ₑ ^ s ∂levelLaw b Q M mass g j) ^ (1 / s) ≤ ENNReal.ofReal (C * Real.sqrt s)) ∧
    ∀ x : TorusSite (levelSide Q b M 0),
      (∫⁻ φ, ‖φ x‖ₑ ^ s ∂spinLaw b Q M mass g) ^ (1 / s) ≤ ENNReal.ofReal (C * Real.sqrt s)

/-- Check of the definition: the wave is linear in the field. -/
theorem wave_add {N : ℕ} [NeZero N] (j : TorusSite N) (φ ψ : TorusField N) :
    wave j (φ + ψ) = wave j φ + wave j ψ := by
  simp [wave, mul_add, Finset.sum_add_distrib]

/-- The bracket `⟦w⟧_r(·; z)` is antitone in the rate `r` for a nonnegative weight: a bound with the rate `r'` gives the bound
with every smaller rate (used for the order of `K_0` in `FlowExports.Stmt` and for Lemma 8.20 at a smaller rate, line 4814). -/
theorem envGrowth_antitone_rate {N : ℕ} [NeZero N] {r r' : ℝ} (hr : r ≤ r') {w : TorusField N} (hw : ∀ x, 0 ≤ w x)
    {k : ℕ} (xs : Fin k → TorusSite N) (z : TorusField N) : envGrowth r' w xs z ≤ envGrowth r w xs z := by
  unfold envGrowth
  refine Finset.sum_le_sum fun x _ => ?_
  have hd : ∀ y, 0 ≤ torusDist x y := fun y => Real.sqrt_nonneg _
  refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (hw x)) ?_ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    (mul_nonneg (hw x) (Real.exp_pos _).le)
  · exact Real.exp_le_exp.mpr (by nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hd (xs i)])
  · exact Finset.sum_le_sum fun u _ => Real.exp_le_exp.mpr (by nlinarith [hd u])

omit [NeZero b] in
/-- Check of the definition: the momentum level is `0` for `|p| ≥ b⁻¹` (paper line 2484). -/
theorem momentumLevel_eq_zero {pnorm : ℝ} (h : (b : ℝ)⁻¹ ≤ pnorm) : momentumLevel b pnorm = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl (by simpa using h))

/-- `|p| > 0` for a nonzero momentum: the argument of `momentumLevel` in (S5) of `FlowExports.Stmt` (paper
line 2484, `p ≠ 0`) is positive, so `momentumLevel_spec` applies to it. -/
theorem momNorm_pos {N : ℕ} [NeZero N] {p : TorusSite N} (hp : p ≠ 0) : 0 < momNorm p := by
  by_contra! h
  have hsum : (∑ k : Fin 4, (2 * Real.pi * ((p k).valMinAbs : ℝ) / N) ^ 2) ≤ 0 :=
    (Real.sqrt_le_sqrt_iff (by norm_num : (0 : ℝ) ≤ 0)).mp (by simpa [momNorm] using h)
  apply hp
  funext k
  have hk := Finset.single_le_sum (f := fun i : Fin 4 => (2 * Real.pi * ((p i).valMinAbs : ℝ) / N) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ k)
  have hzero : (2 * Real.pi * ((p k).valMinAbs : ℝ) / N) = 0 := by
    nlinarith [hk.trans hsum]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hint : (p k).valMinAbs = 0 := by
    have := (div_eq_zero_iff.mp hzero).resolve_right hN
    exact Int.cast_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by positivity))
  exact (ZMod.valMinAbs_eq_zero _).mp hint

/-- The index `i(p)` is the paper's (line 2484): for `|p| > 0` the set in the `sInf` is
nonempty, so `i = momentumLevel b |p|` satisfies `b⁻¹ ≤ ℓ_i|p|` and is the least such level. -/
theorem momentumLevel_spec {b : ℕ} (hb : 2 ≤ b) {pnorm : ℝ} (hp : 0 < pnorm) :
    ((b : ℝ)⁻¹ ≤ (b : ℝ) ^ momentumLevel b pnorm * pnorm) ∧
    ∀ j : ℕ, (b : ℝ)⁻¹ ≤ (b : ℝ) ^ j * pnorm → momentumLevel b pnorm ≤ j := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((b : ℝ)⁻¹ / pnorm) hb'
  have hex : {i : ℕ | (b : ℝ)⁻¹ ≤ (b : ℝ) ^ i * pnorm}.Nonempty :=
    ⟨j, ((div_lt_iff₀ hp).mp hj).le⟩
  exact ⟨Nat.sInf_mem hex, fun j hj => Nat.sInf_le (s := {i : ℕ | (b : ℝ)⁻¹ ≤ (b : ℝ) ^ i * pnorm}) hj⟩

/-- The upper bound of the index (paper lines 2484, 4578): for `0 < |p| < b⁻¹`, `ℓ_i|p| < 1` with
`i = momentumLevel b |p|`. -/
theorem momentumLevel_mul_lt_one {b : ℕ} (hb : 2 ≤ b) {pnorm : ℝ} (hp : 0 < pnorm) (hlt : pnorm < (b : ℝ)⁻¹) :
    (b : ℝ) ^ momentumLevel b pnorm * pnorm < 1 := by
  obtain ⟨h₁, h₂⟩ := momentumLevel_spec hb hp
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  obtain ⟨i, hi⟩ : ∃ i, momentumLevel b pnorm = i + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    rw [h0, pow_zero, one_mul] at h₁
    exact absurd hlt (not_lt.mpr h₁)
  have hlt' : (b : ℝ) ^ i * pnorm < (b : ℝ)⁻¹ := by
    by_contra! hge
    have := h₂ i hge
    omega
  rw [hi, pow_succ]
  calc (b : ℝ) ^ i * b * pnorm = b * ((b : ℝ) ^ i * pnorm) := by ring
    _ < b * (b : ℝ)⁻¹ := mul_lt_mul_of_pos_left hlt' hb0
    _ = 1 := mul_inv_cancel₀ hb0.ne'

end Phi44
