module

public import Phi44Eps.Defs.S16.Response

/-!
# Facts of Section 16.1 that are used later (paper, lines 5975–6038)

The displayed formulas of the text of Section 16.1, with the names of the paper: the start length (line 5975), e.obs.mass, e.obs.elem, e.obs.size, e.obs.heat, e.obs.backward, e.obs.law, e.obs.Xi. They are not numbered
statements of the paper, but proofs of Sections 16 to 18 use them.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix MatrixOrder ContDiff

namespace Phi44Eps

/-! ### The start length, the mass -/

/-- **The start length** (line 5975). Paper: "Let `ḡ > 0` be a small absolute number […], and let `0 < ε ≤ cḡ`. By (e.crit.ginv) there is an absolute constant `C` such that the critical field satisfies `g_R ≤ ḡ` for
all `R ≥ s₀`, where `s₀ = R_* e^{C/ḡ}`."

Form: this is what makes `ObsSetting` the paper's setting. `c = 1/C`; `C` does not depend on `R_*`. The statement holds for every length `s₀` that is at least `R_* e^{C/ḡ}`. -/
def ObsStartLength.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ Rstar in atTop, ∃ εstar : ℝ, 0 < εstar ∧ ∀ (ε : ℝ) (g : ℝ≥0∞) (gbar : ℝ), 0 < ε → ε ≤ εstar → 0 < g → 0 < gbar → gbar ≤ 1 → ε ≤ gbar / C →
    ∀ R : ℝ, Rstar * Real.exp (C / gbar) ≤ R → runningCoupling ε g (criticalMass ε g) R ≤ gbar

/-- **The mass and the row bound on the torus** (e.obs.mass, line 5981, and e.vol.row in the form of line 6013). Paper: "`|d_R χ_R - 1| ≤ Cḡ` for `s₀ ≤ R ≤ R_max`." The second part is e.vol.row with the exponent
`8c₁ ≤ c₀`: `∑ₓ e^{8c₁|x|/R} G_R(x) ≤ C R^α`. The entries of `G_R` are nonnegative. -/
def ObsMass.Stmt : Prop :=
  ForObsSettings fun c₁ C M gbar Rmax =>
    ∀ R : ℝ, M.s₀ ≤ R → R ≤ Rmax →
      |M.d R * M.chi (.ofReal R) - 1| ≤ C * gbar ∧ (∀ x, 0 ≤ M.cov (.ofReal R) x 0) ∧ ∑ x, M.cov (.ofReal R) x 0 * Real.exp (8 * c₁ * torusNorm x / R) ≤ C * R ^ M.α

/-! ### Kernels and sizes -/

/-- **Elementary bounds for `D_{s,R}`** (e.obs.elem, line 6001). Paper: "For `0 < s' < s ≤ R`, `0 ≤ D_{s,R} ≤ d_sK_s`, `D_{s,R} ≤ (s'/s)^α D_{s',R}`, `D_{s/e,R} - D_{s,R} ≥ (e^α - 1) d_sK_s`." As quadratic forms, for
`R ≤ ∞` and `s < ∞`. -/
def ObsWindowBounds.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (s' s : ℝ) (R : ℝ≥0∞), 0 < s' → s' < s → .ofReal s ≤ R →
    0 ≤ M.window s R ∧ M.window s R ≤ M.d s • smoothMatrix M.N s ∧ M.window s R ≤ (s' / s) ^ M.α • M.window s' R ∧
    ((Real.exp M.α - 1) * M.d s) • smoothMatrix M.N s ≤ M.window (s / Real.exp 1) R - M.window s R

/-- **Change of the point of view, and the amplitude** (e.obs.size, line 6008). Paper: "`ς_{R,x}(h) ≤ (log(e+|x-y|/R))^{1/2} ς_{R,y}(h)`" and "Since `ς_{R,x}(h) ≥ 1 + |h|_{R,x}`, the bounds of Definition 15.2 hold with
`ς_{R,x}(h)` in place of `1 + |h|_{R,x}`." -/
def ObsSizeShift.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε R : ℝ) (h : TorusField N) (x y : TorusSite N), 0 < R →
    obsSize ε R x h ≤ √(Real.log (Real.exp 1 + torusNorm (x - y) / R)) * obsSize ε R y h ∧ 1 + torusSourceAmplitude N ε R x h ≤ obsSize ε R x h

/-- **Comparison of heat kernels** (intermediate statement for Lemma 16.1(ii), line 6068). Paper: "Let `p_a` be the kernel of `e^{aΔ}`. We claim that `p_a ≤ C p_{a'}` pointwise if `½ ≤ a ≤ a' ≤ 9a`." On every torus. -/
def HeatKernelComparison.Stmt : Prop :=
  ∃ C : ℝ, ∀ (N : ℕ) [NeZero N] (a a' : ℝ), 1 / 2 ≤ a → a ≤ a' → a' ≤ 9 * a → ∀ x, torusHeatKernel N a x ≤ C * torusHeatKernel N a' x

/-- **Decay of the smoothing kernels** (e.obs.heat, line 6019). Paper: "for `s₀ ≤ r ≤ R_max`, `K_r^{1/2}(x) + K_r(x) + r^{-α}(K_r^{1/2}G_r)(x) ≤ C r⁻³ e^{-4c₁|x|/r}`." The three terms are nonnegative. -/
def ObsHeatDecay.Stmt : Prop :=
  ForObsSettings fun c₁ C M _ Rmax =>
    ∀ r : ℝ, M.s₀ ≤ r → r ≤ Rmax → ∀ x,
      0 ≤ M.smooth r x 0 ∧ 0 ≤ smoothMatrix M.N r x 0 ∧ 0 ≤ (M.smooth r * M.cov (.ofReal r)) x 0 ∧
      M.smooth r x 0 + smoothMatrix M.N r x 0 + r ^ (-M.α) * (M.smooth r * M.cov (.ofReal r)) x 0 ≤ C * r ^ (-3 : ℝ) * decayWeight (4 * c₁) r x

/-! ### Laws -/

/-- **The conditional laws** (line 5992, from Lemma 9.7(i)). Paper: "given `h_{s'}` for all `s' ∈ [s,R]`, the spins and the finer observations have the law `E_{s,h_s}`"; and "`E_{R,h}[φ|η] = m_{s₀}(η)`" (e.obs.law).

Form: this is what makes the iterated integrals of Section 16 conditional expectations. For `0 < s ≤ t ≤ R` the law of `(φ,h_s)` under `E_{R,h}` is the mixture over `h_t = k` of the laws of `(φ,h_s)` under `E_{t,k}`, which
depend measurably on `k`. The last clause: given `h_s = q` the field has the law `E_{s,q}`. -/
def ObservationTower.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (R : ℝ≥0∞) (h : M.Fld), IsChainBase R h → ∀ s : ℝ, 0 < s → .ofReal s ≤ R →
    IsProbabilityMeasure (M.spinLaw R h) ∧ IsProbabilityMeasure (M.pairLaw s R h) ∧ IsProbabilityMeasure (M.obsLaw s R h) ∧
    (∀ t : ℝ, s ≤ t → .ofReal t ≤ R → Measurable (fun k => M.pairLaw s (.ofReal t) k) ∧ M.pairLaw s R h = (M.obsLaw t R h).bind fun k => M.pairLaw s (.ofReal t) k) ∧
    Measurable (fun q => M.spinLaw (.ofReal s) q) ∧ M.pairLaw s R h = (M.obsLaw s R h).bind fun q => (M.spinLaw (.ofReal s) q).map fun φ => (φ, q)

/-- **The coarser observation as a function of the finer one** (e.obs.backward, line 5994). Paper: "for `s < s' ≤ R`, `h_{s'} = h + D_{s',R}D_{s,R}⁻¹(h_s - h) + ζ_{s'|s}`, `cov(ζ_{s'|s}) = D_{s',R}(1 - D_{s',R}D_{s,R}⁻¹)`,
where `ζ_{s'|s}` is Gaussian and independent of `h_s`, of `φ` […]."

Form: the joint law of `h_{s'}` and `(φ, h_s)`, which the tower formula gives as a mixture over `h_{s'}`, is the image of the product of the law of `(φ, h_s)` and of a Gaussian law. The last clause is e.obs.hatzeta for `s = s₀`,
`s' = ρ ≥ 2s₀` (line 6305): `cov(ζ̂) = Σ_R D_{ρ,R} Σ_ρ⁻¹ ≤ 2 d_ρ Σ_R`. -/
def BackwardObservation.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (R : ℝ≥0∞) (h : M.Fld), IsChainBase R h →
    (∀ s s' : ℝ, 0 < s → s < s' → .ofReal s' ≤ R →
      let C : M.Mat := M.window s' R * (1 - M.window s' R * (M.window s R)⁻¹)
      (M.window s R).PosDef ∧ C.PosSemidef ∧
      ((M.obsLaw s' R h).bind fun k => (M.pairLaw s (.ofReal s') k).map fun q => (k, q)) =
        ((M.pairLaw s R h).prod (centredGaussian C)).map fun p => (h + (M.window s' R * (M.window s R)⁻¹) *ᵥ (p.1.2 - h) + p.2, p.1)) ∧
    ∀ ρ : ℝ, 2 * M.s₀ ≤ ρ → .ofReal ρ < R →
      let A : M.Mat := M.mobility R * (M.mobility (.ofReal ρ))⁻¹
      A * (M.window ρ R * (1 - M.window ρ R * (M.window M.s₀ R)⁻¹)) * Aᵀ = M.mobility R * M.window ρ R * (M.mobility (.ofReal ρ))⁻¹ ∧
      M.mobility R * M.window ρ R * (M.mobility (.ofReal ρ))⁻¹ ≤ (2 * M.d ρ) • M.mobility R

/-- **The density of `η`** (e.obs.law, line 6030). Paper: "the law of `η` under `E_{R,h}` has a smooth positive density proportional to `Z_{s₀}(η) exp(-½⟨η-h,(θΣ_R)⁻¹(η-h)⟩)`". Used at lines 6135–6148 (integration by parts,
association), 6216 and 6508. -/
def ObsEtaDensity.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsBase R h →
    ContDiff ℝ ∞ (torusZ M.N M.ε M.g M.lam M.s₀) ∧ (∀ η, 0 < torusZ M.N M.ε M.g M.lam M.s₀ η) ∧
    ∃ c : ℝ, 0 < c ∧ M.etaLaw R h = volume.withDensity fun η =>
      .ofReal (c * (torusZ M.N M.ε M.g M.lam M.s₀ η * Real.exp (-(1 / 2 * ((η - h) ⬝ᵥ ((M.θ • M.mobility R)⁻¹ *ᵥ (η - h)))))))

/-- **Covariances of the linear observables** (e.obs.Xi, line 6035). Paper: "`0 ≤ cov_{R,h}(X_x,X_y) = (θ⁻¹Σ_R + Σ_R G_R(h) Σ_R)(x,y) ≤ Ξ_R(x-y)`." The square integrability of the linear observables is included. -/
def ObsCovariance.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsBase R h →
    (∀ b : M.Fld, ∀ m : ℝ≥0∞, m ≠ ⊤ → MemLp (M.obs b) m (M.etaLaw R h)) ∧
    ∀ x y, cov[M.obs (Pi.single x 1), M.obs (Pi.single y 1); M.etaLaw R h] = (M.θ⁻¹ • M.mobility R + M.mobility R * M.covAt R h * M.mobility R) x y ∧
      0 ≤ cov[M.obs (Pi.single x 1), M.obs (Pi.single y 1); M.etaLaw R h] ∧ cov[M.obs (Pi.single x 1), M.obs (Pi.single y 1); M.etaLaw R h] ≤ M.xi R x y

/-- **Association** (lines 6148). Paper: "Increasing functions in `L²(R,h)` have a nonnegative covariance. […] For the same reason the law of `h_s` is associated for `s₀ ≤ s < R`." -/
def ObsAssociation.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsBase R h → ∀ s : ℝ, M.s₀ ≤ s → .ofReal s < R → ∀ F F' : M.Fld → ℝ,
    MemLp F 2 (M.obsLaw s R h) → MemLp F' 2 (M.obsLaw s R h) → AEMonotone (M.obsLaw s R h) F → AEMonotone (M.obsLaw s R h) F' → 0 ≤ cov[F, F'; M.obsLaw s R h]

/-- **Translation** (used without comment at lines 6262, 7146, 7158, 7258, 7552 and 7892: the mean of the response is a convolution kernel). The laws of the observations and the response at the translated field are the translates.
With `ResponseSchur` the mean over a translation invariant law of `h` is a convolution kernel, and by symmetry it is even. -/
def ResponseTranslation.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsBase R h → ∀ a : TorusSite M.N,
    (∀ s : ℝ, 0 < s → .ofReal s ≤ R → (M.obsLaw s R h).map (fun k x => k (x + a)) = M.obsLaw s R fun x => h (x + a)) ∧
    ∀ κ : ℝ, 0 < κ → ∀ x y, M.responseMat R (fun z => h (z + a)) κ x y = M.responseMat R h κ (x + a) (y + a)

end Phi44Eps
