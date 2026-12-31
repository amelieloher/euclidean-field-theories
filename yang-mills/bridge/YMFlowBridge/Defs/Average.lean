/-
Uses OpenAI's library (`YM`, Apache License 2.0, commit 3456e5e7); nothing is copied from it.
-/
import YMFlowBridge.Defs.Read
import YMFlowBridge.Defs.Sampler
import YMFlowBridge.Defs.Cover
import YM.RG.Block

/-!
# The block average of the Bridge: the functions `Q_e(U, ω)` and `q_i` (targets T6, T7)

"define Q_e(U, ω) for ω ∈ [0,1]^{points ⊔ links} as follows. Frame tags are sampled
at each coarse point from frameMass by the left-closed quantile rule, using ω at that point. Link tags are
then sampled from predictorMass given the two frames, using ω at the link. Q_e is the prediction at those
tags."

* `patchOf b` — OpenAI's patch with block factor `b` and `J = 4` smoothings (`r = 4`).
* `stepData C b h` — OpenAI's `StepData Lc Lf` with that patch and the kernel choices `C`, for `Lf = b Lc`.
* `choicesOf S U ω` — the sampled tags: at the coarse point `y` the quantile of `frameMass` of the field
  read at the embedded site, at `ω (inl y)`; at the coarse link `e` the quantile of `predictorMass` of the
  connector built from the sampled frame tags, at `ω (inr e)`.
* `Q C b` — the Core's `QFun`: `Q h U ω = unread (S.prediction (read U) (choicesOf S (read U) ω))`.
* `q C b i` — the Core's function `q_i` on fields of `ℤ⁴`: the cover formula at the default tags
  (`coverPred₀`), read through `read`/`fromEl`.
* `AverageAxiom N b r R₀ Q` — the clauses of Axiom a.average (02-construction.tex:18-30) for given `Q`, in
  the form of the fields of `YMFlow.Construction` (`Q_meas` to `Tbar_grad`); `δ₀`, `q`, `Cq`, `ψ` are
  existential.
* `CoreSmoothOn q R₀ b δ` — the inner clause of `Construction.q_smooth` for the number `δ`.

**Characterisation** (`Statements/Average.lean`): the law of the tags of `choicesOf` is OpenAI's likelihood
(`ChoiceLaw.Stmt`, T6.0c); `Q` is jointly measurable (`T6a`), the law of `Q h U ·` is the finite mixture
`∑_k likelihood δ_{prediction}` (`T6b`), and with the noise it has OpenAI's `StepData.density` as density (`T6c`).
-/

noncomputable section

namespace Bridge

open YMFlow MeasureTheory

/-- OpenAI's patch with block factor `b` (odd, `b ≥ 3`) and `J = 4` smoothings. -/
def patchOf (b : ℕ+) (hb3 : 3 ≤ (b : ℕ)) (ho : Odd (b : ℕ)) : YM.RG.Patch :=
  ⟨b, 4, le_rfl, hb3, ho⟩

/-- OpenAI's step data from the fine torus of side `Lf = b Lc` to the coarse torus of side `Lc`, with the
patch `patchOf b` and the kernel choices `C`. -/
def stepData (C : YM.RG.KernelChoices) (b : ℕ+) (hb3 : 3 ≤ (b : ℕ)) (ho : Odd (b : ℕ))
    {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) : YM.RG.StepData Lc Lf :=
  ⟨patchOf b hb3 ho, C, by rw [h, mul_comm]; rfl⟩

/-- The tags sampled from the uniform variables `ω` by the quantile rule. -/
def choicesOf {Gg : YM.Gauge} {c f : ℕ+} (S : YM.RG.StepData c f) (U : YM.Wilson.Config Gg f)
    (ω : Ω c) : S.Choices :=
  let t₁ : S.SitesChoice := fun y =>
    quantile (S.patch.frameMass S.kernel (YM.Lattice.expandAt (S.ratio.embed y) U)) (ω (Sum.inl y) : ℝ)
  (t₁, fun e => quantile (S.patch.predictorMass S.kernel (S.connector U t₁ e)) (ω (Sum.inr e) : ℝ))

/-- The functions `Q_e(U, ω)` of the Bridge, all coarse links at once. -/
def Q {n : ℕ} (C : YM.RG.KernelChoices) (b : ℕ+) (hb3 : 3 ≤ (b : ℕ)) (ho : Odd (b : ℕ)) :
    QFun (n + 2) b :=
  fun {_ _} h U ω =>
    unread ((stepData C b hb3 ho h).prediction (read U) (choicesOf (stepData C b hb3 ho h) (read U) ω))

/-- The function `q_i` of the Bridge on fields of `ℤ⁴`: the cover formula at the default tags. On the
small-plaquette locus it is the common value of all tags (`TagIndep`, T4.4a). -/
def q {n : ℕ} (C : YM.RG.KernelChoices) (b : ℕ+) (hb3 : 3 ≤ (b : ℕ)) (ho : Odd (b : ℕ)) (i : Dir)
    (U : Field ℤ (SU (n + 2))) : SU (n + 2) :=
  fromEl (coverPred₀ C (patchOf b hb3 ho) i (read U))

/-- The inner clause of `Construction.q_smooth` (sections/02-construction.tex:24) for the number `δ`: at every
field of `ℤ⁴` whose plaquettes near `(0,i)` have `|U(p)| < δ`, `q_i` is `C^∞` in the exponential chart. -/
def CoreSmoothOn {N : ℕ} (q : Dir → Field ℤ (SU N) → SU N) (R₀ b : ℕ) (δ : ℝ) : Prop :=
  ∀ (i : Dir) (U : Field ℤ (SU N)),
    (∀ p ∈ plaqNear ((0 : Pt ℤ), i) (R₀ * b), absSU (hol U p) < δ) →
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chartSU (q i) (ballLinks (R₀ * b)) U) 0

/-- The clauses of Axiom a.average (sections/02-construction.tex:18-30) for the functions `Q`, with the block
factor `b`, the number `r` of the weight and the radius `R₀`: exactly the fields `Q_meas` to `Tbar_grad` of
`YMFlow.Construction`, with `δ₀`, `q`, `Cq` and `ψ` existential. -/
structure AverageAxiom (N b r R₀ : ℕ) (Q : QFun N b) : Prop where
  /-- `Construction.Q_meas`. -/
  meas : ∀ {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc),
    Measurable fun p : Field (Torus Lf) (SU N) × Ω Lc => Q h p.1 p.2
  /-- `Construction.Q_local`. -/
  local_ : ∀ {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (e : Link (Torus Lc))
    (U U' : Field (Torus Lf) (SU N)) (ω ω' : Ω Lc),
    (∀ f, ldist f (coarsePos h e) ≤ R₀ * b → U f = U' f) →
    (∀ z : Site Lc, pdist (coarsePt h z.base) (coarsePt h e.1) ≤ R₀ * b → ω z = ω' z) →
    Q h U ω e = Q h U' ω' e
  /-- `Construction.Q_gauge`. -/
  gauge : ∀ {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (g : Gauge (Torus Lf) N)
    (U : Field (Torus Lf) (SU N)),
    (omegaLaw Lc).map (fun ω => Q h (gaugeAct g U) ω) =
      (omegaLaw Lc).map (fun ω => gaugeAct (fun y => g (coarsePt h y)) (Q h U ω))
  /-- `Construction.Q_sym`. -/
  sym : ∀ {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (Θ : Sym (Torus Lc))
    (U : Field (Torus Lf) (SU N)),
    (omegaLaw Lc).map (fun ω => Q h ((Θ.lift h).pull U) ω) =
      (omegaLaw Lc).map (fun ω => Θ.pull (Q h U ω))
  /-- `Construction.Q_one`. -/
  one : ∀ {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (ω : Ω Lc), Q h 1 ω = 1
  /-- `Construction.δ₀` to `Construction.Tbar_grad`. -/
  flat : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ q : Dir → Field ℤ (SU N) → SU N,
    (∀ i, YMFlow.DependsOn (q i) {f | ldist f ((0 : Pt ℤ), i) ≤ R₀ * b}) ∧
    (∀ {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (U : Field (Torus Lf) (SU N)) (ω : Ω Lc)
      (e : Link (Torus Lc)),
      (∀ p ∈ plaqNear (coarsePos h e) (R₀ * b), absSU (hol U p) ≤ δ₀) →
      Q h U ω e = q e.2 (translate (coarseZ b (liftPt e.1)) (periodic Lf U))) ∧
    (∃ δ₁ : ℝ, δ₀ < δ₁ ∧ CoreSmoothOn q R₀ b δ₁) ∧
    (∃ Cq : ℕ → ℝ, ∀ (i : Dir) (U : Field ℤ (SU N)),
      (∀ p ∈ plaqNear ((0 : Pt ℤ), i) (R₀ * b), absSU (hol U p) ≤ δ₀) →
      ∀ k : ℕ, ‖iteratedFDeriv ℝ k (chartSU (q i) (ballLinks (R₀ * b)) U) 0‖ ≤ Cq k) ∧
    ∃ ψ : Link ℤ → ℝ,
      (∀ (i : Dir) (A : Field ℤ (Lie N)),
        HasDerivAt (fun t : ℝ => fun s u : Fin N =>
            ((q i (expField (t • A)) : Matrix (Fin N) (Fin N) ℂ) s u))
          (fun s u => (Tbar b r R₀ ψ A ((0 : Pt ℤ), i)).mat s u) 0) ∧
      ∀ φ : Pt ℤ → Lie N, Tbar b r R₀ ψ (grad φ) = grad fun y => φ (coarseZ b y)

end Bridge
