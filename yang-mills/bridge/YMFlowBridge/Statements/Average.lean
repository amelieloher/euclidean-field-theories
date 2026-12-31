/-
Uses OpenAI's library (`YM`, Apache License 2.0, commit 3456e5e7); nothing is copied from it.
-/
import YMFlowBridge.Defs.Average
import YM.Price.Intent

/-!
# T5–T7. The derivative at the flat field, the kernel identity, Axiom a.average

The Bridge's block average is `Bridge.Q C b` (`Bridge/Defs/Average.lean`): OpenAI's prediction at the tags drawn
by the quantile rule from the uniform variables `ω`, with the patch `⟨b, 4⟩` and the kernel choices `C` of a sheet
(`Sheet.kernel`, which has `Branches` for every patch: `Sheet.has`). Its function on `ℤ⁴` is `Bridge.q C b i`,
the cover formula at the default tags.

The sheet is fixed before the block factor (Assembly). `r = 4` and `R₀ = r + 4 = 8`.
-/

noncomputable section

namespace Bridge

open YMFlow MeasureTheory YM.RG YM.RG.Supply

/-- **T5. Derivative at the flat field** (A-correspondence.tex:77-82): `q_i(1) = 1`, and there
is one real kernel `ψ` such that the derivative of `t ↦ q_i(exp(tA))` at `0` is `(TA + ∇ψ_A)_{(0,i)}` and
`T ∇φ + ∇ψ_{∇φ} = ∇(φ(b·))`. The Core asks `ψ` to act in the same way on each component of the Lie algebra
separately; for OpenAI's frame this holds because the linearised frame problem is a real quadratic
form acting componentwise. The statement asks only for one real kernel `ψ`. The intended witness is the one of
A-correspondence.tex:80, "$\psi_A(y)=-\sum_z w(z)\Xi_y(z)$, where $\Xi_y$ is the derivative at the flat field of
the frame minimiser~$u_y$"; for OpenAI's frame (`frameTap`) it is
`ψ_A(y) = -Σ_z w(z) (τ_y(z) - τ_y(center))`, with `τ_y(z)` minus the average over the points `w` and the coordinate
orders `o` of the sums of `A` along the routes from `by + z` to `by + w`. (Proof: `q_i(1) = 1` because the frames of the
flat field are trivial; the derivative given by OpenAI's `prices` (YM/PREC/Derivative.lean:147) on an auxiliary torus
which contains the box, transferred to the cover by T4.0 and T4.1; smoothness at the flat field from T4.3; the
exponentials by T0c.) -/
def T5.Stmt (n : ℕ) : Prop :=
  ∀ (p : Sheet (G n)) (b : ℕ+) (hb3 : 3 ≤ (b : ℕ)) (ho : Odd (b : ℕ)),
    (∀ i : Dir, q (n := n) p.kernel b hb3 ho i 1 = 1) ∧
    ∃ ψ : Link ℤ → ℝ,
      (∀ (i : Dir) (A : Field ℤ (Lie (n + 2))),
        HasDerivAt (fun t : ℝ => fun s u : Fin (n + 2) =>
            ((q (n := n) p.kernel b hb3 ho i (expField (t • A)) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) s u))
          (fun s u => (Tbar b 4 8 ψ A ((0 : Pt ℤ), i)).mat s u) 0) ∧
      ∀ φ : Pt ℤ → Lie (n + 2), Tbar b 4 8 ψ (grad φ) = grad fun y => φ (coarseZ b y)

/-- **T6(a). Measurability**: `(U, ω) ↦ Q(U, ω)` is jointly Borel. (Proof: T6.0b
`QuantileMeas.Stmt` and OpenAI's `frameMass_meas`, `predictorMass_meas`, `prediction_meas`.) -/
def T6a.Stmt (n : ℕ) : Prop :=
  ∀ (p : Sheet (G n)) (b : ℕ+) (hb3 : 3 ≤ (b : ℕ)) (ho : Odd (b : ℕ)) {Lc Lf : ℕ+}
    (h : (Lf : ℕ) = b * Lc),
    Measurable fun x : Field (Torus Lf) (SU (n + 2)) × Ω Lc => Q (n := n) p.kernel b hb3 ho h x.1 x.2

/-- **T6.0c. The law of the sampled tags**: for step data whose patch has branches for its kernel (for the kernel of a sheet this is `Sheet.has`), every
T6.0c): for step data whose patch has branches for its kernel (for the kernel of a sheet this is `Sheet.has`), every
field `U` and every assignment `k` of tags, the set of uniform variables which give the tags `k` has probability
`likelihood(U, k)`. (Proof: the frame tags at the coarse points use independent coordinates of `ω`, each with law
`frameMass` by T6.0a; given them, the link tags use independent coordinates with law `predictorMass`, again by
T6.0a; the fibres are measurable by T6.0b and OpenAI's `frameMass_meas`, `predictorMass_meas`
(YM/RG/Measurable.lean:103-144); `Branches` makes every family of masses a probability.) -/
def ChoiceLaw.Stmt : Prop :=
  ∀ {Gg : YM.Gauge} {c f : ℕ+} (S : StepData c f), S.patch.Branches S.kernel Gg →
    ∀ (U : YM.Wilson.Config Gg f) (k : S.Choices),
      omegaLaw c ({ω | choicesOf S U ω = k} : Set (Ω c)) = ENNReal.ofReal (S.likelihood U k)

/-- **T6(b). The law of `Q(U, ·)`**: for each field `U`, the law of `Q(U, ω)` under the uniform
law of `ω`, read in OpenAI's carriers, is the finite mixture `Σ_k likelihood(U, k) δ_{prediction(U, k)}`.
(Proof: the law of the tags is T6.0c, with `Branches` from `Sheet.has`; `read ∘ Q` is the prediction at the sampled
tags, so the law is the image of that finite law under `k ↦ prediction(U, k)`.) -/
def T6b.Stmt (n : ℕ) : Prop :=
  ∀ (p : Sheet (G n)) (b : ℕ+) (hb3 : 3 ≤ (b : ℕ)) (ho : Odd (b : ℕ)) {Lc Lf : ℕ+}
    (h : (Lf : ℕ) = b * Lc) (U : Field (Torus Lf) (SU (n + 2))),
    (omegaLaw Lc).map (fun ω => read (Q (n := n) p.kernel b hb3 ho h U ω)) =
      ∑ k : (stepData p.kernel b hb3 ho h).Choices,
        ENNReal.ofReal ((stepData p.kernel b hb3 ho h).likelihood (read U) k) •
          Measure.dirac ((stepData p.kernel b hb3 ho h).prediction (read U) k)

/-- **T6(c). The density of the block average given `U`**: for penalty one and every real `γ`,
the law of `V = (ζ_e Q_e(U, ω))_e` has density `StepData.density γ U V` with respect to the product of Haar
measures. (Proof: T6(b), the invariance of Haar measure under right translation, T0(d) for `ρ = price` in the noise,
T0(e) for the Haar measures.) -/
def T6c.Stmt (n : ℕ) : Prop :=
  ∀ (p : Sheet (G n)), p.kernel.penalty = 1 → ∀ (b : ℕ+) (hb3 : 3 ≤ (b : ℕ)) (ho : Odd (b : ℕ))
    {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (γ : ℝ) (U : Field (Torus Lf) (SU (n + 2))),
    ((noiseField (n + 2) Lc γ).prod (omegaLaw Lc)).map
        (fun x => fun e => x.1 e * Q (n := n) p.kernel b hb3 ho h U x.2 e) =
      (haarField Lc).withDensity fun V =>
        ENNReal.ofReal ((stepData p.kernel b hb3 ho h).density γ (read U) (read V))

/-- **T7. Axiom a.average** (A-correspondence.tex:46-83): the Bridge's `Q`, with `b`, `r = 4`,
`R₀ = 8`, satisfies every clause of Axiom a.average in the form of `YMFlow.Construction` (`Q_meas` to
`Tbar_grad`), with existential `δ₀`, `q`, `δ₁`, `Cq`, `ψ`. (Proof: T6(a) for measurability; T4.1 and T6(b) for (i)
and (ii), the symmetries in law (F5); T4.0, T4.4a, T4.4b, T4.4c, T0(c) and T0(d) for (iii); T5 and T4.4a for
`Q(1) = 1` and (iv).) -/
def T7.Stmt (n : ℕ) : Prop :=
  ∀ (p : Sheet (G n)) (b : ℕ+) (hb3 : 3 ≤ (b : ℕ)) (ho : Odd (b : ℕ)),
    AverageAxiom (n + 2) b 4 8 (Q (n := n) p.kernel b hb3 ho)

end Bridge
