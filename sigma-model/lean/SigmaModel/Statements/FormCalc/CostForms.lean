module

public import SigmaModel.Defs.FormCalc.Box
public import SigmaModel.Defs.FormCalc.Operators
public import SigmaModel.Defs.FormCalc.Products
public import SigmaModel.Statements.Bg.Forms.Links

/-!
# p.cost.forms, x.s1213.site, e.cost.low

The variational problems of the rotation cost and of the response in terms of the closed forms
(paper, L4719–L4749, L4790–L4796, L5405–L5411). The statements on the Hilbert spaces are
`Bg.ResidualUnique`, `Bg.ResidualValue`, `Bg.ResidualSquares`, `Bg.ResidualPenaltyLimit` and
`Bg.HodgeResolventParts`; the relations of the main theorems enter through `Bg.LinkCosts`,
`Bg.LinkGradient` and `Bg.PenaltySpeed`. At `h = ∞` the cost is the infimum without penalty, the
squared norm of the projection onto the kernel of `d` (`CostLimit`). That the kernel is
the closed span of gradients (vanishing cohomology) has no user and is not stated.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ContDiff InnerProductSpace ComplexConjugate Topology

namespace SigmaModel.FormCalc

universe u v

/-- The difference of the cost and of the resolvent of `ℋ`, in a complex of two closed operators: if
`D₀* V = S` then `⟨V,(1+D₁*D₁)⁻¹V⟩ = ⟨V,(1+ℋ₁)⁻¹V⟩ + ⟨S,(1+D₀*D₀)⁻¹S⟩`. With `D₀ = d_w` on functions
this is (e.mob.diff), and L5750 for speeds; for `S = 0` the two pairs agree, which is the last
assertion of p.cost.forms. If `(a, D₀a)` is the pair of `S` and `(Y, T)` the pair of `V`, then the
pair of `V` for the joint graph is `(Y - D₀a, (a, T))`. -/
def HodgeDifference.Stmt : Prop :=
  ∀ (𝕜 : Type v) [RCLike 𝕜] (H₀ H₁ H₂ : Type u)
    [NormedAddCommGroup H₀] [InnerProductSpace 𝕜 H₀] [NormedAddCommGroup H₁]
    [InnerProductSpace 𝕜 H₁] [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    (G₀ : Submodule 𝕜 (WithLp 2 (H₀ × H₁))) (G₁ : Submodule 𝕜 (WithLp 2 (H₁ × H₂)))
    [G₀.HasOrthogonalProjection] [G₁.HasOrthogonalProjection]
    [(jointGraph 𝕜 G₀ G₁).HasOrthogonalProjection],
    (∀ (u : H₀) (v : H₁), WithLp.toLp 2 (u, v) ∈ G₀ → WithLp.toLp 2 (v, (0 : H₂)) ∈ G₁) →
    ∀ (V : H₁) (S : H₀), Bg.GraphAdjoint G₀ V S →
      let mj := minPair (E := H₁) (F := WithLp 2 (H₀ × H₂)) (jointGraph 𝕜 G₀ G₁) V
      ‖minPair G₁ V‖ ^ 2 = ‖mj‖ ^ 2 + ‖minPair G₀ S‖ ^ 2 ∧
      mj = WithLp.toLp 2 ((minPair G₁ V).fst - (minPair G₀ S).snd,
        WithLp.toLp 2 ((minPair G₀ S).fst, (minPair G₁ V).snd))

/-- p.cost.forms/ii for forms of any degree on a finite system with a finite law. `Y = U - δT` with
`dY = μT`, the value `ℳ_h(U) = ⟨U, Y⟩`, and the dual square for every `V ∈ Dom d`. -/
def CostForms.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ) (ν : Measure (Config ι n))
    [IsFiniteMeasure ν] (μ : ℝ), 0 < μ → ∀ U : FormSp 𝕜 ν p,
    let G := extGraph 𝕜 ν (fun _ => 1) p
    let M := minCost (fun _ => (√μ)⁻¹) U
    ∃! P : FormSp 𝕜 ν p × FormSp 𝕜 ν (p + 1),
      Bg.GraphAdjoint G P.2 (U - P.1) ∧ WithLp.toLp 2 (P.1, (μ : 𝕜) • P.2) ∈ G ∧
      M = RCLike.re ⟪U, P.1⟫_𝕜 ∧ M = ‖P.1‖ ^ 2 + μ * ‖P.2‖ ^ 2 ∧
      (∀ T' Z, Bg.GraphAdjoint G T' Z → M ≤ ‖U - Z‖ ^ 2 + μ * ‖T'‖ ^ 2) ∧
      ∀ V D, WithLp.toLp 2 (V, D) ∈ G →
        M - 2 * RCLike.re ⟪U, V⟫_𝕜 + ‖V‖ ^ 2 + μ⁻¹ * ‖D‖ ^ 2 =
          ‖P.1 - V‖ ^ 2 + μ⁻¹ * ‖(μ : 𝕜) • P.2 - D‖ ^ 2

/-- p.cost.forms/iii, the limit `h → ∞`: the cost decreases in the speed `h/√β` and tends to the
infimum without penalty, which is the squared norm of the projection onto the kernel of the closed
`d` (gradients lie in this kernel). -/
def CostLimit.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ) (ν : Measure (Config ι n))
    [IsFiniteMeasure ν] (U : FormSp 𝕜 ν p),
    let G := extGraph 𝕜 ν (fun _ => 1) p
    AntitoneOn (fun v : ℝ => minCost (fun _ => v) U) (Set.Ioi 0) ∧
    Tendsto (fun v : ℝ => minCost (fun _ => v) U) atTop (𝓝 (Bg.HilbertResidual.cost G 0 U)) ∧
    ∃! Y : FormSp 𝕜 ν p, WithLp.toLp 2 (Y, 0) ∈ G ∧
      (∀ V, WithLp.toLp 2 (V, 0) ∈ G → ⟪U - Y, V⟫_𝕜 = 0) ∧
      Bg.HilbertResidual.cost G 0 U = ‖Y‖ ^ 2

/-- The rotation field of a constant matrix on a torus is divergence free, so its pair for the cost
is the pair for `ℋ`: `Y = (1 + μ⁻¹ℋ)⁻¹U_A` (p.cost.forms, last assertion; L5391). -/
def CostTorus.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ), 2 ≤ n → ∀ (β : ℝ) (t w : ℕ) [NeZero t] [NeZero w]
    (A : Matrix (Fin n) (Fin n) ℝ), A.transpose = -A →
    let ν := torusLaw β t w n
    let U : FormSp 𝕜 ν 1 := cls ν (rotArr (fun _ => 1) fun _ => A)
    Bg.GraphAdjoint (extGraph 𝕜 ν (fun _ => 1) 0) U 0 ∧ ∀ s : ℝ, s ≠ 0 →
      let m := minPair (extGraph 𝕜 ν (fun _ => s) 1) U
      minPair (F := PairSp 𝕜 ν 0) (hodgeGraph 𝕜 ν (fun _ => s) 0) U =
        WithLp.toLp 2 (m.fst, WithLp.toLp 2 (0, m.snd))

/-- The cost of a rotation in a region is the square of `boxPair`, and the sum of the costs at the
sites (x.s1213.site). The second component of `boxPair` is `√μ T_{Q,h}`. -/
def BoxCost.Stmt : Prop :=
  ∀ (n t w : ℕ), 0 < n → ∀ (β h : ℝ), 0 < β → 0 < h → ∀ (Q : Finset (Site t w)), Q.Nonempty →
    ∀ (η : Config (Site t w) n) (A : Matrix (Fin n) (Fin n) ℝ), A.transpose = -A →
    let U : Config (Site t w) n → Idx (Site t w) n 1 → ℝ := rotArr (fun _ => 1) fun _ => A
    IsClass (boxCls β Q U η) (boxArr Q U η) ∧
    (Q.card : ℝ) * rotCost (condLaw β Q η) (β / h ^ 2) A = ‖boxPair β h Q U η‖ ^ 2 ∧
    ∑ x : Q, labelCost (fun _ => h / √β) (boxCls β Q U η) x = ‖boxPair β h Q U η‖ ^ 2

/-- `0 ≤ Z(D) ≤ 1` (L4761), it is measurable in the exterior, depends only on the exterior
neighbours and decreases in `h`. -/
def TraceRatioBounds.Stmt : Prop :=
  ∀ (n t w : ℕ), 2 ≤ n → ∀ (β : ℝ), 0 < β → ∀ (a : Site t w) (ℓ : ℕ), 0 < ℓ →
    (∀ h : ℝ, 0 < h → Measurable (traceRatio (n := n) β h a ℓ) ∧
      (∀ η, 0 ≤ traceRatio (n := n) β h a ℓ η ∧ traceRatio β h a ℓ η ≤ 1) ∧
      ∀ η η' : Config (Site t w) n, Set.EqOn η η' (Bg.exteriorNeighbours (square a ℓ)) →
        traceRatio β h a ℓ η = traceRatio β h a ℓ η') ∧
    ∀ h h' : ℝ, 0 < h → h ≤ h' → ∀ η : Config (Site t w) n,
      traceRatio β h' a ℓ η ≤ traceRatio β h a ℓ η

/-- e.cost.low with the resolvent `K = (1 + (r²/β) δd)⁻¹` in place of the spectral projection
`𝟏_{[0,z]}(δd)`. It is a self-adjoint contraction which is the identity on `ker d`, and
`‖dKΦ‖ ≤ ½ √β/r ‖Φ‖`, `‖δdKΦ‖ ≤ (β/r²)‖Φ‖`. The second bound replaces the assertion that
`dKΦ` lies in a spectral subspace of `ℋ₂`; it is used at L4793 and L4940. -/
def SlowTests.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ) (ν : Measure (Config ι n))
    [IsFiniteMeasure ν] (β r : ℝ), 0 < β → 0 < r →
    let G := extGraph 𝕜 ν (fun _ => 1) p
    let K := fun Φ => (minPair (extGraph 𝕜 ν (fun _ => r / √β) p) Φ).fst
    (∀ Φ Ψ, ⟪K Φ, Ψ⟫_𝕜 = ⟪Φ, K Ψ⟫_𝕜) ∧
    ∀ Φ, ‖K Φ‖ ≤ ‖Φ‖ ∧ (WithLp.toLp 2 (Φ, 0) ∈ G → K Φ = Φ) ∧
      ∃ T Z, WithLp.toLp 2 (K Φ, T) ∈ G ∧ WithLp.toLp 2 (T, 0) ∈ extGraph 𝕜 ν (fun _ => 1) (p + 1) ∧
        Bg.GraphAdjoint G T Z ∧ ‖T‖ ≤ √β / (2 * r) * ‖Φ‖ ∧ ‖Z‖ ≤ β / r ^ 2 * ‖Φ‖

/-- p.cost.forms/i, first identity: `M_r[X] = z⟨X, X - F_r⟩ = z⟨DX, (ℋ+z)⁻¹DX⟩` for `z > 0`, on a
finite system with a smooth density. `F_r = z(ℒ+z)⁻¹X` is the first component of the pair of `X` at
speed `z^{-1/2}`; it is an admissible trial and attains the minimum. A centred function is not
needed. -/
def ResponseForms.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (n : ℕ)
    (ν : Measure (Config ι n)) [IsFiniteMeasure ν] (X : Config ι n → ℂ), MemLp X 2 ν →
    ∀ T : FormSp ℂ ν 1, WithLp.toLp 2 (funCls ν X, T) ∈ extGraph ℂ ν (fun _ => 1) 0 →
    ∀ z : ℝ, 0 < z →
      let m := minPair (extGraph ℂ ν (fun _ => (√z)⁻¹) 0) (funCls ν X)
      let F := m.fst
      let DF := ((√z : ℝ) : ℂ) • m.snd
      WithLp.toLp 2 (F, DF) ∈ extGraph ℂ ν (fun _ => 1) 0 ∧
      responseMin ν X z = ‖DF‖ ^ 2 + z * ‖funCls ν X - F‖ ^ 2 ∧
      responseMin ν X z = z * RCLike.re ⟪funCls ν X, funCls ν X - F⟫_ℂ ∧
      responseMin ν X z =
        ‖minPair (F := PairSp ℂ ν 0) (hodgeGraph ℂ ν (fun _ => (√z)⁻¹) 0) T‖ ^ 2

/-- p.cost.forms/i, second identity, for any law with a closable gradient: `1/M_r[X] = 1/(z‖X‖²) +
1/η_r[X]`. The hypothesis `DX ≠ 0` holds for nonzero centred `X` when the gradient has only
constants in its kernel (`Bg.FiniteGap` on a finite system). Without it both minima may be zero. The
minimum over `F` is taken first over the component orthogonal to `X`, as in the paper. -/
def ResponseReciprocal.Stmt : Prop :=
  ∀ {ι : Type u} [MeasurableSpace ι] {n : ℕ} (μ : Measure (Config ι n))
    (p : WithLp 2 (FunL2 μ × FormL2 μ)),
    (∀ d, WithLp.toLp 2 ((0 : FunL2 μ), d) ∈ gradGraph μ → d = 0) →
    p ∈ gradGraph μ → p.fst ≠ 0 → p.snd ≠ 0 →
    ∀ (X : Config ι n → ℂ), p.fst =ᵐ[μ] X → ∀ z : ℝ, 0 < z →
      0 < responseMin μ X z ∧ 0 < mobilityMin μ X z ∧
      (responseMin μ X z)⁻¹ = (z * ‖p.fst‖ ^ 2)⁻¹ + (mobilityMin μ X z)⁻¹

end SigmaModel.FormCalc
