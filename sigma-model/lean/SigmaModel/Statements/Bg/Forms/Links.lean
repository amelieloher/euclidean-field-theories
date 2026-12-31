module

public import SigmaModel.Defs.FormCalc.Laws
public import SigmaModel.Defs.Gradient
public import SigmaModel.Statements.Bg.Laws.CondTower
public import SigmaModel.Statements.Bg.Oper.HilbertResidual
public import SigmaModel.Statements.Bg.Oper.Spectrum

/-!
# b.form-complex: the operators are those of the main statements

The main statements use the relations `IsCodiff`, `IsExterior`, `IsDivergence`, the numbers
`rotCost`, `hodgePairing`, and the graph `gradGraph` (`Defs/Forms.lean`, `Defs/Gradient.lean`;
paper, L213–L246, L369–L423). Here each of them is expressed by `extGraph`, `hodgeGraph` and
`minPair`. This is the only place where the two descriptions meet (choice G17). Users: p.cost.forms,
t.cost, t.mob, e.scr.hole, e.mass.pairing, p.range.heat, and `Statements/Model`.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.Bg

open FormCalc

/-- The finite-volume laws have smooth densities: a conditional law, the same law with a weight
`e^{-K}` (L5729, not normalised again), and a torus law. The constant is the logarithm of the
normalisation. On the spheres `½|q_x - q_y|² = 1 - q_x·q_y`. -/
def LawInstances.Stmt : Prop :=
  ∀ (n t w : ℕ), 0 < n → ∀ β : ℝ,
    (∀ (Q : Finset (Site t w)) (η : Config (Site t w) n), ∃ c : ℝ,
      ∀ K : (Q → Amb n) → ℝ, Continuous K →
        (condLaw β Q η).withDensity (fun q => ENNReal.ofReal (Real.exp (-K (ambient q)))) =
          expLaw fun u => pairPotential β (bondCount (Subtype.val : Q → Site t w))
            (exteriorField Q η) u + c + K u) ∧
    ∀ [NeZero t] [NeZero w], ∃ c : ℝ, torusLaw β t w n =
      expLaw fun u => pairPotential β (bondCount (id : Site t w → Site t w)) (fun _ => 0) u + c

/-- Fields of the main statements and their classes. The `L²` norms agree, and every class is that
of a field which is a form at every configuration. -/
def LinkFields.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] (n : ℕ) (ν : Measure (Config ι n)) [IsFiniteMeasure ν],
    (∀ W, IsOneForm ν W → IsClass (oneCls ℝ ν W) (fun q => oneArr fun x i => W q x i) ∧
      oneFormSq ν W = ‖oneCls ℝ ν W‖ ^ 2) ∧
    (∀ V, IsTwoForm ν V → IsClass (twoCls ν V) (fun q => twoArr (V q)) ∧
      twoFormSq ν V = ‖twoCls ν V‖ ^ 2) ∧
    (∀ W W', IsOneForm ν W → IsOneForm ν W' →
      ∫ q, ∑ x, inner ℝ (W q x) (W' q x) ∂ν = ⟪oneCls ℝ ν W, oneCls ℝ ν W'⟫_ℝ) ∧
    (∀ v : FormSp ℝ ν 1, ∃ W, IsOneForm ν W ∧ v = oneCls ℝ ν W) ∧
    (∀ v : FormSp ℝ ν 2, ∃ V, IsTwoForm ν V ∧ v = twoCls ν V) ∧
    (∀ f : Config ι n → ℝ, MemLp f 2 ν → IsClass (funCls ν f) (fun q => funArr (f q)) ∧
      ∫ q, f q ^ 2 ∂ν = ‖funCls ν f‖ ^ 2) ∧
    ∀ v : FormSp ℝ ν 0, ∃ f, MemLp f 2 ν ∧ v = funCls ν f

/-- The relations of the main statements are the closed operators at unit speeds. A smooth form of
degree one is a coefficient field `a`, by `⟨a_x, v_x⟩`, and its components `Π a` and `da` are those
of `SmoothForm.val` and `SmoothForm.ext`. -/
def LinkRelations.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] (n : ℕ) (ν : Measure (Config ι n)) [IsFiniteMeasure ν],
    (∀ V W, IsTwoForm ν V → IsOneForm ν W →
      (IsCodiff ν V W ↔
        GraphAdjoint (extGraph ℝ ν (fun _ => 1) 1) (twoCls ν V) (oneCls ℝ ν W))) ∧
    (∀ α b, IsOneForm ν α → IsTwoForm ν b →
      (IsExterior ν α b ↔
        WithLp.toLp 2 (oneCls ℝ ν α, twoCls ν b) ∈ extGraph ℝ ν (fun _ => 1) 1)) ∧
    ∀ α f, IsOneForm ν α → MemLp f 2 ν →
      (IsDivergence ν α f ↔
        GraphAdjoint (extGraph ℝ ν (fun _ => 1) 0) (oneCls ℝ ν α) (funCls ν f))

/-- A positive penalty is a constant speed: the pair at penalty `μ` is `(Y, T)` where the minimal
pair at speed `μ^{-1/2}` is `(Y, √μ T)`. For `μ = β/h²` the speed is `h/√β` (L5735). -/
def PenaltySpeed.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ) (ν : Measure (Config ι n))
    [IsFiniteMeasure ν] (μ : ℝ), 0 < μ → ∀ U : FormSp 𝕜 ν p,
    let m := minPair (extGraph 𝕜 ν (fun _ => (√μ)⁻¹) p) U
    HilbertResidual.cost (extGraph 𝕜 ν (fun _ => 1) p) μ U = ‖m‖ ^ 2 ∧
    ∀ Y T, HilbertResidual.IsResidual (extGraph 𝕜 ν (fun _ => 1) p) μ U Y T ↔
      Y = m.fst ∧ ((√μ : ℝ) : 𝕜) • T = m.snd

/-- The cost of a rotation (e.cost), before division by the volume, for every penalty `w ≥ 0`
including zero, and the Hodge pairing (e.hodge) for a positive parameter. -/
def LinkCosts.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] (n : ℕ) (ν : Measure (Config ι n)) [IsFiniteMeasure ν],
    0 < Fintype.card ι →
    (∀ (A : Matrix (Fin n) (Fin n) ℝ), A.transpose = -A →
      IsOneForm ν (rotField A) ∧ ∀ w : ℝ, 0 ≤ w → (Fintype.card ι : ℝ) * rotCost ν w A =
        HilbertResidual.cost (extGraph ℝ ν (fun _ => 1) 1) w (oneCls ℝ ν (rotField A))) ∧
    ∀ U, IsOneForm ν U → ∀ s : ℝ, 0 < s →
      hodgePairing ν s U = ‖minPair (hodgeGraph ℝ ν (fun _ => √s) 0) (oneCls ℝ ν U)‖ ^ 2

/-- The complex gradient graph on a finite set of sites is `extGraph` in degree zero. The components
agree, because the factor `(p!)^{-1/2}` is one in degrees zero and one. The heat semigroup is that
of the form calculus. -/
def LinkGradient.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (n : ℕ)
    (μ : Measure (Config ι n)) [IsFiniteMeasure μ],
    ∃ (J₀ : FunL2 μ ≃ₗᵢ[ℂ] FormSp ℂ μ 0) (J₁ : FormSp ℂ μ 1 →ₗᵢ[ℂ] FormL2 μ),
      (∀ F, ∀ᵐ q ∂μ, ∀ I, (J₀ F : Config ι n → Arr ℂ ι n 0) q I = F q) ∧
      (∀ T, ∀ᵐ z ∂μ.prod Measure.count, ∀ i,
        J₁ T z i = (T : Config ι n → Arr ℂ ι n 1) z.1 fun _ => (z.2, i)) ∧
      (∀ F d, WithLp.toLp 2 (F, d) ∈ gradGraph μ ↔
        ∃ T, d = J₁ T ∧ WithLp.toLp 2 (J₀ F, T) ∈ extGraph ℂ μ (fun _ => 1) 0) ∧
      (∀ T f, GraphAdjoint (gradGraph μ) (J₁ T) f ↔
        GraphAdjoint (extGraph ℂ μ (fun _ => 1) 0) T (J₀ f)) ∧
      ∀ P₀, Spectrum.IsFormCalculus (extGraph ℂ μ (fun _ => 1) 0) P₀ →
        ∀ (t : ℝ) (F : FunL2 μ), J₀ (heat μ t F) = P₀ (Spectrum.heatSymbol t) (J₀ F)

end SigmaModel.Bg
