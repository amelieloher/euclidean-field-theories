module

public import SigmaModel.Statements.Main

/-!
# The three main theorems of Paper 2

Source: Paper 2, quoted as P2:L1234. Theorems t.gap, t.range and t.time, each as one `Prop`. The laws are those of
Theorem E: `IsModelLaw n a β R μ` says that `μ` is the law on the torus of an integer side `R ≥ 3`, `R ≥ a r_β`, or
the periodic plane limit, for which `R = 0`. The constants depend on `n` and `a` only, in t.time also on `l`.
A pair `p ∈ gradGraph μ` is a function `p.fst = F` of the form domain with its gradient `p.snd = DF`.
Functions are complex, and scalar products are antilinear in the first entry (P2:L223).
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

/-! ### The spectral gap -/

/-- **Theorem t.gap, spectral gap** (P2:L285–L292). -/
def TheoremGap.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a → ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ], IsModelLaw n a β R μ →
      ENNReal.ofReal (c / tBeta n β) ≤ gap μ ∧ gap μ ≤ gapInv μ ∧ gapInv μ ≤ ENNReal.ofReal (C / tBeta n β)

/-! ### The range of the inverse on gradients -/

/-- The length `ξ_z = (r_β⁻² + z/β)^{-1/2}` of (e.range), P2:L302, for `β > 0` and `z ≥ 0`. -/
noncomputable def rangeLength (n : ℕ) (β z : ℝ) : ℝ := (rBeta n β ^ (-2 : ℤ) + z / β).sqrt⁻¹

section

variable {ι : Type*} [MeasurableSpace ι] {n : ℕ}

/-- `X = (ℋ + z)⁻¹ V` on the closed span of gradients (P2:L252–L254, L303–L305), as a relation. On this span
`ℋ = DD*`, on the plane by definition and on a torus because gradients are closed forms (P2:L6351). So `X` is a limit of
gradients, `v = D*X`, `W = Dv = ℋX`, and `W + z X = V`. For `z ≥ 0` there is at most one such `X`; that there is one
for each gradient `V` is part of t.range. -/
def IsGradientInverse (μ : Measure (Config ι n)) (z : ℝ) (V X : FormL2 μ) : Prop :=
  X ∈ closure {Y : FormL2 μ | ∃ u : FunL2 μ, WithLp.toLp 2 (u, Y) ∈ gradGraph μ} ∧
    ∃ (v : FunL2 μ) (W : FormL2 μ), (∀ p ∈ gradGraph μ, ⟪v, p.fst⟫_ℂ = ⟪X, p.snd⟫_ℂ) ∧
      WithLp.toLp 2 (v, W) ∈ gradGraph μ ∧ W + (z : ℂ) • X = V

/-- `𝟙_A X`, the components of a one-form with site labels in `A` (P2:L317–L319). -/
noncomputable def formRestrict [MeasurableSingletonClass ι] {μ : Measure (Config ι n)} (A : Finset ι)
    (X : FormL2 μ) : FormL2 μ :=
  ((Lp.memLp X).indicator (measurable_snd A.measurableSet)).toLp _

/-- `p = (F, DF)` for a centred function `F` of the form domain which is supported on `A` (P2:L312): almost surely
`F` is a measurable function of the spins in `A` (P2:L216–L217). -/
structure IsCentredOn (μ : Measure (Config ι n)) (A : Finset ι) (p : WithLp 2 (FunL2 μ × FormL2 μ)) : Prop where
  /-- `F` is in the form domain and `p.snd = DF` -/
  mem : p ∈ gradGraph μ
  /-- `𝔼[F] = 0` -/
  centred : (∫ q, p.fst q ∂μ) = 0
  /-- `F` depends on the spins in `A` only -/
  supported : ∃ F : Config A n → ℂ, Measurable F ∧ p.fst =ᵐ[μ] fun q => F (A.restrict q)

/-- `p = (F, DF)` for a real smooth centred `O(n)`-invariant function `F` of the spins in `A` (P2:L322–L323). -/
def IsInvariantTest (μ : Measure (Config ι n)) (A : Finset ι) (p : WithLp 2 (FunL2 μ × FormL2 μ)) : Prop :=
  ∃ F : LocalFun ι n, F.sites ⊆ A ∧ (∀ q, (F.val q).im = 0) ∧
    (∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config ι n), F.val (rotConfig g q) = F.val q) ∧ (∫ q, F.val q ∂μ) = 0 ∧
    p.fst =ᵐ[μ] F.val ∧ p.snd =ᵐ[μ.prod Measure.count] fun z => F.grad z.1 z.2

end

/-- **Theorem t.range, range on gradients** (P2:L310–L331). `ℛ_z(G, F)` is `⟪DG, X⟫` with `X = (ℋ + z)⁻¹ DF`.
* First clause: the inverse exists and is unique, also at `z = 0`.
* Second clause: the two upper bounds. The hypothesis on `s` is `s ≤ dist(A₀, A₁)`. If a set is empty it holds for
  every `s`, and both left sides vanish.
* Third clause: the tests. The two conditions on `siteDist` are `c ξ ≤ dist(A₀, A₁)` and `diam(A₀ ∪ A₁) ≤ C ξ`. The
  tests may depend on `β`, `z` and the law; the same tests serve all `v`. -/
def TheoremRange.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a → ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ], IsModelLaw n a β R μ →
      (∀ z : ℝ, 0 ≤ z → z ≤ β → ∀ F ∈ gradGraph μ, ∃! X, IsGradientInverse μ z F.snd X) ∧
      ∀ z : ℝ, 0 ≤ z → z ≤ β → let ξ := rangeLength n β z
        (∀ (A₀ A₁ : Finset (Site R R)) (F G : WithLp 2 (FunL2 μ × FormL2 μ)) (X : FormL2 μ),
          IsCentredOn μ A₀ F → IsCentredOn μ A₁ G → IsGradientInverse μ z F.snd X →
          ∀ s : ℕ, (∀ x ∈ A₀, ∀ y ∈ A₁, s ≤ siteDist x y) →
            ‖⟪G.snd, X⟫_ℂ‖ ≤ C * Real.exp (-(c * s / ξ)) * ‖G.fst‖ * ‖F.fst‖ ∧
            √β / ξ * ‖formRestrict A₁ X‖ ≤ C * Real.exp (-(c * s / ξ)) * ‖F.fst‖) ∧
        ∃ (A₀ A₁ : Finset (Site R R)) (F G : WithLp 2 (FunL2 μ × FormL2 μ)), A₀.Nonempty ∧ A₁.Nonempty ∧
          IsInvariantTest μ A₀ F ∧ IsInvariantTest μ A₁ G ∧ ‖F.fst‖ ≤ 1 ∧ ‖G.fst‖ ≤ 1 ∧
          (∀ x ∈ A₀, ∀ y ∈ A₁, c * ξ ≤ siteDist x y) ∧
          (∀ x ∈ A₀ ∪ A₁, ∀ y ∈ A₀ ∪ A₁, (siteDist x y : ℝ) ≤ C * ξ) ∧
          ‖F.snd‖ ^ 2 + ‖G.snd‖ ^ 2 ≤ C * β / ξ ^ 2 ∧
          (∀ v : ℝ, 0 ≤ v → v ≤ min β (β / ξ ^ 2) →
            ∀ X, IsGradientInverse μ v F.snd X → c ≤ (⟪G.snd, X⟫_ℂ).re) ∧
          ∀ X, IsGradientInverse μ z F.snd X → c ≤ √β / ξ * ‖formRestrict A₁ X‖

/-! ### Time correlations of a spin -/

/-- **Theorem t.time, time correlations of a spin** (P2:L336–L351). `C_l(t)` is `corrHarmonic μ l t 0 0`, by the
semigroup `e^{-tℒ}`, on the plane as on the tori; `p_l` is `harmonicExponent n l`. The
integral over all times converges; this is part of the statement. -/
def TheoremTime.Stmt : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a → ∀ l : ℕ, 1 ≤ l →
    ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ], IsModelLaw n a β R μ →
        (∀ t : ℝ, tBeta n β ≤ t →
          0 ≤ corrHarmonic μ l t (0 : Site R R) 0 ∧
          corrHarmonic μ l t (0 : Site R R) 0 ≤
            C * β ^ (-harmonicExponent n l) * Real.exp (-(c * t / tBeta n β))) ∧
        IntegrableOn (fun t => corrHarmonic μ l t (0 : Site R R) 0) (Set.Ioi 0) ∧
        c * (tBeta n β * β ^ (-harmonicExponent n l)) ≤ (∫ t in Set.Ioi (0 : ℝ), corrHarmonic μ l t (0 : Site R R) 0) ∧
        (∫ t in Set.Ioi (0 : ℝ), corrHarmonic μ l t (0 : Site R R) 0) ≤ C * (tBeta n β * β ^ (-harmonicExponent n l))

end SigmaModel
