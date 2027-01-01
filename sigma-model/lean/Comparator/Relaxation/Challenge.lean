module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# The relaxation theorems
-/

@[expose] public noncomputable section

namespace SigmaModelComparator.Relaxation

section

open MeasureTheory
open scoped ENNReal

/-- The ambient space `ℝ^n` of one spin. -/
abbrev Amb (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The spin space `𝕊^d ⊂ ℝ^n`, `d = n - 1`. -/
abbrev Sph (n : ℕ) : Type := Metric.sphere (0 : Amb n) 1

/-- A measure divided by its total mass. -/
noncomputable def normalize {α : Type*} [MeasurableSpace α] (ν : Measure α) : Measure α :=
  (ν Set.univ)⁻¹ • ν

/-- Uniform probability measure `ω_d` on the sphere. -/
noncomputable def sphUnif (n : ℕ) : Measure (Sph n) :=
  normalize (volume : Measure (Amb n)).toSphere

/-- Spin configurations on a set of sites. -/
abbrev Config (ι : Type*) (n : ℕ) : Type _ := ι → Sph n

/-- Sites of the torus of periods `t, w`; the plane `ℤ²` for `t = w = 0`. -/
abbrev Site (t w : ℕ) : Type := ZMod t × ZMod w

/-- The two unit steps `e₁, e₂`. -/
def step (t w : ℕ) : Fin 2 → Site t w := ![(1, 0), (0, 1)]

/-- Graph distance on a torus with both periods at least three, or on `ℤ²`. -/
def siteDist {t w : ℕ} (x y : Site t w) : ℕ :=
  (x.1 - y.1).valMinAbs.natAbs + (x.2 - y.2).valMinAbs.natAbs

/-- Energy of the bond from `x` in direction `i`, times `β`. -/
noncomputable def bondEnergy {n t w : ℕ} (β : ℝ) (q : Config (Site t w) n) (x : Site t w)
    (i : Fin 2) : ℝ :=
  β / 2 * ‖((q x : Sph n) : Amb n) - (q (x + step t w i) : Sph n)‖ ^ 2

/-- Base points of the bonds in direction `i` which meet the set `Q`. -/
def bondsMeeting {t w : ℕ} (Q : Finset (Site t w)) (i : Fin 2) : Finset (Site t w) :=
  Q ∪ Q.image fun x => x - step t w i

/-- The energy of all bonds meeting the set `Q`, multiplied by `β` and counted once per bond. -/
noncomputable def energyOn {n t w : ℕ} (β : ℝ) (Q : Finset (Site t w)) (q : Config (Site t w) n) : ℝ :=
  ∑ i : Fin 2, ∑ x ∈ bondsMeeting Q i, bondEnergy β q x i

/-- The total energy `𝒱` on a torus. -/
noncomputable def torusEnergy {n t w : ℕ} [NeZero t] [NeZero w] (β : ℝ) (q : Config (Site t w) n) : ℝ :=
  energyOn β Finset.univ q

/-- Product probability measure on the spins of a finite set of sites. -/
noncomputable def productUnif (ι : Type*) [Fintype ι] (n : ℕ) : Measure (Config ι n) :=
  Measure.pi fun _ => sphUnif n

/-- The Gibbs law on the torus of periods `t, w` at inverse temperature `β`. -/
noncomputable def torusLaw (β : ℝ) (t w : ℕ) [NeZero t] [NeZero w] (n : ℕ) :
    Measure (Config (Site t w) n) :=
  normalize ((productUnif (Site t w) n).withDensity fun q => ENNReal.ofReal (Real.exp (-torusEnergy β q)))

/-- Action of an orthogonal map on one spin. -/
def rotSpin {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (v : Sph n) : Sph n :=
  ⟨g v, by simp⟩

/-- Simultaneous rotation of all spins. -/
def rotConfig {ι : Type*} {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config ι n) : Config ι n :=
  fun x => rotSpin g (q x)

end

section

open Real

/-- The logarithmic length scale `Φ(b) = (2πb - log b)/(n-2)`. -/
noncomputable def logLength (n : ℕ) (b : ℝ) : ℝ := (2 * π * b - log b) / ((n : ℝ) - 2)

/-- The unit of length `r_β = e^{Φ(β)}`. -/
noncomputable def rBeta (n : ℕ) (β : ℝ) : ℝ := exp (logLength n β)

/-- The unit of time `T_β = r_β²/β`. -/
noncomputable def tBeta (n : ℕ) (β : ℝ) : ℝ := rBeta n β ^ 2 / β

end

section

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- The inclusion `f ↦ (f, 0)`. -/
noncomputable def inlL2 (H₁ H₂ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] : H₁ →L[ℂ] WithLp 2 (H₁ × H₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H₁ H₂).symm.toContinuousLinearMap ∘L ContinuousLinearMap.inl ℂ H₁ H₂

/-- `(1 + D*D)⁻¹` for the operator `D` with graph `G`. -/
noncomputable def graphResolvent (G : Submodule ℂ (WithLp 2 (H₁ × H₂))) [G.HasOrthogonalProjection] :
    H₁ →L[ℂ] H₁ :=
  WithLp.fstL 2 ℂ H₁ H₂ ∘L G.starProjection ∘L inlL2 H₁ H₂

/-- The multiplier `e^{-t(1/s - 1)}` for `s > 0` and zero otherwise, used to obtain `e^{-tD*D}` from the
resolvent. -/
noncomputable def heatSymbol (t s : ℝ) : ℝ := if 0 < s then Real.exp (-t * (s⁻¹ - 1)) else 0

/-- `e^{-tD*D}` for the operator `D` with graph `G`; the identity for `t ≤ 0`. -/
noncomputable def graphHeat (G : Submodule ℂ (WithLp 2 (H₁ × H₂))) [G.HasOrthogonalProjection] (t : ℝ) :
    H₁ →L[ℂ] H₁ :=
  if 0 < t then cfc (heatSymbol t) (graphResolvent G) else 1

end

section

open MeasureTheory
open scoped ENNReal ContDiff ComplexConjugate

variable {ι : Type*} {n : ℕ}

/-- A smooth function of finitely many spins, with a smooth extension to the ambient space. -/
structure LocalFun (ι : Type*) (n : ℕ) where
  /-- the sites on which the function depends -/
  sites : Finset ι
  /-- the extension to the ambient space -/
  toFun : (sites → Amb n) → ℂ
  /-- smoothness of the extension -/
  smooth : ContDiff ℝ ∞ toFun

namespace LocalFun

/-- The value on a spin configuration. -/
def val (F : LocalFun ι n) (q : Config ι n) : ℂ := F.toFun fun x => (q x : Amb n)

open Classical in
/-- Ambient gradient in the spin at `x`; zero off the sites of `F`. -/
noncomputable def ambGrad (F : LocalFun ι n) (q : Config ι n) (x : ι) (i : Fin n) : ℂ :=
  if h : x ∈ F.sites then
    fderiv ℝ F.toFun (fun y => (q y : Amb n)) (Pi.single ⟨x, h⟩ (EuclideanSpace.single i (1 : ℝ)))
  else 0

/-- The spherical gradient `D_x F = Π_{q_x} ∇_x F`. -/
noncomputable def grad (F : LocalFun ι n) (q : Config ι n) (x : ι) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun i =>
    F.ambGrad q x i - ((q x : Amb n) i : ℂ) * ∑ j, ((q x : Amb n) j : ℂ) * F.ambGrad q x j

end LocalFun

section Closed

/-- `L²(μ)`, complex valued. -/
abbrev FunL2 (μ : Measure (Config ι n)) : Type _ := Lp ℂ 2 μ

variable [MeasurableSpace ι]

/-- Square integrable one-forms: `ℂ^n`-valued functions of the configuration and the site, with
counting measure on sites. -/
abbrev FormL2 (μ : Measure (Config ι n)) : Type _ :=
  Lp (EuclideanSpace ℂ (Fin n)) 2 (μ.prod (Measure.count : Measure ι))

/-- The graph of the closed gradient `D`, given by the closure of the span of smooth function and gradient
pairs. -/
noncomputable def gradGraph (μ : Measure (Config ι n)) : Submodule ℂ (WithLp 2 (FunL2 μ × FormL2 μ)) :=
  (Submodule.span ℂ {p | ∃ F : LocalFun ι n,
    p.fst =ᵐ[μ] F.val ∧ p.snd =ᵐ[μ.prod Measure.count] fun z => F.grad z.1 z.2}).topologicalClosure

instance (μ : Measure (Config ι n)) : CompleteSpace (gradGraph μ) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The heat semigroup `e^{-tℒ}`, `ℒ = D*D`, of the stationary spin diffusion, for `t ≥ 0`. -/
noncomputable def heat (μ : Measure (Config ι n)) (t : ℝ) : FunL2 μ →L[ℂ] FunL2 μ :=
  graphHeat (gradGraph μ) t

/-- Variance of a square integrable function. -/
noncomputable def varL2 (μ : Measure (Config ι n)) (f : Config ι n → ℂ) : ℝ :=
  ∫ q, ‖f q - ∫ q', f q' ∂μ‖ ^ 2 ∂μ

/-- The spectral gap `λ`, the infimum of `‖Df‖²/Var f` over nonconstant functions in the form domain. -/
noncomputable def gap (μ : Measure (Config ι n)) : ℝ≥0∞ :=
  ⨅ (p : WithLp 2 (FunL2 μ × FormL2 μ)) (_ : p ∈ gradGraph μ) (_ : 0 < varL2 μ p.fst),
    ENNReal.ofReal (‖p.snd‖ ^ 2 / varL2 μ p.fst)

/-- Invariance under simultaneous `SO(n)` rotations, almost surely. -/
def IsSOInvariant (μ : Measure (Config ι n)) (f : Config ι n → ℂ) : Prop :=
  ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, LinearMap.det (g.toLinearEquiv : Amb n →ₗ[ℝ] Amb n) = 1 →
    (fun q => f (rotConfig g q)) =ᵐ[μ] f

/-- The invariant gap `λ_inv`: the same infimum over `SO(n)`-invariant functions. -/
noncomputable def gapInv (μ : Measure (Config ι n)) : ℝ≥0∞ :=
  ⨅ (p : WithLp 2 (FunL2 μ × FormL2 μ)) (_ : p ∈ gradGraph μ) (_ : 0 < varL2 μ p.fst)
    (_ : IsSOInvariant μ p.fst), ENNReal.ofReal (‖p.snd‖ ^ 2 / varL2 μ p.fst)

end Closed

end

section

open MeasureTheory Filter
open scoped Topology ContDiff NNReal

variable {n : ℕ}

/-- Real tensors of rank `l` over `ℝ^n`. -/
abbrev Tensor (n l : ℕ) : Type := EuclideanSpace ℝ (Fin l → Fin n)

/-- The symmetric tensors all of whose contractions of two indices vanish. -/
def symTraceless (n l : ℕ) : Submodule ℝ (Tensor n l) where
  carrier := {T | (∀ (σ : Equiv.Perm (Fin l)) (I : Fin l → Fin n), T (I ∘ σ) = T I) ∧
    ∀ (a b : Fin l), a ≠ b → ∀ I : Fin l → Fin n,
      ∑ k, T (Function.update (Function.update I a k) b k) = 0}
  add_mem' h h' := ⟨fun σ I => by simp [h.1 σ I, h'.1 σ I], fun a b hab I => by
    simp [Finset.sum_add_distrib, h.2 a b hab I, h'.2 a b hab I]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' c T h := ⟨fun σ I => by simp [h.1 σ I], fun a b hab I => by
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, h.2 a b hab I, mul_zero]⟩

/-- The tensor power `q^{⊗l}`. -/
noncomputable def tensorPow (l : ℕ) (v : Amb n) : Tensor n l := WithLp.toLp 2 fun I => ∏ a, v (I a)

/-- `H_l(q)`: the symmetric traceless part of `q^{⊗l}` divided by its norm. -/
noncomputable def harmonic (l : ℕ) (v : Amb n) : Tensor n l :=
  ‖(symTraceless n l).starProjection (tensorPow l v)‖⁻¹ • (symTraceless n l).starProjection (tensorPow l v)

/-- The normalized harmonic tensor has norm at most one. -/
theorem norm_harmonic_le (l : ℕ) (v : Amb n) : ‖harmonic l v‖ ≤ 1 := by
  unfold harmonic
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one

/-- The tensor-power map is continuous. -/
theorem continuous_tensorPow (l : ℕ) : Continuous (tensorPow l : Amb n → Tensor n l) := by
  unfold tensorPow
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun I => continuous_finsetProd _ fun a _ => ?_)
  fun_prop

/-- The normalized harmonic tensor is measurable. -/
theorem measurable_harmonic (l : ℕ) : Measurable (harmonic l : Amb n → Tensor n l) := by
  have h : Continuous fun v : Amb n => (symTraceless n l).starProjection (tensorPow l v) :=
    (ContinuousLinearMap.continuous _).comp (continuous_tensorPow l)
  unfold harmonic
  exact h.norm.measurable.inv.smul h.measurable

section

variable {ι : Type*}

/-- Each component of the normalized harmonic tensor is square integrable under a finite measure. -/
theorem memLp_harmonic (μ : Measure (Config ι n)) [IsFiniteMeasure μ] (l : ℕ) (x : ι) (I : Fin l → Fin n) :
    MemLp (fun q : Config ι n => ((harmonic l (q x : Amb n) I : ℝ) : ℂ)) 2 μ := by
  refine MemLp.of_bound (C := 1) ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    have h1 : Measurable fun q : Config ι n => (q x : Amb n) := by fun_prop
    have h2 : Measurable fun T : Tensor n l => T I := by fun_prop
    exact Complex.measurable_ofReal.comp (h2.comp ((measurable_harmonic l).comp h1))
  · refine ae_of_all _ fun q => ?_
    rw [Complex.norm_real]
    exact (PiLp.norm_apply_le _ I).trans (norm_harmonic_le l _)

/-- One component of the spin tensor `H_l(q_x)` in `L²(μ)`. -/
noncomputable def harmonicL2 (μ : Measure (Config ι n)) [IsFiniteMeasure μ] (l : ℕ) (x : ι)
    (I : Fin l → Fin n) : FunL2 μ :=
  (memLp_harmonic μ l x I).toLp _

/-- The stationary correlation `C_l(t;x,y) = 𝔼[H_l(q_x(0)) · H_l(q_y(t))]` for `t ≥ 0`, all tensor
indices contracted. -/
noncomputable def corrHarmonic [MeasurableSpace ι] (μ : Measure (Config ι n)) [IsFiniteMeasure μ] (l : ℕ)
    (t : ℝ) (x y : ι) : ℝ :=
  ∑ I : Fin l → Fin n, (inner ℂ (harmonicL2 μ l x I) (heat μ t (harmonicL2 μ l y I))).re

end

end

section

open MeasureTheory Filter
open scoped Topology

variable {n : ℕ}

/-- The integer under a coordinate of the plane `Site 0 0 = ℤ²`. -/
def coordInt (a : ZMod 0) : ℤ := a

/-- The projection of the plane onto the torus of side `R`. -/
def toTorus (R : ℕ) (x : Site 0 0) : Site R R := ((coordInt x.1 : ZMod R), (coordInt x.2 : ZMod R))

/-- `μ` is the periodic plane limit: on every finite set of sites the marginals of `μ_R`
converge weakly to that of `μ` as `R → ∞` through all integers `R ≥ 3`. -/
def IsPlaneLimit (β : ℝ) (μ : Measure (Config (Site 0 0) n)) : Prop :=
  ∀ (A : Finset (Site 0 0)) (f : C(Config A n, ℝ)),
    Tendsto (fun R : ℕ => ∫ q, f (fun a => q (toTorus (R + 3) a)) ∂torusLaw β (R + 3) (R + 3) n) atTop
      (𝓝 (∫ q, f (fun a => q a) ∂μ))

end

section

open MeasureTheory Filter
open scoped Topology ContDiff NNReal ENNReal

/-- The laws of Theorem E at inverse temperature `β`: `μ_R` for an integer `R ≥ a r_β`, and the
periodic plane limit, for which the period is `0`, so that `Site 0 0 = ℤ²`. -/
inductive IsModelLaw (n : ℕ) (a β : ℝ) : (R : ℕ) → Measure (Config (Site R R) n) → Prop
  /-- the torus of side `R` -/
  | torus (R : ℕ) [NeZero R] (h3 : 3 ≤ R) (hR : a * rBeta n β ≤ R) : IsModelLaw n a β R (torusLaw β R R n)
  /-- the periodic plane limit -/
  | plane (μ : Measure (Config (Site 0 0) n)) (h : IsPlaneLimit β μ) : IsModelLaw n a β 0 μ

/-- The exponent `p_l = l(l+n-2)/(n-2)`. -/
noncomputable def harmonicExponent (n l : ℕ) : ℝ := (l : ℝ) * (l + n - 2) / ((n : ℝ) - 2)

end

section

open MeasureTheory
open scoped InnerProductSpace

/-- The gradient resolvent length `ξ_z = (r_β⁻² + z/β)^{-1/2}` for `β > 0` and `z ≥ 0`. -/
noncomputable def rangeLength (n : ℕ) (β z : ℝ) : ℝ := (rBeta n β ^ (-2 : ℤ) + z / β).sqrt⁻¹

section

variable {ι : Type*} [MeasurableSpace ι] {n : ℕ}

/-- The relation `X = (ℋ + z)⁻¹ V` on the closed span of gradients, expressed using `ℋ = DD*` on that span. -/
def IsGradientInverse (μ : Measure (Config ι n)) (z : ℝ) (V X : FormL2 μ) : Prop :=
  X ∈ closure {Y : FormL2 μ | ∃ u : FunL2 μ, WithLp.toLp 2 (u, Y) ∈ gradGraph μ} ∧
    ∃ (v : FunL2 μ) (W : FormL2 μ), (∀ p ∈ gradGraph μ, ⟪v, p.fst⟫_ℂ = ⟪X, p.snd⟫_ℂ) ∧
      WithLp.toLp 2 (v, W) ∈ gradGraph μ ∧ W + (z : ℂ) • X = V

/-- `𝟙_A X`, the components of a one-form with site labels in `A`. -/
noncomputable def formRestrict [MeasurableSingletonClass ι] {μ : Measure (Config ι n)} (A : Finset ι)
    (X : FormL2 μ) : FormL2 μ :=
  ((Lp.memLp X).indicator (measurable_snd A.measurableSet)).toLp _

/-- `p = (F, DF)` for a centred function `F` of the form domain which is supported on `A`: almost surely
`F` is a measurable function of the spins in `A`. -/
structure IsCentredOn (μ : Measure (Config ι n)) (A : Finset ι) (p : WithLp 2 (FunL2 μ × FormL2 μ)) : Prop where
  /-- `F` is in the form domain and `p.snd = DF` -/
  mem : p ∈ gradGraph μ
  /-- `𝔼[F] = 0` -/
  centred : (∫ q, p.fst q ∂μ) = 0
  /-- `F` depends on the spins in `A` only -/
  supported : ∃ F : Config A n → ℂ, Measurable F ∧ p.fst =ᵐ[μ] fun q => F (A.restrict q)

/-- `p = (F, DF)` for a real smooth centred `O(n)`-invariant function `F` of the spins in `A`. -/
def IsInvariantTest (μ : Measure (Config ι n)) (A : Finset ι) (p : WithLp 2 (FunL2 μ × FormL2 μ)) : Prop :=
  ∃ F : LocalFun ι n, F.sites ⊆ A ∧ (∀ q, (F.val q).im = 0) ∧
    (∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config ι n), F.val (rotConfig g q) = F.val q) ∧ (∫ q, F.val q ∂μ) = 0 ∧
    p.fst =ᵐ[μ] F.val ∧ p.snd =ᵐ[μ.prod Measure.count] fun z => F.grad z.1 z.2

end

/-- The spectral gap theorem, giving two-sided bounds at the time scale `T_β`. -/
def TheoremGap : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a → ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ], IsModelLaw n a β R μ →
      ENNReal.ofReal (c / tBeta n β) ≤ gap μ ∧ gap μ ≤ gapInv μ ∧ gapInv μ ≤ ENNReal.ofReal (C / tBeta n β)

/-- The gradient range theorem, giving existence and uniqueness of the inverse, exponential decay bounds, and
matching lower-bound tests. -/
def TheoremRange : Prop :=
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

/-- The spin time-correlation theorem, giving exponential decay at long times and two-sided bounds on the time
integral. -/
def TheoremTime : Prop :=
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

end

/-- The main theorems of the paper. -/
theorem main : TheoremGap ∧ TheoremRange ∧ TheoremTime := by sorry

end SigmaModelComparator.Relaxation
