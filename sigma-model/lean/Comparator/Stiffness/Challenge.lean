module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# The stiffness theorems
-/

@[expose] public noncomputable section

namespace SigmaModelComparator.Stiffness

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

/-- The partition function `Z_β(t,w)`, the integral of the unnormalised Gibbs density. -/
noncomputable def partitionFn (β : ℝ) (t w : ℕ) [NeZero t] [NeZero w] (n : ℕ) : ℝ :=
  ∫ q, Real.exp (-torusEnergy β q) ∂productUnif (Site t w) n

/-- The configuration equal to `q` on `Q` and to `η` off `Q`. -/
def glue {t w n : ℕ} (Q : Finset (Site t w)) (q : Config Q n) (η : Config (Site t w) n) :
    Config (Site t w) n :=
  fun x => if h : x ∈ Q then q ⟨x, h⟩ else η x

/-- The conditional law of the spins in `Q` given the exterior spins `η`, as a density against product uniform
measure. -/
noncomputable def condLaw {t w n : ℕ} (β : ℝ) (Q : Finset (Site t w)) (η : Config (Site t w) n) :
    Measure (Config Q n) :=
  normalize ((productUnif Q n).withDensity fun q =>
    ENNReal.ofReal (Real.exp (-energyOn β Q (glue Q q η))))

/-- The square of side `ℓ` with lower left corner `a`. -/
def square {t w : ℕ} (a : Site t w) (ℓ : ℕ) : Finset (Site t w) :=
  (Finset.range ℓ ×ˢ Finset.range ℓ).image fun k => a + ((k.1 : ZMod t), (k.2 : ZMod w))

/-- Action of an orthogonal map on one spin. -/
def rotSpin {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (v : Sph n) : Sph n :=
  ⟨g v, by simp⟩

/-- Simultaneous rotation of all spins. -/
def rotConfig {ι : Type*} {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config ι n) : Config ι n :=
  fun x => rotSpin g (q x)

/-- `normalize ν` has mass at most one. -/
instance isFiniteMeasure_normalize {α : Type*} [MeasurableSpace α] (ν : Measure α) :
    IsFiniteMeasure (normalize ν) :=
  ⟨lt_of_le_of_lt (by simp [normalize]) ENNReal.one_lt_top⟩

instance {β : ℝ} {t w n : ℕ} [NeZero t] [NeZero w] : IsFiniteMeasure (torusLaw β t w n) := by
  unfold torusLaw; infer_instance

end

section

open Real

/-- The logarithmic length scale `Φ(b) = (2πb - log b)/(n-2)`. -/
noncomputable def logLength (n : ℕ) (b : ℝ) : ℝ := (2 * π * b - log b) / ((n : ℝ) - 2)

/-- The unit of length `r_β = e^{Φ(β)}`. -/
noncomputable def rBeta (n : ℕ) (β : ℝ) : ℝ := exp (logLength n β)

/-- The unit of time `T_β = r_β²/β`. -/
noncomputable def tBeta (n : ℕ) (β : ℝ) : ℝ := rBeta n β ^ 2 / β

/-- The remaining stiffness `B = B(r)` solves `Φ(B) = Φ(β) - log r` on the increasing branch, with `r ≥ 1`. -/
def IsRemaining (n : ℕ) (β r B : ℝ) : Prop :=
  1 ≤ r ∧ (2 * π)⁻¹ ≤ β ∧ (2 * π)⁻¹ ≤ B ∧ logLength n B = logLength n β - log r

/-- The mobility scale `θ = (B/β)^κ`, where `κ = 1/(n-2)`. -/
noncomputable def mobilityScale (n : ℕ) (β B : ℝ) : ℝ := (B / β) ^ (((n : ℝ) - 2)⁻¹)

/-- The final grid level `N` for `β ≥ H`. -/
noncomputable def gridTop (n L : ℕ) (H β : ℝ) : ℕ :=
  ⌊(logLength n β - logLength n H) / log L⌋₊

/-- `L` is a power of two. -/
def IsDyadic (L : ℕ) : Prop := ∃ k : ℕ, L = 2 ^ k

/-- A full weak period: a side `R ≥ 3` which is a multiple of `m_* ℓ_N`, `m_* ≥ 1`. -/
def IsFullWeakPeriod (n L mStar : ℕ) (H β : ℝ) (R : ℕ) : Prop :=
  3 ≤ R ∧ 1 ≤ mStar ∧ mStar * L ^ gridTop n L H β ∣ R

/-- `γ = (n-2) log L / (2π)`. -/
noncomputable def stiffGamma (n L : ℕ) : ℝ := ((n : ℝ) - 2) * log L / (2 * π)

/-- The stiffness scale `H(k) = H + γk` with `k` observations left. -/
noncomputable def stepH (n L : ℕ) (H : ℝ) (k : ℕ) : ℝ := H + stiffGamma n L * k

/-- `M_k = ⌈log² H(k)⌉`. -/
noncomputable def stepM (n L : ℕ) (H : ℝ) (k : ℕ) : ℕ := ⌈log (stepH n L H k) ^ 2⌉₊

/-- `p_k = (log H(k))^P`. -/
noncomputable def stepP (n L : ℕ) (H P : ℝ) (k : ℕ) : ℝ := log (stepH n L H k) ^ P

/-- `u_k = p_k / √H(k)`. -/
noncomputable def stepU (n L : ℕ) (H P : ℝ) (k : ℕ) : ℝ := stepP n L H P k / √(stepH n L H k)

/-- `δ_k = H(k)^{-3} (log H(k))^D`. -/
noncomputable def stepDelta (n L : ℕ) (H D : ℝ) (k : ℕ) : ℝ :=
  log (stepH n L H k) ^ D / stepH n L H k ^ 3

/-- `w_k = exp(-p_k^{1/4})`. -/
noncomputable def stepW (n L : ℕ) (H P : ℝ) (k : ℕ) : ℝ := exp (-stepP n L H P k ^ (1 / 4 : ℝ))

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

/-- The response, the infimum of `‖DF‖² + z‖X - F‖²` over the complex form domain. -/
noncomputable def responseMin (μ : Measure (Config ι n)) (X : Config ι n → ℂ) (z : ℝ) : ℝ :=
  sInf {e | ∃ p ∈ gradGraph μ, e = ‖p.snd‖ ^ 2 + z * ∫ q, ‖X q - p.fst q‖ ^ 2 ∂μ}

/-- The mobility, the infimum of `‖D(X+Y)‖² + z‖Y‖²` over `Y ⊥ X` with `F = X + Y` in the form domain. -/
noncomputable def mobilityMin (μ : Measure (Config ι n)) (X : Config ι n → ℂ) (z : ℝ) : ℝ :=
  sInf {e | ∃ p ∈ gradGraph μ, ∫ q, conj (X q) * (p.fst q - X q) ∂μ = 0 ∧
    e = ‖p.snd‖ ^ 2 + z * ∫ q, ‖p.fst q - X q‖ ^ 2 ∂μ}

end Closed

end

section

open MeasureTheory Filter
open scoped Topology ContDiff NNReal SchwartzMap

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

/-- `f₁ · e^{-s₁ℒ}(f₂ · e^{-s₂ℒ}(f₃ ⋯))` as an element of `L²(μ)`. -/
noncomputable def iterHeat {ι : Type*} [Fintype ι] [MeasurableSpace ι] (μ : Measure (Config ι n)) [IsFiniteMeasure μ] :
    List (ℝ≥0 × C(Config ι n, ℂ)) → FunL2 μ
  | [] => ContinuousMap.toLp (E := ℂ) 2 μ ℂ 1
  | (s, f) :: l => ContinuousMap.toLp (E := ℂ) ⊤ μ ℂ f • heat μ s (iterHeat μ l)

/-- `f₁(q_t) f₂(q_{t+s₁}) f₃(q_{t+s₁+s₂}) ⋯` along one path. -/
def pathProd {ι : Type*} (q : ℝ≥0 → Config ι n) : ℝ≥0 → List (ℝ≥0 × C(Config ι n, ℂ)) → ℂ
  | _, [] => 1
  | t, (s, f) :: l => f (q t) * pathProd q (t + s) l

/-- The stationary spin diffusion on the torus, specified by continuous paths and finite-dimensional laws from
the heat semigroup. -/
structure IsLangevin (β : ℝ) (R : ℕ) [NeZero R] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (q : ℝ≥0 → Ω → Config (Site R R) n) : Prop where
  /-- measurability at each time -/
  measurable : ∀ t, Measurable (q t)
  /-- every path is continuous -/
  continuous : ∀ o, Continuous fun t => q t o
  /-- `𝔼[f₁(q_0) f₂(q_{s₁}) f₃(q_{s₁+s₂}) ⋯] = ∫ f₁ · e^{-s₁ℒ}(f₂ · e^{-s₂ℒ}(f₃ ⋯)) dμ_R` -/
  law : ∀ l : List (ℝ≥0 × C(Config (Site R R) n, ℂ)),
    ∫ o, pathProd (fun t => q t o) 0 l ∂P = ∫ x, iterHeat (torusLaw β R R n) l x ∂torusLaw β R R n

/-- The plane `ℝ²`. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The site `⌊r x⌋` of the torus of side `R`: periodic extension of the spins. -/
noncomputable def rescaledSite (R : ℕ) (r : ℝ) (x : E2) : Site R R :=
  ((⌊r * x 0⌋ : ZMod R), (⌊r * x 1⌋ : ZMod R))

/-- The field `𝖷_t(x) = √(β/θ(r)) q_{⌊rx⌋}(t r²/β)`, where `θ(r) = mobilityScale n β B`. -/
noncomputable def rescaledField {R : ℕ} (β r B : ℝ) (q : ℝ≥0 → Config (Site R R) n) (t : ℝ) (x : E2) : Amb n :=
  √(β / mobilityScale n β B) • (q (t * r ^ 2 / β).toNNReal (rescaledSite R r x) : Amb n)

/-- The anchor `𝖷_0(h)`. -/
noncomputable def anchor {R : ℕ} (β r B : ℝ) (h : E2 → ℝ) (q : ℝ≥0 → Config (Site R R) n) : Amb n :=
  ∫ x, h x • rescaledField β r B q 0 x

/-- The direction of the anchor `E_0`, of norm one when the anchor is nonzero. -/
noncomputable def anchorDir {R : ℕ} (β r B : ℝ) (h : E2 → ℝ) (q : ℝ≥0 → Config (Site R R) n) : Amb n :=
  ‖anchor β r B h q‖⁻¹ • anchor β r B h q

/-- `𝒳_t(x) = 𝖷_t(x) - 𝖷_0(h)`. -/
noncomputable def anchoredField {R : ℕ} (β r B : ℝ) (h : E2 → ℝ) (q : ℝ≥0 → Config (Site R R) n)
    (t : ℝ) (x : E2) : Amb n :=
  rescaledField β r B q t x - anchor β r B h q

/-- The weight `h` of the anchor: smooth, nonnegative, supported in the unit disk, integral one. -/
structure IsAnchorWeight (h : E2 → ℝ) : Prop where
  /-- smooth -/
  smooth : ContDiff ℝ ∞ h
  /-- nonnegative -/
  nonneg : ∀ x, 0 ≤ h x
  /-- supported in the unit disk -/
  support : ∀ x, 1 < ‖x‖ → h x = 0
  /-- integral one -/
  integral : ∫ x, h x = 1

/-- The heat semigroup `𝖲_v` of the plane with diffusivity one: `∂_v 𝖲_v f = Δ 𝖲_v f`. -/
noncomputable def planeHeat (v : ℝ) (f : E2 → ℝ) (x : E2) : ℝ :=
  if 0 < v then ∫ y, (4 * Real.pi * v)⁻¹ * Real.exp (-‖x - y‖ ^ 2 / (4 * v)) * f y else f x

/-- The space-time kernel for the anchored limit field tested against `f`, before multiplication by `√2 Π_E`. -/
noncomputable def limitKernel (h : E2 → ℝ) (t : ℝ) (f : E2 → ℝ) (z : ℝ × E2) : ℝ :=
  (if z.1 ≤ t then planeHeat (t - z.1) f z.2 else 0) -
    (∫ x, f x) * (if z.1 ≤ 0 then planeHeat (-z.1) h z.2 else 0)

/-- The joint law of a uniform sphere direction `E` and independent standard vector white noise `W`, via their
characteristic functional. -/
structure IsLimitData {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : Ω → Amb n)
    (W : (ℝ × E2 → ℝ) → Ω → Amb n) : Prop where
  /-- `E` is a random variable -/
  measurable_dir : Measurable E
  /-- `E` is uniform on the sphere -/
  uniform : P.map E = (sphUnif n).map Subtype.val
  /-- each integral is a random variable -/
  measurable_noise : ∀ a, MemLp a 2 (volume : Measure (ℝ × E2)) → Measurable (W a)
  /-- Gaussian with covariance `∫ a b` in each coordinate, independent of `E` -/
  charFun : ∀ (m : ℕ) (a : Fin m → ℝ × E2 → ℝ) (ξ : Fin m → Amb n) (φ : Amb n → ℂ),
    (∀ j, MemLp (a j) 2 (volume : Measure (ℝ × E2))) → Measurable φ → (∃ C, ∀ z, ‖φ z‖ ≤ C) →
    ∫ o, φ (E o) * Complex.exp (Complex.I * ((∑ j, inner ℝ (ξ j) (W (a j) o) : ℝ) : ℂ)) ∂P =
      (∫ o, φ (E o) ∂P) *
        Complex.exp ((-(1 / 2) * ∑ j, ∑ k, inner ℝ (ξ j) (ξ k) * ∫ z, a j z * a k z : ℝ) : ℂ)

/-- The anchored limiting field `𝒵_t(f) = √2 Π_E W(limitKernel h t f)`. -/
noncomputable def limitField {Ω : Type*} (E : Ω → Amb n) (W : (ℝ × E2 → ℝ) → Ω → Amb n) (h : E2 → ℝ) (t : ℝ)
    (f : E2 → ℝ) (o : Ω) : Amb n :=
  √2 • (W (limitKernel h t f) o - inner ℝ (E o) (W (limitKernel h t f) o) • E o)

/-- The Sobolev space `H^{-ε}(ℝ²; ℂ^n)`. -/
abbrev HNeg (n : ℕ) (ε : ℝ) : Type := BesselPotentialSpace E2 (EuclideanSpace ℂ (Fin n)) (-ε) 2

/-- Paths `C([0,T₀], H^{-ε}(ℝ²; ℂ^n))` with the supremum norm. -/
abbrev PathSpace (n : ℕ) (ε T₀ : ℝ) : Type := C(Set.Icc (0 : ℝ) T₀, HNeg n ε)

/-- A real vector as a complex one. -/
noncomputable def toC (v : Amb n) : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun i => (v i : ℂ)

/-- `y` is the path of the distributions `χ U_t`, for a locally bounded field `U`. -/
def IsCutoffPath {ε T₀ : ℝ} (χ : E2 → ℝ) (U : ℝ → E2 → Amb n) (y : PathSpace n ε T₀) : Prop :=
  ∀ (t : Set.Icc (0 : ℝ) T₀) (g : 𝓢(E2, ℂ)), (y t).toDistr g = ∫ x, (g x * (χ x : ℂ)) • toC (U t x)

/-- `Y` is a version with continuous paths of the distributions `χ 𝒵_t`. -/
def IsLimitPath {ε T₀ : ℝ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : Ω → Amb n)
    (W : (ℝ × E2 → ℝ) → Ω → Amb n) (h χ : E2 → ℝ) (Y : Ω → PathSpace n ε T₀) : Prop :=
  ∀ (t : Set.Icc (0 : ℝ) T₀) (g : 𝓢(E2, ℂ)), ∀ᵐ o ∂P,
    (Y o t).toDistr g = toC (limitField E W h t (fun x => (g x).re * χ x) o) +
      Complex.I • toC (limitField E W h t (fun x => (g x).im * χ x) o)

/-- A coupling of the two joint laws with mean squared distance bounded by `c²` through a measurable majorant. -/
def CoupledWithin {A S : Type*} [PseudoEMetricSpace A] [MeasurableSpace A] [PseudoEMetricSpace S]
    [MeasurableSpace S] (μ ν : Measure (A × S)) (c : ℝ) : Prop :=
  ∃ (π : Measure ((A × S) × (A × S))) (D : (A × S) × (A × S) → ENNReal),
    π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧ Measurable D ∧
    (∀ᵐ p ∂π, edist p.1.1 p.2.1 ^ 2 + edist p.1.2 p.2.2 ^ 2 ≤ D p) ∧ ∫⁻ p, D p ∂π ≤ ENNReal.ofReal (c ^ 2)

/-- Paths in `C([0,T₀], (ℝ^n)^k)`: the values at `k` test functions, with Euclidean norms. -/
abbrev ProfilePath (n k : ℕ) (T₀ : ℝ) : Type := C(Set.Icc (0 : ℝ) T₀, EuclideanSpace ℝ (Fin k × Fin n))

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

/-- The pressure `p_β`, the limit of `log Z_β(t,w)/(tw)` as both periods tend to infinity. -/
def IsPressure (n : ℕ) (β p : ℝ) : Prop :=
  Tendsto (fun s : ℕ × ℕ => Real.log (partitionFn β (s.1 + 3) (s.2 + 3) n) / (((s.1 + 3 : ℕ) : ℝ) * (s.2 + 3 : ℕ)))
    atTop (𝓝 p)

/-- The excess `g_β(t,w) = log Z_β(t,w) - t w p_β`. -/
noncomputable def excess (n : ℕ) (β p : ℝ) (t w : ℕ) [NeZero t] [NeZero w] : ℝ :=
  Real.log (partitionFn β t w n) - t * w * p

/-- A bounded measurable function of finitely many spins in the half plane `x₁ ≥ 0`. -/
def IsHalfLocal (F : Config (Site 0 0) n → ℝ) : Prop :=
  Measurable F ∧ (∃ C, ∀ q, |F q| ≤ C) ∧
    ∃ A : Finset (Site 0 0), (∀ x ∈ A, 0 ≤ coordInt x.1) ∧ DependsOn F (A : Set (Site 0 0))

/-- The reflection of a configuration in the line `x₁ = 0`. -/
def reflect (q : Config (Site 0 0) n) : Config (Site 0 0) n := fun x => q (-x.1, x.2)

/-- The configuration seen from `(1,0)`: `F ∘ shiftOne` is the unit translate `TF`. -/
def shiftOne (q : Config (Site 0 0) n) : Config (Site 0 0) n := fun x => q (x.1 + 1, x.2)

/-- The reflection inner product `⟨F, G⟩₊` for real functions. -/
noncomputable def reflForm (μ : Measure (Config (Site 0 0) n)) (F G : Config (Site 0 0) n → ℝ) : ℝ :=
  ∫ q, F (reflect q) * G q ∂μ

/-- Rayleigh quotients of the plane transfer `T` on local functions orthogonal to the constants. -/
def transferRatios (μ : Measure (Config (Site 0 0) n)) (S : (Config (Site 0 0) n → ℝ) → Prop) : Set ℝ :=
  {ρ | ∃ F, IsHalfLocal F ∧ S F ∧ ∫ q, F q ∂μ = 0 ∧ 0 < reflForm μ F F ∧
    ρ = reflForm μ F (fun q => F (shiftOne q)) / reflForm μ F F}

/-- The mass `m`, minus the logarithm of the upper spectral edge of the plane transfer operator on the class
`S` off constants. -/
def IsTransferMass (μ : Measure (Config (Site 0 0) n)) (S : (Config (Site 0 0) n → ℝ) → Prop) (m : ℝ) :
    Prop :=
  IsLUB (transferRatios μ S) (Real.exp (-m))

/-- Invariance under all simultaneous orthogonal maps. -/
def IsOInvariant (F : Config (Site 0 0) n → ℝ) : Prop :=
  ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Site 0 0) n), F (rotConfig g q) = F q

/-- The axial spin correlation `𝔼[q_0 · q_{k e₁}]`. -/
noncomputable def axialCorr (μ : Measure (Config (Site 0 0) n)) (k : ℕ) : ℝ :=
  ∫ q, inner ℝ (q (0, 0) : Amb n) (q ((k : ZMod 0), 0)) ∂μ

/-- The spin mass `m_sp`, defined by positive axial spin correlations and their limiting logarithmic decay
rate. -/
def IsSpinMass (μ : Measure (Config (Site 0 0) n)) (m : ℝ) : Prop :=
  (∀ k, 0 < axialCorr μ k) ∧
    Tendsto (fun k : ℕ => -(Real.log (axialCorr μ (k + 1)) / ((k + 1 : ℕ) : ℝ))) atTop (𝓝 m)

/-- The total variation distance with maximum one between the marginals of `μ_R` and `μ` on the
square of side `s` with lower left corner `a` is at most `δ`. -/
def SquareTVLe (β : ℝ) (R : ℕ) [NeZero R] (μ : Measure (Config (Site 0 0) n)) (a : Site 0 0) (s : ℕ)
    (δ : ℝ) : Prop :=
  ∀ S : Set (Config (square a s) n), MeasurableSet S →
    |(torusLaw β R R n).real {q | (fun x : square a s => q (toTorus R x)) ∈ S} -
      μ.real {q | (fun x : square a s => q x) ∈ S}| ≤ δ

end

section

open MeasureTheory
open scoped ContDiff

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The projection `Π_e v = v - (e·v) e`. -/
noncomputable def tang (e v : Amb n) : Amb n := v - inner ℝ e v • e

/-- The coordinate vector `e_i` of `ℝ^n`. -/
noncomputable def basisVec (i : Fin n) : Amb n := EuclideanSpace.single i (1 : ℝ)

/-- The ambient coordinates of a configuration. -/
def ambient {ι : Type*} (q : Config ι n) : ι → Amb n := fun x => (q x : Amb n)

/-- A smooth one-form `∑_x a_x · dq_x`, by a smooth ambient coefficient field. -/
structure SmoothForm (ι : Type*) [Fintype ι] (n : ℕ) where
  /-- the coefficient field -/
  toFun : (ι → Amb n) → ι → Amb n
  /-- smoothness -/
  smooth : ContDiff ℝ ∞ toFun

open Classical in
/-- Value of a smooth one-form: the tangential part of its coefficients. -/
noncomputable def SmoothForm.val (a : SmoothForm ι n) (q : Config ι n) (x : ι) : Amb n :=
  tang (q x) (a.toFun (ambient q) x)

open Classical in
/-- Exterior derivative of a smooth one-form in the tangent directions `Π e_i` at `x` and `Π e_j` at `y`. -/
noncomputable def SmoothForm.ext (a : SmoothForm ι n) (q : Config ι n) (x y : ι) (i j : Fin n) : ℝ :=
  inner ℝ (fderiv ℝ a.toFun (ambient q) (Pi.single x (tang (q x) (basisVec i))) y)
      (tang (q y) (basisVec j)) -
    inner ℝ (fderiv ℝ a.toFun (ambient q) (Pi.single y (tang (q y) (basisVec j))) x)
      (tang (q x) (basisVec i))

/-- Square integrable tangential one-forms. -/
def IsOneForm (ν : Measure (Config ι n)) (W : Config ι n → ι → Amb n) : Prop :=
  (∀ x, MemLp (fun q => W q x) 2 ν) ∧ ∀ q x, inner ℝ (q x : Amb n) (W q x) = 0

/-- Square integrable two-forms, as matrices in both site and vector indices: antisymmetric and
tangential in each index. -/
def IsTwoForm (ν : Measure (Config ι n)) (V : Config ι n → ι → ι → Fin n → Fin n → ℝ) : Prop :=
  (∀ x y i j, MemLp (fun q => V q x y i j) 2 ν) ∧
    (∀ q x y i j, V q y x j i = -V q x y i j) ∧
    ∀ q x y j, ∑ i, (q x : Amb n) i * V q x y i j = 0

/-- `‖W‖²` for a one-form. -/
noncomputable def oneFormSq (ν : Measure (Config ι n)) (W : Config ι n → ι → Amb n) : ℝ :=
  ∫ q, ∑ x, ‖W q x‖ ^ 2 ∂ν

/-- `‖V‖²` for a two-form: half the sum over ordered indices. -/
noncomputable def twoFormSq (ν : Measure (Config ι n)) (V : Config ι n → ι → ι → Fin n → Fin n → ℝ) : ℝ :=
  ∫ q, (∑ x, ∑ y, ∑ i, ∑ j, V q x y i j ^ 2) / 2 ∂ν

/-- `W = δV`, the adjoint of `d` in the law `ν`, for a two-form `V` and a one-form `W`. -/
def IsCodiff (ν : Measure (Config ι n)) (V : Config ι n → ι → ι → Fin n → Fin n → ℝ)
    (W : Config ι n → ι → Amb n) : Prop :=
  IsTwoForm ν V ∧ IsOneForm ν W ∧ ∀ a : SmoothForm ι n, ∫ q, ∑ x, inner ℝ (a.val q x) (W q x) ∂ν =
    ∫ q, (∑ x, ∑ y, ∑ i, ∑ j, a.ext q x y i j * V q x y i j) / 2 ∂ν

/-- The rotation field `U_A = (A q_x)_x`. -/
noncomputable def rotField (A : Matrix (Fin n) (Fin n) ℝ) (q : Config ι n) (x : ι) : Amb n :=
  Matrix.toEuclideanLin A (q x : Amb n)

/-- The cost per site `𝒦_{Q,h}[A,A]` of a rotation, with penalty weight `w = β/h²`. -/
noncomputable def rotCost (ν : Measure (Config ι n)) (w : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {c | ∃ V W, IsCodiff ν V W ∧
    c = (oneFormSq ν (fun q x => rotField A q x - W q x) + w * twoFormSq ν V) / Fintype.card ι}

/-- The generator of rotation in the coordinate plane `(i,j)`; `|A|² = tr(A*A)/2 = 1`. -/
def planeGen (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ := Matrix.single i j 1 - Matrix.single j i 1

/-- `|A|² = tr(A*A)/2`. -/
noncomputable def soNormSq (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := (A.transpose * A).trace / 2

/-- Pairs `i < j` of coordinates: the orthonormal basis of coordinate planes. -/
def planes (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2

/-- `tr 𝒦_{Q,h}`. -/
noncomputable def traceCost (ν : Measure (Config ι n)) (w : ℝ) : ℝ :=
  ∑ p ∈ planes n, rotCost ν w (planeGen p.1 p.2)

/-- A smooth real function of all spins and its spherical gradient. -/
structure SmoothFun (ι : Type*) [Fintype ι] (n : ℕ) where
  /-- the extension to the ambient space -/
  toFun : (ι → Amb n) → ℝ
  /-- smoothness -/
  smooth : ContDiff ℝ ∞ toFun

open Classical in
/-- The spherical gradient of a smooth real function. -/
noncomputable def SmoothFun.grad (g : SmoothFun ι n) (q : Config ι n) (x : ι) : Amb n :=
  tang (q x) (WithLp.toLp 2 fun i => fderiv ℝ g.toFun (ambient q) (Pi.single x (basisVec i)))

/-- `f = δα` for a one-form `α`: the adjoint of the gradient. -/
def IsDivergence (ν : Measure (Config ι n)) (α : Config ι n → ι → Amb n) (f : Config ι n → ℝ) : Prop :=
  IsOneForm ν α ∧ MemLp f 2 ν ∧ ∀ g : SmoothFun ι n,
    ∫ q, f q * g.toFun (ambient q) ∂ν = ∫ q, ∑ x, inner ℝ (α q x) (g.grad q x) ∂ν

/-- `b = dα` for the closure of `d` from smooth one-forms, for a one-form `α` and a two-form `b`. -/
def IsExterior (ν : Measure (Config ι n)) (α : Config ι n → ι → Amb n)
    (b : Config ι n → ι → ι → Fin n → Fin n → ℝ) : Prop :=
  IsOneForm ν α ∧ IsTwoForm ν b ∧ ∀ ε > 0, ∃ a : SmoothForm ι n, oneFormSq ν (fun q x => α q x - a.val q x) +
    twoFormSq ν (fun q x y i j => b q x y i j - a.ext q x y i j) < ε

/-- The pairing `⟨U, (I + sℋ)⁻¹ U⟩` for the one-form Hodge operator, expressed as a supremum over its form
domain. -/
noncomputable def hodgePairing (ν : Measure (Config ι n)) (s : ℝ) (U : Config ι n → ι → Amb n) : ℝ :=
  sSup {c | ∃ α b f, IsExterior ν α b ∧ IsDivergence ν α f ∧
    c = 2 * ∫ q, ∑ x, inner ℝ (U q x) (α q x) ∂ν - oneFormSq ν α -
      s * (∫ q, f q ^ 2 ∂ν + twoFormSq ν b)}

/-- The direction of the mean spin of a finite set of sites, zero if the mean vanishes. -/
noncomputable def meanDir {κ : Type*} (η : Config κ n) (S : Finset κ) : Amb n :=
  ‖∑ x ∈ S, (η x : Amb n)‖⁻¹ • ∑ x ∈ S, (η x : Amb n)

end

section

open MeasureTheory Filter
open scoped Topology ContDiff

variable {n : ℕ}

/-- A smooth, even, nonnegative bump supported on `[-0.14, 0.14]` and positive on `[-0.1, 0.1]`. -/
structure IsBump (φ : ℝ → ℝ) : Prop where
  /-- smooth -/
  smooth : ContDiff ℝ ∞ φ
  /-- even -/
  even : ∀ x, φ (-x) = φ x
  /-- nonnegative -/
  nonneg : ∀ x, 0 ≤ φ x
  /-- supported on `[-.14.14]` -/
  support : ∀ x, 0.14 < |x| → φ x = 0
  /-- positive on `[-.1.1]` -/
  pos : ∀ x, |x| ≤ 0.1 → 0 < φ x

/-- Unnormalised weight of the site with offsets `k ∈ {0,…,L-1}²` in a square of side `L`; the centre has
offsets `(L-1)/2`. -/
noncomputable def rawWeight (φ : ℝ → ℝ) (L : ℕ) (k : Fin L × Fin L) : ℝ :=
  φ (((k.1 : ℕ) - ((L : ℝ) - 1) / 2) / L) * φ (((k.2 : ℕ) - ((L : ℝ) - 1) / 2) / L)

/-- The weights `Q_{Yx}`, which sum to one. For `L ≥ 8` the sum of the raw weights is positive. -/
noncomputable def obsWeight (φ : ℝ → ℝ) (L : ℕ) (k : Fin L × Fin L) : ℝ :=
  rawWeight φ L k / ∑ k', rawWeight φ L k'

/-- The smooth selector `ψ` that interpolates between zero on `s ≤ 1/2` and one on `s ≥ 3/4`. -/
noncomputable def selector (s : ℝ) : ℝ :=
  if s ≤ 1 / 2 then 0 else if 3 / 4 ≤ s then 1 else
    Real.exp (-1 / (s - 1 / 2)) / (Real.exp (-1 / (s - 1 / 2)) + Real.exp (-1 / (3 / 4 - s)))

/-- The density `z_d(b)⁻¹ e^{-b|v-u|²/2}` of the output given the chosen unit vector `u`. -/
noncomputable def outputDensity (b : ℝ) (u : Amb n) (v : Sph n) : ℝ :=
  Real.exp (-b * ‖(v : Amb n) - u‖ ^ 2 / 2) / ∫ v', Real.exp (-b * ‖((v' : Sph n) : Amb n) - u‖ ^ 2 / 2) ∂sphUnif n

/-- Weighted mean of the spins of one square. -/
noncomputable def blockMean (φ : ℝ → ℝ) {L : ℕ} (s : Fin L × Fin L → Sph n) : Amb n :=
  ∑ k, obsWeight φ L k • (s k : Amb n)

/-- Density of the output of one square given its spins, averaged over the mark and the sampled site. -/
noncomputable def blockDensity (φ : ℝ → ℝ) {L : ℕ} (b : ℝ) (s : Fin L × Fin L → Sph n) (v : Sph n) : ℝ :=
  selector ‖blockMean φ s‖ * outputDensity b (‖blockMean φ s‖⁻¹ • blockMean φ s) v +
    (1 - selector ‖blockMean φ s‖) * ∑ k, obsWeight φ L k * outputDensity b (s k) v

/-- The site with offset `k` in the square with index `Y`. -/
def blockSite {L M : ℕ} (Y : Site M M) (k : Fin L × Fin L) : Site (L * M) (L * M) :=
  (((L * Y.1.val + k.1 : ℕ) : ZMod (L * M)), ((L * Y.2.val + k.2 : ℕ) : ZMod (L * M)))

/-- One observation at strength `b`, acting on densities against product probability measure. -/
noncomputable def obsStep (φ : ℝ → ℝ) (L M : ℕ) [NeZero L] [NeZero M] (b : ℝ)
    (f : Config (Site (L * M) (L * M)) n → ℝ) (V : Config (Site M M) n) : ℝ :=
  ∫ q, f q * ∏ Y, blockDensity φ b (fun k => q (blockSite Y k)) (V Y) ∂productUnif (Site (L * M) (L * M)) n

/-- The side `L^j w` of the microscopic torus from which `j` observations lead to side `w`. -/
def obsSide (L w : ℕ) : ℕ → ℕ
  | 0 => w
  | j + 1 => L * obsSide L w j

instance obsSide_neZero (L w : ℕ) [hL : NeZero L] [hw : NeZero w] (j : ℕ) : NeZero (obsSide L w j) := by
  induction j with
  | zero => exact hw
  | succ j ih => exact ⟨Nat.mul_ne_zero hL.out ih.out⟩

/-- `j` observations with strengths `b 0, …, b (j-1)`, the first acting on the finest torus. -/
noncomputable def obsIter (φ : ℝ → ℝ) (L w : ℕ) [NeZero L] [NeZero w] : (j : ℕ) → (ℕ → ℝ) →
    (Config (Site (obsSide L w j) (obsSide L w j)) n → ℝ) → Config (Site w w) n → ℝ
  | 0, _, f => f
  | j + 1, b, f => obsIter φ L w j (fun i => b (i + 1)) (obsStep φ L (obsSide L w j) (b 0) f)

/-- The negative logarithm of the unnormalised level `j` density on side `w`, started from the Gibbs density
on side `L^j w`. -/
noncomputable def levelPotential (φ : ℝ → ℝ) (L w : ℕ) [NeZero L] [NeZero w] (β : ℝ) (j : ℕ) (b : ℕ → ℝ)
    (V : Config (Site w w) n) : ℝ :=
  -Real.log (obsIter φ L w j b (fun q => Real.exp (-torusEnergy β q)) V)

/-- An orthonormal pair: the alignment `e` and a unit tangent `v` there. -/
structure IsFrame (e v : Amb n) : Prop where
  /-- `|e| = 1` -/
  norm_e : ‖e‖ = 1
  /-- `|v| = 1` -/
  norm_v : ‖v‖ = 1
  /-- `e ⊥ v` -/
  orth : inner ℝ e v = 0

/-- The spin `cos s · e + sin s · v`. -/
noncomputable def tilt {e v : Amb n} (h : IsFrame e v) (s : ℝ) : Sph n :=
  ⟨Real.cos s • e + Real.sin s • v, by
    have h1 : ‖Real.cos s • e + Real.sin s • v‖ ^ 2 = 1 := by
      rw [@norm_add_sq_real]
      simp only [norm_smul, h.norm_e, h.norm_v, inner_smul_left, inner_smul_right, h.orth]
      simp
    simpa using (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1⟩

/-- All spins equal to `e`, except that the spin at `0` is tilted by `s` and the spin at `x` by `t`. -/
noncomputable def twoTilt {e v : Amb n} (h : IsFrame e v) {w : ℕ} (x : Site w w) (s t : ℝ) :
    Config (Site w w) n :=
  fun y => if y = 0 then tilt h s else if y = x then tilt h t else tilt h 0

/-- Squared Euclidean norm of the centred representative of `x`. -/
def sqNorm {w : ℕ} (x : Site w w) : ℝ := (x.1.valMinAbs : ℝ) ^ 2 + (x.2.valMinAbs : ℝ) ^ 2

/-- The stiffness sum, the weighted mixed second derivatives of the level potential with factor `-1/4`. -/
noncomputable def stiffnessSum {e v : Amb n} (h : IsFrame e v) (φ : ℝ → ℝ) (L w : ℕ) [NeZero L] [NeZero w]
    (β : ℝ) (j : ℕ) (b : ℕ → ℝ) : ℝ :=
  -(1 / 4) * ∑ x : Site w w, sqNorm x *
    deriv (fun s => deriv (fun t => levelPotential φ L w β j b (twoTilt h x s t)) 0) 0

/-- Positivity of the level density and twice continuous differentiability of the level potential along tilts
of two spins. -/
def StiffnessSumValid (n : ℕ) (φ : ℝ → ℝ) (L w : ℕ) [NeZero L] [NeZero w] (β : ℝ) (j : ℕ) (b : ℕ → ℝ) : Prop :=
  (∀ V, 0 < obsIter (n := n) φ L w j b (fun q => Real.exp (-torusEnergy β q)) V) ∧
    ∀ (e v : Amb n) (h : IsFrame e v) (x : Site w w),
      ContDiff ℝ 2 fun z : ℝ × ℝ => levelPotential φ L w β j b (twoTilt h x z.1 z.2)

/-- The positive strengths through level `J`, starting from `β`, with valid finite-period stiffness sums
converging to the strengths. -/
def IsStrength (n : ℕ) (φ : ℝ → ℝ) (L : ℕ) [NeZero L] (β : ℝ) (J : ℕ) (b : ℕ → ℝ) : Prop :=
  b 0 = β ∧ ∀ j ≤ J, 0 < b j ∧ (∀ (w : ℕ) [NeZero w], 3 ≤ w → StiffnessSumValid n φ L w β j b) ∧
    ∀ (e v : Amb n) (h : IsFrame e v),
    Tendsto (fun w : ℕ => stiffnessSum h φ L (w + 3) β j b) atTop (𝓝 (b j))

end

section

open MeasureTheory
open scoped ContDiff Matrix

variable {n l : ℕ}

/-- A bond: base point and direction. -/
abbrev Bond (l : ℕ) : Type := Site l l × Fin 2

/-- The other end of a bond. -/
def Bond.tip (e : Bond l) : Site l l := e.1 + step l l e.2

/-- The difference `∇_e q` along a bond. -/
def bondDiff (q : Config (Site l l) n) (e : Bond l) : Amb n := (q e.tip : Amb n) - q e.1

/-- The set of bonds is short: `X ∩ D_u = ∅`. -/
def IsShort (u : ℝ) (X : Finset (Bond l)) (q : Config (Site l l) n) : Prop := ∀ e ∈ X, ‖bondDiff q e‖ ≤ u

/-- The sites of a graph. -/
def bondSites (X : Finset (Bond l)) : Finset (Site l l) := X.image Prod.fst ∪ X.image Bond.tip

/-- The periodic extension of a configuration to the plane. -/
def unfold (q : Config (Site l l) n) : Config (Site 0 0) n := fun x => q (toTorus l x)

/-- The centred lift of a site to the plane. -/
def liftSite (x : Site l l) : Site 0 0 := ((x.1.valMinAbs : ZMod 0), (x.2.valMinAbs : ZMod 0))

/-- The square symmetry with code `g`: exchange of the axes, then two reflections. -/
def sqMap (g : Bool × Bool × Bool) (r : Site 0 0) : Site 0 0 :=
  let s := if g.1 then (r.2, r.1) else r
  (if g.2.1 then -s.1 else s.1, if g.2.2 then -s.2 else s.2)

/-- The image of a bond of the plane under a square symmetry, again based at its lower or left end. -/
def sqBond (g : Bool × Bool × Bool) (e : Bond 0) : Bond 0 :=
  let i : Fin 2 := if g.1 then 1 - e.2 else e.2
  (if (if i = 0 then g.2.1 else g.2.2) then sqMap g e.tip else sqMap g e.1, i)

/-- The bonds of both coordinate paths from `o` to `o + r`. -/
def pathBonds (o r : Site 0 0) : Finset (Bond 0) :=
  let a := coordInt r.1
  let b := coordInt r.2
  ((Finset.Ico (min 0 a) (max 0 a) ×ˢ {0, b}).image fun s => (o + ((s.1 : ZMod 0), (s.2 : ZMod 0)), 0)) ∪
    (({0, a} ×ˢ Finset.Ico (min 0 b) (max 0 b)).image fun s => (o + ((s.1 : ZMod 0), (s.2 : ZMod 0)), 1))

/-- Scalar product of two displacements. -/
def dispInner (r s : Site 0 0) : ℝ := coordInt r.1 * coordInt s.1 + coordInt r.2 * coordInt s.2

/-- The average `Q` as a matrix. -/
noncomputable def obsMatrix (φ : ℝ → ℝ) (L M : ℕ) : Matrix (Site M M) (Site (L * M) (L * M)) ℝ :=
  fun Y x => ∑ k, if x = blockSite Y k then obsWeight φ L k else 0

/-- The matrix of the forward differences. -/
def diffMatrix (l : ℕ) : Matrix (Bond l) (Site l l) ℝ :=
  fun e x => (if x = e.tip then 1 else 0) - if x = e.1 then 1 else 0

/-- One free-kernel observation `K ↦ 1 - Q (K + Q*Q)⁻¹ Q*`. -/
noncomputable def freeStep (φ : ℝ → ℝ) (L M : ℕ) [NeZero L] [NeZero M]
    (K : Matrix (Site (L * M) (L * M)) (Site (L * M) (L * M)) ℝ) : Matrix (Site M M) (Site M M) ℝ :=
  1 - obsMatrix φ L M * (K + (obsMatrix φ L M)ᵀ * obsMatrix φ L M)⁻¹ * (obsMatrix φ L M)ᵀ

/-- The free kernel after `i` successive observations. -/
noncomputable def freeIter (φ : ℝ → ℝ) (L w : ℕ) [NeZero L] [NeZero w] : (i : ℕ) →
    Matrix (Site (obsSide L w i) (obsSide L w i)) (Site (obsSide L w i) (obsSide L w i)) ℝ →
      Matrix (Site w w) (Site w w) ℝ
  | 0, K => K
  | i + 1, K => freeIter φ L w i (freeStep φ L (obsSide L w i) K)

/-- The free kernel `K_i` on the torus of side `w`. -/
noncomputable def freeKernel (φ : ℝ → ℝ) (L w : ℕ) [NeZero L] [NeZero w] (i : ℕ) :
    Matrix (Site w w) (Site w w) ℝ :=
  freeIter φ L w i ((diffMatrix (obsSide L w i))ᵀ * diffMatrix (obsSide L w i))

/-- The energy constants and translation-invariant edge kernels `𝖤_i` on the bonds of the plane. -/
structure StepGeometry where
  /-- `c_0` -/
  c₀ : ℝ
  /-- `d_*` -/
  dStar : ℝ
  /-- `R_*` -/
  rStar : ℝ
  /-- `𝖤_i((x,μ),(x+y,ν)) = edge i y μ ν` -/
  edge : ℕ → Site 0 0 → Fin 2 → Fin 2 → ℝ

/-- `(𝖤_i g)_e` for a field `g` on the bonds of the plane. -/
noncomputable def StepGeometry.apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (G : StepGeometry)
    (i : ℕ) (g : Bond 0 → V) (e : Bond 0) : V :=
  ∑' y : Site 0 0, ∑ ν, G.edge i y e.2 ν • g (e.1 + y, ν)

/-- The sign of a square symmetry on an oriented bond: `-1` if the image of the bond has the opposite direction. -/
def sqSign (g : Bool × Bool × Bool) (e : Bond 0) : ℝ := if (sqBond g e).1 = sqMap g e.1 then 1 else -1

/-- Positivity, weighted bounds, square symmetries and the free-kernel square-root identity for the edge
kernels and energy constants. -/
structure StepGeometry.IsValid (G : StepGeometry) (φ : ℝ → ℝ) (L : ℕ) [NeZero L] (C : ℝ) : Prop where
  /-- positivity of the constants -/
  pos : 0 < G.dStar ∧ G.dStar < G.c₀ / 16 ∧ 0 < G.rStar
  /-- symmetry -/
  symm : ∀ i y μ ν, G.edge i (-y) ν μ = G.edge i y μ ν
  /-- weighted rows -/
  bound : ∀ (i : ℕ) (μ : Fin 2) (S : Finset (Site 0 0)),
    ∑ y ∈ S, ∑ ν, |G.edge i y μ ν| * Real.exp (2 / G.rStar * siteDist y 0) ≤ C
  /-- the square root of the free kernel -/
  root : ∀ (i w : ℕ) [NeZero w], 3 ≤ w → ∀ f : Site w w → ℝ,
    ∑ e : Bond w, (G.c₀ * (f e.tip - f e.1) ^ 2 +
      G.apply i (fun e' : Bond 0 => f (toTorus w e'.tip) - f (toTorus w e'.1)) (liftSite e.1, e.2) ^ 2) =
      f ⬝ᵥ (freeKernel φ L w i *ᵥ f)
  /-- positivity -/
  nonneg : ∀ (i w : ℕ) [NeZero w], 3 ≤ w → ∀ f : Bond w → ℝ,
    0 ≤ ∑ e : Bond w, f e * G.apply i (fun e' : Bond 0 => f (toTorus w e'.1, e'.2)) (liftSite e.1, e.2)
  /-- square symmetries on oriented bonds -/
  square : ∀ i g (e f : Bond 0), G.edge i ((sqBond g f).1 - (sqBond g e).1) (sqBond g e).2 (sqBond g f).2 =
    sqSign g e * sqSign g f * G.edge i (f.1 - e.1) e.2 f.2
  /-- the first kernel -/
  base : ∀ y μ ν, G.edge 0 y μ ν = if y = 0 ∧ μ = ν then √(1 - G.c₀) else 0

/-- The distance of the midpoints of two bonds of the plane. -/
noncomputable def bondDist (e f : Bond 0) : ℝ :=
  |((coordInt e.1.1 - coordInt f.1.1 : ℤ) : ℝ) + ((if e.2 = 0 then 1 else 0) - if f.2 = 0 then 1 else 0) / 2| +
    |((coordInt e.1.2 - coordInt f.1.2 : ℤ) : ℝ) + ((if e.2 = 1 then 1 else 0) - if f.2 = 1 then 1 else 0) / 2|

/-- The surrogate bond energy, quadratic up to length `u` and linear above it. -/
noncomputable def surrogate (c₀ d u r : ℝ) : ℝ := if r ≤ u then c₀ * r ^ 2 / 2 else d * u * r

open Classical in
/-- The energy `E_{i,u}` on the torus of side `w`, with the masks `a_e`. -/
noncomputable def maskedEnergy (G : StepGeometry) (i : ℕ) (u : ℝ) {w : ℕ} [NeZero w] (q : Config (Site w w) n) :
    ℝ :=
  ∑ e : Bond w, (surrogate G.c₀ G.dStar u ‖bondDiff q e‖ +
    if ∀ f : Bond 0, ‖bondDiff (unfold q) f‖ ≤ u * Real.exp (bondDist (liftSite e.1, e.2) f / G.rStar) then
      ‖G.apply i (bondDiff (unfold q)) (liftSite e.1, e.2)‖ ^ 2 / 2 else 0)

/-- Coefficients of the polynomials `P_{j,2h}` of one level: a coefficient for each list of `h` pairs of
displacements. -/
abbrev PolyCoef : Type := (j h : ℕ) → (Fin h → Site 0 0 × Site 0 0) → ℝ

/-- The five allowed polynomial orders `(j, m/2)`. -/
def polyOrders : Finset (ℕ × ℕ) := {(1, 2), (1, 1), (2, 3), (2, 2), (2, 1)}

/-- The weight `w_σ(r) = (1+|r|)³ e^{σ|r|}`. -/
noncomputable def polyWeight (σ : ℝ) (r : Site 0 0) : ℝ := (1 + √(sqNorm r)) ^ 3 * Real.exp (σ * √(sqNorm r))

/-- The five weighted coefficient norms bounded by `C` at positive rates `σ`, including the extra weight for
the degree-two subtraction. -/
def CoefBound (a : PolyCoef) (σ : ℕ → ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ p ∈ polyOrders, 0 < σ p.1 p.2 ∧ ∀ S : Finset (Fin p.2 → Site 0 0 × Site 0 0),
    ∑ r ∈ S, |a p.1 p.2 r| * (∏ i, polyWeight (σ p.1 p.2) (r i).1 * polyWeight (σ p.1 p.2) (r i).2 +
      if p.2 = 1 then (∑ i, |dispInner (r i).1 (r i).2|) * polyWeight (σ p.1 p.2) (1, 0) ^ 2 else 0) ≤ C

/-- `y_o(x) = Π_{q_o} q_x`. -/
noncomputable def tangAt (q : Config (Site 0 0) n) (o x : Site 0 0) : Amb n := tang (q o : Amb n) (q x : Amb n)

/-- `S_o = ¼ ∑_{|v|=1} |y_o(o+v)|²`. -/
noncomputable def unitSquare (q : Config (Site 0 0) n) (o : Site 0 0) : ℝ :=
  (∑ i, (‖tangAt q o (o + step 0 0 i)‖ ^ 2 + ‖tangAt q o (o - step 0 0 i)‖ ^ 2)) / 4

/-- One polynomial term at the anchor `o`: the average over the square group of the product of the scalar
products of `y_o(x) = Π_{q_o} q_x`; in degree two the affine part is subtracted. -/
noncomputable def polyTerm {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (o : Site 0 0) (q : Config (Site 0 0) n) :
    ℝ :=
  (∑ g : Bool × Bool × Bool, ∏ i, inner ℝ (tangAt q o (o + sqMap g (r i).1)) (tangAt q o (o + sqMap g (r i).2))) / 8 -
    if h = 1 then (∑ i, dispInner (r i).1 (r i).2) * unitSquare q o else 0

/-- The graph of the common mask of a polynomial term. -/
def polyGraph {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) (o : Site 0 0) : Finset (Bond 0) :=
  (Finset.univ.biUnion fun g => Finset.univ.biUnion fun i =>
      pathBonds o (sqMap g (r i).1) ∪ pathBonds o (sqMap g (r i).2)) ∪
    Finset.univ.biUnion fun i => pathBonds o (step 0 0 i) ∪ pathBonds o (-step 0 0 i)

open Classical in
/-- `∑_P 1_{X_P} P`: the terms of `b^{m/2-j} P_{j,m}`, folded onto the torus of side `w`. -/
noncomputable def polySum (a : PolyCoef) (b u : ℝ) {w : ℕ} [NeZero w] (q : Config (Site w w) n) : ℝ :=
  ∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) * ∑ o : Site w w, ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
    a p.1 p.2 r * if IsShort u (polyGraph r (liftSite o)) (unfold q) then polyTerm r (liftSite o) (unfold q) else 0

/-- `P` lies within `M` of a lattice walk of length at most `M h`. -/
def HasLoad (M : ℕ) (P : Finset (Site l l)) (h : ℕ) : Prop :=
  ∃ c : ℕ → Site l l, (∀ i, siteDist (c i) (c (i + 1)) ≤ 1) ∧ ∀ x ∈ P, ∃ i ≤ M * h, siteDist x (c i) ≤ M

/-- The least load `h ≥ 1` permitted by the support. -/
noncomputable def load (M : ℕ) (P : Finset (Site l l)) : ℕ := sInf {h | 1 ≤ h ∧ HasLoad M P h}

/-- A set of sites of the plane is small for the period `w`: it lies in a Euclidean ball of radius `w/4`. -/
def IsSmall (w : ℕ) (P : Finset (Site 0 0)) : Prop :=
  ∃ c : Site 0 0, ∀ x ∈ P,
    16 * ((coordInt x.1 - coordInt c.1) ^ 2 + (coordInt x.2 - coordInt c.2) ^ 2) ≤ (w : ℤ) ^ 2

/-- `P` is connected by lattice bonds inside `P`. -/
def IsConnectedSupport (P : Finset (Site l l)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, Relation.ReflTransGen (fun a b => b ∈ P ∧ siteDist a b ≤ 1) x y

/-- Smooth errors: a function for each anchor, support and graph. -/
abbrev SmoothFamily (n l : ℕ) : Type :=
  Site l l → Finset (Site l l) → Finset (Bond l) → Config (Site l l) n → ℝ

/-- Signed weights: a function for each support and each set of assigned bonds. -/
abbrev CoverFamily (n l : ℕ) : Type := Finset (Site l l) → Finset (Bond l) → Config (Site l l) n → ℝ

/-- The skew matrices `𝔰𝔬(n)`. -/
abbrev Skew (n : ℕ) : Type := skewAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)

/-- The rotation `exp A` applied to a spin. -/
noncomputable def skewRot (A : Skew n) (v : Sph n) : Sph n :=
  ⟨Matrix.toEuclideanLin (NormedSpace.exp (A : Matrix (Fin n) (Fin n) ℝ)) v, by
    have h : (NormedSpace.exp (A : Matrix (Fin n) (Fin n) ℝ))ᵀ * NormedSpace.exp (A : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      have hA : (A : Matrix (Fin n) (Fin n) ℝ)ᵀ = -(A : Matrix (Fin n) (Fin n) ℝ) := by
        have := skewAdjoint.mem_iff.mp A.2
        rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
      rw [← Matrix.exp_transpose, hA, Matrix.exp_neg]
      exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _))
    have h2 : ‖Matrix.toEuclideanLin (NormedSpace.exp (A : Matrix (Fin n) (Fin n) ℝ)) (v : Amb n)‖ ^ 2 =
        ‖(v : Amb n)‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      have h3 : ∀ x : Fin n → ℝ, ∑ i, x i ^ 2 = x ⬝ᵥ x := fun x => by simp [dotProduct, sq]
      rw [h3, h3]
      change (NormedSpace.exp (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ (v : Amb n).ofLp) ⬝ᵥ
        (NormedSpace.exp (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ (v : Amb n).ofLp) = _
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, h, Matrix.vecMul_one]
    have h4 : ‖(v : Amb n)‖ = 1 := by simp
    rw [h4] at h2
    simpa using (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by simpa using h2)⟩

/-- The spin configuration obtained by rotating each spin by `exp(∑_j z_j A_{j,x})`. -/
noncomputable def rotateBy {m : ℕ} (A : Fin m → Site l l → Skew n) (z : Fin m → ℝ) (q : Config (Site l l) n) :
    Config (Site l l) n := fun x => skewRot (∑ j, z j • A j x) (q x)

/-- A bound `N` on the sum of mixed rotation derivative suprema through order eight at anchor `o`, on spins
with chords below `4u` on `X`. -/
def SmoothNormLe (u : ℝ) (o : Site l l) (X : Finset (Bond l)) (f : Config (Site l l) n → ℝ) (N : ℝ) : Prop :=
  ∃ a : ℕ → ℝ, ∑ m ∈ Finset.range 9, a m ≤ N ∧ ∀ m < 9, ∀ q, (∀ e ∈ X, ‖bondDiff q e‖ < 4 * u) →
    ∀ A : Fin m → Site l l → Skew n,
      (∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        u * (1 + (siteDist x o : ℝ)) ^ 8 * ‖v‖) →
      |iteratedFDeriv ℝ m (fun z => f (rotateBy A z q)) 0 fun j => Pi.single j 1| ≤ a m

/-- The bounds of a family of smooth errors at the exponent `s`. -/
structure SmoothFamily.IsRegular (F : SmoothFamily n l) (M : ℕ) (u s δ : ℝ) : Prop where
  /-- the scale of the walks is positive -/
  scale_pos : 0 < M
  /-- the anchor lies in the graph, the graph in the support, and the support is connected -/
  supp : ∀ o P X, F o P X ≠ 0 → o ∈ bondSites X ∧ bondSites X ⊆ P ∧ IsConnectedSupport P
  /-- `f_X` uses only `X` -/
  isLocal : ∀ o P X, DependsOn (F o P X) (bondSites X : Set (Site l l))
  /-- invariance under simultaneous orthogonal maps -/
  invariant : ∀ o P X (g : Amb n ≃ₗᵢ[ℝ] Amb n) q, F o P X (rotConfig g q) = F o P X q
  /-- eight derivatives along every finite family of rotations, over spins with chords below `4u` on `X` -/
  smooth : ∀ o P X q, (∀ e ∈ X, ‖bondDiff q e‖ < 4 * u) → ∀ (m : ℕ) (A : Fin m → Site l l → Skew n),
    ContDiffAt ℝ 8 (fun z : Fin m → ℝ => F o P X (rotateBy A z q)) 0
  /-- the weighted sum over the terms at one anchor -/
  bound : ∃ N : Site l l → Finset (Site l l) → Finset (Bond l) → ℝ,
    (∀ o P X, SmoothNormLe u o X (F o P X) (N o P X)) ∧
      ∀ o (S : Finset (Finset (Site l l) × Finset (Bond l))),
        ∑ p ∈ S, Real.exp (s * load M p.1) * N o p.1 p.2 ≤ δ

/-- The conditions on the signed weights at the exponent `s`. -/
structure CoverFamily.IsRegular (K : CoverFamily n l) (M : ℕ) (u s κ : ℝ) : Prop where
  /-- the scale of the walks is positive -/
  scale_pos : 0 < M
  /-- measurability -/
  measurable : ∀ P J, Measurable (K P J)
  /-- `k_α` uses only the spins of its support -/
  isLocal : ∀ P J, DependsOn (K P J) (P : Set (Site l l))
  /-- where the weight is not zero, `J_α` is nonempty, lies in the support, consists of long bonds, and the
  support is connected -/
  active : ∀ P J q, K P J q ≠ 0 →
    J.Nonempty ∧ bondSites J ⊆ P ∧ IsConnectedSupport P ∧ ∀ e ∈ J, u < ‖bondDiff q e‖
  /-- invariance under simultaneous orthogonal maps -/
  invariant : ∀ P J (g : Amb n ≃ₗᵢ[ℝ] Amb n) q, K P J (rotConfig g q) = K P J q
  /-- the weighted sum over the supports which contain one site -/
  bound : ∃ N : Finset (Site l l) → Finset (Bond l) → ℝ, (∀ P J q, |K P J q| ≤ N P J) ∧
    ∀ x (S : Finset (Finset (Site l l) × Finset (Bond l))), (∀ p ∈ S, x ∈ p.1) →
      ∑ p ∈ S, Real.exp (s * load M p.1) * N p.1 p.2 ≤ κ

/-- The part of the density which is common to all periods, besides the polynomials: the volume scalar and
the families on the plane. -/
structure BulkData (n : ℕ) where
  /-- `v_i^vol` -/
  vol : ℝ
  /-- the smooth errors on the plane -/
  smooth : SmoothFamily n 0
  /-- the signed weights on the plane -/
  cover : CoverFamily n 0

/-- The conditions on the bulk families. -/
structure BulkData.IsRegular (D : BulkData n) (M : ℕ) (u s δ κ : ℝ) : Prop where
  /-- bounds of the smooth errors -/
  smooth : D.smooth.IsRegular M u s δ
  /-- bounds of the weights -/
  cover : D.cover.IsRegular M u s κ
  /-- translations -/
  translate : ∀ (a o : Site 0 0) (P : Finset (Site 0 0)) (X : Finset (Bond 0)) q,
    D.smooth (o + a) (P.image (· + a)) (X.image fun e => (e.1 + a, e.2)) q = D.smooth o P X (fun x => q (x + a)) ∧
      D.cover (P.image (· + a)) (X.image fun e => (e.1 + a, e.2)) q = D.cover P X (fun x => q (x + a))
  /-- square symmetries -/
  square : ∀ g (o : Site 0 0) (P : Finset (Site 0 0)) (X : Finset (Bond 0)) q,
    D.smooth (sqMap g o) (P.image (sqMap g)) (X.image (sqBond g)) q = D.smooth o P X (fun x => q (sqMap g x)) ∧
      D.cover (P.image (sqMap g)) (X.image (sqBond g)) q = D.cover P X (fun x => q (sqMap g x))
  /-- zero value and zero affine coefficient at alignment -/
  affine : ∀ (o : Site 0 0) (P : Finset (Site 0 0)) (X : Finset (Bond 0)) (e v : Amb n) (h : IsFrame e v),
    D.smooth o P X (fun _ => tilt h 0) = 0 ∧
      iteratedDeriv 2 (fun t : ℝ => D.smooth o P X fun x => tilt h (t * (coordInt x.1 - coordInt o.1 : ℤ))) 0 = 0

/-- Agreement of the torus families on small supports and their graphs with the plane families evaluated on
the periodic extension. -/
def AgreesWithBulk (D : BulkData n) {w : ℕ} (F : SmoothFamily n w) (K : CoverFamily n w) : Prop :=
  ∀ (P : Finset (Site 0 0)) (X : Finset (Bond 0)), IsSmall w P → bondSites X ⊆ P → ∀ q,
    (∀ o ∈ P, F (toTorus w o) (P.image (toTorus w)) (X.image fun e => (toTorus w e.1, e.2)) q =
      D.smooth o P X (unfold q)) ∧
    K (P.image (toTorus w)) (X.image fun e => (toTorus w e.1, e.2)) q = D.cover P X (unfold q)

/-- `Γ` is a signed cover of `D`: disjoint supports whose assigned sets have union `D`. -/
def IsCover (D : Finset (Bond l)) (Γ : Finset (Finset (Site l l) × Finset (Bond l))) : Prop :=
  (Γ : Set (Finset (Site l l) × Finset (Bond l))).PairwiseDisjoint Prod.fst ∧ (∀ α ∈ Γ, α.2.Nonempty) ∧
    Γ.biUnion Prod.snd = D

open Classical in
/-- The sum of products of signed weights over covers of the set of long bonds. -/
noncomputable def coverSum {w : ℕ} [NeZero w] (K : CoverFamily n w) (u : ℝ) (q : Config (Site w w) n) : ℝ :=
  ∑ Γ ∈ (Finset.univ : Finset (Finset (Finset (Site w w) × Finset (Bond w)))).filter
    (IsCover (Finset.univ.filter fun e => u < ‖bondDiff q e‖)), ∏ α ∈ Γ, K α.1 α.2 q

open Classical in
/-- The density on the torus at level `i` and strength `b`, including masked energy, polynomials, smooth
errors and cover weights. -/
noncomputable def densityForm (G : StepGeometry) (i : ℕ) (b u : ℝ) (a : PolyCoef) (D : BulkData n) {w : ℕ}
    [NeZero w] (F : SmoothFamily n w) (K : CoverFamily n w) (q : Config (Site w w) n) : ℝ :=
  Real.exp (D.vol * (w : ℝ) ^ 2 - b * maskedEnergy G i u q - polySum a b u q -
    ∑ o, ∑ P, ∑ X, if IsShort u X q then F o P X q else 0) * coverSum K u q

/-- Availability of the prescribed density form and regularity bounds through level `j` on side `R`, using
common bulk data on all periods. -/
def IsRegularPrefix (φ : ℝ → ℝ) (L : ℕ) [NeZero L] (G : StepGeometry) (a : ℕ → PolyCoef)
    (H P Dlog β : ℝ) (N : ℕ) (b : ℕ → ℝ) (D : ℕ → BulkData n) (j R : ℕ) : Prop :=
  j ≤ N ∧ 3 * L ^ j ≤ R ∧ L ^ j ∣ R ∧ ∀ i ≤ j, (D i).IsRegular (stepM n L H (N - i)) (stepU n L H P (N - i)) 64 (stepDelta n L H Dlog (N - i))
      (stepW n L H P (N - i)) ∧
    ∀ (w : ℕ) [NeZero w], L ^ i * w = R → ∃ (F : SmoothFamily n w) (K : CoverFamily n w),
      F.IsRegular (stepM n L H (N - i)) (stepU n L H P (N - i)) 64 (stepDelta n L H Dlog (N - i)) ∧
      K.IsRegular (stepM n L H (N - i)) (stepU n L H P (N - i)) 64 (stepW n L H P (N - i)) ∧
      AgreesWithBulk (D i) F K ∧
      ∀ V, obsIter φ L w i b (fun q => Real.exp (-torusEnergy β q)) V =
        densityForm G i (b i) (stepU n L H P (N - i)) (a i) (D i) F K V

end

section

open MeasureTheory Filter
open scoped Topology ContDiff NNReal ENNReal

/-- The part of Theorem B on the strengths alone, for the sequences `α, ζ` and one choice of `H, β`:
existence of the limits up to level `N` (i), increments (ii), comparison with the grid (iii). -/
def StrengthBounds (n L : ℕ) [NeZero L] (φ : ℝ → ℝ) (α ζ : ℕ → ℝ) (C D H β : ℝ) (b : ℕ → ℝ) : Prop :=
  IsStrength n φ L β (gridTop n L H β) b ∧
    (∀ i < gridTop n L H β, ∀ B, IsRemaining n β ((L : ℝ) ^ i) B →
      |b (i + 1) - b i - (α i + ζ i / b i)| ≤ C * (Real.log B ^ D / B ^ 2)) ∧
    ∀ j ≤ gridTop n L H β, ∀ B, IsRemaining n β ((L : ℝ) ^ j) B →
      |logLength n (b j) - logLength n B -
          2 * Real.pi / ((n : ℝ) - 2) * ∑ i ∈ Finset.range j, (α i + stiffGamma n L)| ≤
        C * (Real.log B ^ D / B) ∧
      |b j - B| ≤ C

/-- The divisibility and lower bounds on the period required for a prefix of length `j` in Theorem B. -/
def IsPrefixSide (n L : ℕ) (C H : ℝ) (N j R : ℕ) : Prop :=
  0 < R ∧ L ^ j ∣ R ∧ ∀ i ≤ j, C * stepM n L H (N - i) ≤ (R : ℝ) / (L : ℝ) ^ i

/-- The conditional cost of a rotation in the square with corner `a` and side `ℓ`, given the exterior of
`η`, at penalty weight `w = β/h²`. -/
noncomputable def squareCost {R n : ℕ} (β : ℝ) (η : Config (Site R R) n) (a : Site R R) (ℓ : ℕ) (w : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  rotCost (condLaw β (square a ℓ) η) w A

/-- The trace estimate of Theorem C: a measurable majorant of `(tr 𝒦/(d t_j) - 1)₊` has small `L^m` norm.
The majorant makes the statement independent of the measurability of the cost in the exterior spins. -/
def TraceBound {R n : ℕ} [NeZero R] (β B : ℝ) (a : Site R R) (ℓ : ℕ) (h m δ : ℝ) : Prop :=
  ∃ G : Config (Site R R) n → ℝ, Measurable G ∧
    eLpNorm G (ENNReal.ofReal m) (torusLaw β R R n) ≤ ENNReal.ofReal δ ∧
    ∀ᵐ η ∂torusLaw β R R n, 0 ≤ G η ∧
      traceCost (condLaw β (square a ℓ) η) (β / h ^ 2) / (((n : ℝ) - 1) * (B / β)) - 1 ≤ G η

/-- The matrix estimate of Theorem C, for all `h_j ≤ h ≤ ∞` at once: penalty weights in `[0, β/h_j²]`.
`e'` is the direction of the mean spin on `Q + ℓ (1,0)`. The operator norm is that of a quadratic form
in `A ∈ so(n)` with `|A|² = tr(A*A)/2`. -/
def MatrixBound {R n : ℕ} [NeZero R] (β B : ℝ) (a : Site R R) (ℓ : ℕ) (h m δ : ℝ) : Prop :=
  ∃ G : Config (Site R R) n → ℝ, Measurable G ∧
    eLpNorm G (ENNReal.ofReal m) (torusLaw β R R n) ≤ ENNReal.ofReal δ ∧
    ∀ᵐ η ∂torusLaw β R R n, ∀ w : ℝ, 0 ≤ w → w ≤ β / h ^ 2 → ∀ A : Matrix (Fin n) (Fin n) ℝ,
      A.transpose = -A →
      |squareCost β η a ℓ w A / (B / β) -
          ‖Matrix.toEuclideanLin A (meanDir η (square (a + ((ℓ : ZMod R), 0)) ℓ))‖ ^ 2| ≤
        G η * soNormSq A

/-- First coordinate of a vector. -/
def firstCoord {n : ℕ} (v : Amb n) : ℝ := if h : 0 < n then v ⟨0, h⟩ else 0

/-- The spin wave `X_p` with `p = 2πk/R`; momenta modulo `2πℤ²` are the `k ∈ (ℤ/R)²`. -/
noncomputable def spinWave {R n : ℕ} [NeZero R] (k : Site R R) (q : Config (Site R R) n) : ℂ :=
  ((√((n : ℝ) / ((n : ℝ) - 1)) / R : ℝ) : ℂ) *
    ∑ x : Site R R, ZMod.stdAddChar (k.1 * x.1 + k.2 * x.2) * ((firstCoord (q x : Amb n) : ℝ) : ℂ)

/-- The symbol `ω(p) = 4 ∑_μ sin²(p_μ/2)` at `p = 2πk/R`. -/
noncomputable def torusSymbol {R : ℕ} (k : Site R R) : ℝ :=
  4 * (Real.sin (Real.pi * k.1.val / R) ^ 2 + Real.sin (Real.pi * k.2.val / R) ^ 2)

/-- The laws of Theorem E at inverse temperature `β`: `μ_R` for an integer `R ≥ a r_β`, and the
periodic plane limit, for which the period is `0`, so that `Site 0 0 = ℤ²`. -/
inductive IsModelLaw (n : ℕ) (a β : ℝ) : (R : ℕ) → Measure (Config (Site R R) n) → Prop
  /-- the torus of side `R` -/
  | torus (R : ℕ) [NeZero R] (h3 : 3 ≤ R) (hR : a * rBeta n β ≤ R) : IsModelLaw n a β R (torusLaw β R R n)
  /-- the periodic plane limit -/
  | plane (μ : Measure (Config (Site 0 0) n)) (h : IsPlaneLimit β μ) : IsModelLaw n a β 0 μ

/-- The exponent `p_l = l(l+n-2)/(n-2)`. -/
noncomputable def harmonicExponent (n l : ℕ) : ℝ := (l : ℝ) * (l + n - 2) / ((n : ℝ) - 2)

/-- The data of one instance in Theorem G: `β ≥ β₀`, an integer side `R ≥ a r_β`, a length `r` with `r, B(r) ≥ M`. -/
def IsFieldRange (n : ℕ) (a β₀ M β : ℝ) (R : ℕ) (r B : ℝ) : Prop :=
  β₀ ≤ β ∧ 3 ≤ R ∧ a * rBeta n β ≤ R ∧ M ≤ r ∧ M ≤ B ∧ IsRemaining n β r B

/-- The quadratic Wasserstein convergence rates of Theorem G for cutoff Sobolev paths and finite families of
smooth test profiles. -/
def FieldRates (n : ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ h : E2 → ℝ, IsAnchorWeight h → ∀ T₀ : ℝ, 0 < T₀ →
    (∀ ε : ℝ, 0 < ε → ∀ χ : E2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → ∃ C M : ℝ, 1 ≤ M ∧
      ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), IsFieldRange n a β₀ M β R r B →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (E : Ω' → Amb n)
        (W : (ℝ × E2 → ℝ) → Ω' → Amb n), IsLimitData P' E W →
      (∀ᵐ o ∂P, anchor β r B h (fun t => q t o) ≠ 0) ∧
      ∃ (X : Ω → PathSpace n ε T₀) (Y : Ω' → PathSpace n ε T₀),
        (∀ o, IsCutoffPath χ (anchoredField β r B h fun t => q t o) (X o)) ∧ IsLimitPath P' E W h χ Y ∧
        AEMeasurable (fun o => (anchorDir β r B h (fun t => q t o), X o)) P ∧
        AEMeasurable (fun o => (E o, Y o)) P' ∧
        CoupledWithin (P.map fun o => (anchorDir β r B h (fun t => q t o), X o)) (P'.map fun o => (E o, Y o))
          (C * min r (B ^ (1 / 6 : ℝ)) ^ (-(min 1 ε / 16384)))) ∧
    ∀ ρ : ℝ, 0 < ρ → ∃ C M : ℝ, 1 ≤ M ∧
      ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), IsFieldRange n a β₀ M β R r B →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (E : Ω' → Amb n)
        (W : (ℝ × E2 → ℝ) → Ω' → Amb n), IsLimitData P' E W →
      ∀ (k : ℕ) (K : ℝ) (f : Fin k → E2 → ℝ), 1 ≤ k → 1 ≤ K → (∀ i, ContDiff ℝ ∞ (f i)) →
        (∀ i x, f i x ≠ 0 → ∀ j, |x j| ≤ ρ) → (∀ i, ∀ m ≤ 10, ∀ x, ‖iteratedFDeriv ℝ m (f i) x‖ ≤ K) →
      (∀ᵐ o ∂P, anchor β r B h (fun t => q t o) ≠ 0) ∧
      ∃ (X : Ω → ProfilePath n k T₀) (Y : Ω' → ProfilePath n k T₀),
        (∀ o t i c, X o t (i, c) = (∫ x, f i x • anchoredField β r B h (fun t => q t o) t x) c) ∧
        (∀ t i, ∀ᵐ o ∂P', ∀ c, Y o t (i, c) = limitField E W h t (f i) o c) ∧
        AEMeasurable (fun o => (anchorDir β r B h (fun t => q t o), X o)) P ∧
        AEMeasurable (fun o => (E o, Y o)) P' ∧
        CoupledWithin (P.map fun o => (anchorDir β r B h (fun t => q t o), X o)) (P'.map fun o => (E o, Y o))
          (C * K * (k : ℝ) ^ (5 / 4 : ℝ) * min r (B ^ (1 / 6 : ℝ)) ^ (-(1 / 256 : ℝ)))

/-- **Theorem A, mass and pressure**. The upper spectral edge, the limits and the
pressure are asserted to exist. The constants depend on `n` only. -/
def TheoremA : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∃ (μ : Measure (Config (Site 0 0) n)) (p mAll mInv mSp : ℝ),
      IsProbabilityMeasure μ ∧ IsPlaneLimit β μ ∧ IsPressure n β p ∧
      IsTransferMass μ (fun _ => True) mAll ∧ IsTransferMass μ IsOInvariant mInv ∧ IsSpinMass μ mSp ∧
      c / rBeta n β ≤ mAll ∧ mAll = mSp ∧ mSp ≤ mInv ∧ mInv ≤ C / rBeta n β ∧
      ∀ (R : ℕ) [NeZero R], 3 ≤ R → C * rBeta n β ≤ R →
        0 ≤ excess n β p R R ∧ excess n β p R R ≤ C * Real.exp (-(c * R / rBeta n β)) ∧
        ∀ (a : Site 0 0) (s : ℕ), 3 * s ≤ R →
          SquareTVLe β R μ a s (C * Real.exp (-(c * R / rBeta n β)))

/-- Theorem B on stiffness, with increment and grid estimates and availability of regular prefixes with common
bulk data. -/
def TheoremB : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∃ (α ζ : ℕ → ℝ) (ρ C_L : ℝ) (G : StepGeometry) (a : ℕ → PolyCoef) (σ : ℕ → ℕ → ℝ),
      0 < ρ ∧ ρ < 1 ∧ 3 ≤ C_L ∧
      (∀ i, |α i + stiffGamma n L| + |ζ i + stiffGamma n L / (2 * Real.pi)| ≤ C_L * ρ ^ i) ∧
      G.IsValid φ L C_L ∧ (∀ i, CoefBound (a i) σ C_L) ∧
      ∃ P₀ : ℝ, ∀ P : ℝ, P₀ ≤ P → ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∃ H₀ C : ℝ, 1 < H₀ ∧
        ∀ H β : ℝ, H₀ ≤ H → H ≤ β → ∃ b : ℕ → ℝ, StrengthBounds n L φ α ζ C D H β b ∧
          ∃ Y : ℕ → BulkData n, ∀ j ≤ gridTop n L H β, ∀ R : ℕ,
            IsPrefixSide n L C_L H (gridTop n L H β) j R →
              IsRegularPrefix φ L G a H P D β (gridTop n L H β) b Y j R

/-- The light form of Theorem B on stiffness, with an exponential bound on the difference between the
finite-period sum and the limiting strength. -/
def TheoremBLight : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∃ (α ζ : ℕ → ℝ) (ρ C_L c : ℝ), 0 < ρ ∧ ρ < 1 ∧ 3 ≤ C_L ∧ 0 < c ∧
      (∀ i, |α i + stiffGamma n L| + |ζ i + stiffGamma n L / (2 * Real.pi)| ≤ C_L * ρ ^ i) ∧
      ∃ D₀ : ℝ, ∀ D : ℝ, D₀ ≤ D → ∃ H₀ C : ℝ, 1 < H₀ ∧
        ∀ H β : ℝ, H₀ ≤ H → H ≤ β → ∃ b : ℕ → ℝ, StrengthBounds n L φ α ζ C D H β b ∧
          ∀ j ≤ gridTop n L H β, ∀ (w : ℕ) [NeZero w],
            IsPrefixSide n L C_L H (gridTop n L H β) j (L ^ j * w) →
              ∀ (e v : Amb n) (h : IsFrame e v), |stiffnessSum h φ L w β j b - b j| ≤
                C * Real.exp (-(c * w / stepM n L H (gridTop n L H β - j)))

/-- **Theorem C, rotation cost**. The threshold for `B_j` and the constant may
depend on `H`, `m_*`, `m` and `p₀`; they are uniform in `β`, the level, the period and the position. With
`m_* ≥ 2` the neighbouring square `Q + ℓ_j(1,0)` is disjoint from `Q`, so that `e'` depends on the exterior spins. -/
def TheoremC : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → IsDyadic L → ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ mStar : ℕ, m₀ ≤ mStar → ∀ m p₀ : ℝ, 2 ≤ m → 1 ≤ p₀ →
      ∃ C B₀ : ℝ, 1 ≤ B₀ ∧ ∀ β : ℝ, H ≤ β → ∀ j ≤ gridTop n L H β, ∀ B, IsRemaining n β ((L : ℝ) ^ j) B →
        B₀ ≤ B →
        (∀ (R : ℕ) [NeZero R], 3 ≤ R → L ^ j ∣ R → ∀ a : Site R R,
          TraceBound (n := n) β B a (L ^ j) ((L : ℝ) ^ j * B ^ (-p₀)) m (C * B ^ (-(1 / 3 : ℝ)))) ∧
        ∀ (R : ℕ) [NeZero R], IsFullWeakPeriod n L mStar H β R →
          (∀ a : Site R R,
            MatrixBound (n := n) β B a (L ^ j) ((L : ℝ) ^ j * B ^ (-p₀)) m (C * B ^ (-(1 / 3 : ℝ)))) ∧
          ∀ r : ℝ, (L : ℝ) ^ j ≤ r → r < L * (L : ℝ) ^ j →
            |(∑ q ∈ planes n, hodgePairing (torusLaw β R R n) (r ^ 2 / β) (rotField (planeGen q.1 q.2))) /
                (((n : ℝ) - 1) * (R : ℝ) ^ 2) - B / β| ≤ C * B ^ (-(1 / 3 : ℝ)) * (B / β)

/-- **Theorem D, mobility**. The level is `j = ⌊log_L r⌋` and the bound is uniform in the
momentum. -/
def TheoremD : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → IsDyadic L → ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ mStar : ℕ, m₀ ≤ mStar → ∃ C B₀ : ℝ, 1 ≤ B₀ ∧ ∀ β : ℝ, H ≤ β →
      ∀ (R : ℕ) [NeZero R], IsFullWeakPeriod n L mStar H β R →
        ∀ r : ℝ, 1 ≤ r → r ≤ (L : ℝ) ^ gridTop n L H β →
          ∀ B, IsRemaining n β ((L : ℝ) ^ ⌊Real.logb L r⌋₊) B → B₀ ≤ B → ∀ k : Site R R,
            |responseMin (torusLaw β R R n) (spinWave k) (β / r ^ 2) / mobilityScale n β B -
                1 / (1 + r ^ 2 * torusSymbol k)| +
              |mobilityMin (torusLaw β R R n) (spinWave 0) (β / r ^ 2) / mobilityScale n β B - 1| ≤
              C * B ^ (-(1 / 3 : ℝ))

/-- **Theorem E, slow invariant observables**. -/
def TheoremE : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a → ∃ C β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
    ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ], IsModelLaw n a β R μ →
      gap μ ≤ gapInv μ ∧ gapInv μ ≤ ENNReal.ofReal (C / tBeta n β)

/-- **Theorem F, spin correlations**. The first estimate holds at every pair of sites
and every time at which the remaining stiffness at `r = max(1, |x-y|, √(βt))` is large. The sum over the
sites and the time integral converge; this is part of the statement. -/
def TheoremF : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : ℝ, 0 < a → ∀ l : ℕ, 1 ≤ l →
    (∃ C B₀ : ℝ, 1 ≤ B₀ ∧ ∀ β : ℝ,
      ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ], IsModelLaw n a β R μ →
        ∀ (x y : Site R R) (t : ℝ), 0 ≤ t → ∀ B,
          IsRemaining n β (max 1 (max (siteDist x y : ℝ) √(β * t))) B → B₀ ≤ B →
            |corrHarmonic μ l t x y - (B / β) ^ harmonicExponent n l| ≤
              C / B * (B / β) ^ harmonicExponent n l) ∧
    ∃ c C β₀ : ℝ, 0 < c ∧ 0 < β₀ ∧
      (∀ β : ℝ, β₀ ≤ β →
        ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ], IsModelLaw n a β R μ →
          Summable (fun y : Site R R => corrHarmonic μ l 0 0 y) ∧
          c * (rBeta n β ^ 2 * β ^ (-harmonicExponent n l)) ≤ ∑' y : Site R R, corrHarmonic μ l 0 0 y ∧
          ∑' y : Site R R, corrHarmonic μ l 0 0 y ≤ C * (rBeta n β ^ 2 * β ^ (-harmonicExponent n l))) ∧
      ∀ K : ℝ, 0 < K → ∃ c' C' : ℝ, 0 < c' ∧ ∀ β : ℝ, β₀ ≤ β →
        ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ], IsModelLaw n a β R μ →
          IntervalIntegrable (fun t => corrHarmonic μ l t (0 : Site R R) 0) volume 0 (K * tBeta n β) ∧
          c' * (tBeta n β * β ^ (-harmonicExponent n l)) ≤
            ∫ t in (0 : ℝ)..K * tBeta n β, corrHarmonic μ l t (0 : Site R R) 0 ∧
          ∫ t in (0 : ℝ)..K * tBeta n β, corrHarmonic μ l t (0 : Site R R) 0 ≤
            C' * (tBeta n β * β ^ (-harmonicExponent n l))

/-- Theorem G on existence of the stationary process, convergence of the anchored field to its continuous
limit, and the rates in `FieldRates`. -/
def TheoremG : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (∀ (β : ℝ) (R : ℕ) [NeZero R], 0 < β → 3 ≤ R →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (q : ℝ≥0 → Ω → Config (Site R R) n),
        IsProbabilityMeasure P ∧ IsLangevin β R P q) ∧
    (∀ a : ℝ, 0 < a → ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ h : E2 → ℝ, IsAnchorWeight h →
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
        (E : Ω' → Amb n) (W : (ℝ × E2 → ℝ) → Ω' → Amb n), IsLimitData P' E W ∧
        (∀ t : ℝ, 0 ≤ t → ∀ f : E2 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          MemLp (limitKernel h t f) 2 (volume : Measure (ℝ × E2))) ∧
        ∀ T₀ ε : ℝ, 0 < T₀ → 0 < ε → ∀ χ : E2 → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
          ∃ Y : Ω' → PathSpace n ε T₀, AEMeasurable Y P' ∧ IsLimitPath P' E W h χ Y ∧
            ∀ (G : BoundedContinuousFunction (Amb n × PathSpace n ε T₀) ℝ) (η : ℝ), 0 < η →
              ∃ M : ℝ, 1 ≤ M ∧ ∀ β : ℝ, β₀ ≤ β → ∀ (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
                ∀ r B : ℝ, M ≤ r → M ≤ B → IsRemaining n β r B →
                ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
                  (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
                  (∀ᵐ o ∂P, anchor β r B h (fun t => q t o) ≠ 0) ∧
                  ∃ X : Ω → PathSpace n ε T₀, AEMeasurable X P ∧
                    (∀ o, IsCutoffPath χ (anchoredField β r B h fun t => q t o) (X o)) ∧
                    |∫ o, G (anchorDir β r B h (fun t => q t o), X o) ∂P - ∫ o, G (E o, Y o) ∂P'| ≤ η) ∧
    FieldRates n
end

/-- The main theorems of the paper. -/
theorem main : TheoremA ∧ TheoremB ∧ TheoremBLight ∧ TheoremC ∧ TheoremD ∧ TheoremE ∧ TheoremF ∧ TheoremG := by sorry

end SigmaModelComparator.Stiffness
