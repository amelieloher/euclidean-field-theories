module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import SigmaModel.Defs.Spins

/-!
# Shared carriers for b.jet-norm, b.param-smooth, and b.sphere-chart

The users of the weighted jets are x.s45.smoothnorm, x.s45.centre and l.exp.weights
(L1074–1079, L1336, L1536–1551), and the seven-derivative remainder at L6949–6957.
The order and site weights are inputs. Each parameter field has the finite product sup norm.
-/

@[expose] public section

namespace SigmaModel.Bg

noncomputable section

/-- The factorially weighted sum of operator norms of derivatives of orders 0 through r.
This is a pointwise quantity, read at points of `ContDiffAt 𝕜 r f`. -/
def jetNormOver (𝕜 : Type*) [NontriviallyNormedField 𝕜] {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (r : ℕ) (f : V → W) (v : V) : ℝ :=
  ∑ j ∈ Finset.range (r + 1), ((j.factorial : ℝ)⁻¹) * ‖iteratedFDeriv 𝕜 j f v‖

/-- The real jet used for variations of the spins, also for complex-valued coefficients. -/
abbrev jetNorm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] := jetNormOver ℝ (V := V) (W := W)

/-- Radial normalization, used on nonzero vectors. -/
def normalizeVector {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V) : V :=
  ‖v‖⁻¹ • v

/-- A weighted perturbation of unit spins, in ambient coordinates.
Near zero each pre-normalization vector is nonzero. The choices of weights in L1540–1541
are constant weights and weights multiplied by the eighth power of one plus the distance. -/
def moveSpins {ι : Type*} {n : ℕ} (w : ι → ℝ) (q : ι → Sph n)
    (v : ι → Amb n) : ι → Amb n :=
  fun i => normalizeVector ((q i : Amb n) + w i • v i)

/-- The weighted jet at a spin configuration, for functions given in ambient coordinates.
Read when the pulled back function is smooth through order r near zero. The comparison with the
printed norm of L1074–1078, which uses rotations, belongs to x.s45.smoothnorm. -/
def spinJetNorm {ι W : Type*} [Fintype ι] {n : ℕ}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (r : ℕ) (w : ι → ℝ) (q : ι → Sph n)
    (f : (ι → Amb n) → W) : ℝ :=
  jetNorm r (f ∘ moveSpins w q) 0

end

end SigmaModel.Bg
