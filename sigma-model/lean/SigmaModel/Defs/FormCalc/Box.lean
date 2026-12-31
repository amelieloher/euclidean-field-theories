module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import SigmaModel.Defs.FormCalc.Laws
public import SigmaModel.Defs.Scales

/-!
# x.s1213.norm, x.s1213.past, x.s1213.site, x.s1415.speeds, x.s1415.pairenergy

(Paper, L369–L379, L4753–L4775, L4919–L4928, L5405–L5412, L5729–L5740.)

A field on the whole lattice is a function `U` of all spins with components at all site labels. In a
region `Q` its components with labels in `Q`, as functions of the spins in `Q`, form the class
`boxCls β Q U η`, for every exterior configuration `η`.

* `boxPair β h Q U η` is the conditional minimal pair `(Y, √μ T)` at penalty `μ = β/h²`. So
  `‖boxPair β h Q U η‖²` is the cost before division by the area, `ℳ_{Q,h}(U)` of L4721, and
  `|Q| 𝒦_{Q,h}[A,A]` for `U = U_A` (`FormCalc.BoxCost`).
* `rotArr f A` is the rotation field `∑_x f_x A_x q_x`. With `f = 1/w` it is `U^w` (L5735), with an
  indicator `f` it is `U_A^D`, and with a matrix at each site it is `R(A)` (L3840).
* `labelCost w V x` is `e_x(V)` of L5738 and `minCost w V` is `m_w(V)`. At the constant speed `h/√β`
  the first is `e_x` of L5408.
* `traceRatio β h a ℓ η` is `Z = tr 𝒦_{D,h} / d` of L4761 and `IsCostPast` the hypothesis
  (e.cost.past).
* `slowNorm β r Q m U μ` is `𝒩(U)` of L4923 with `m = 2p_-`. The spectral projection `𝒫_{Q,r}` is
  replaced by the resolvent `(1 + (r²/β) δd)⁻¹`, the first component of the pair
  (`FormCalc.SlowTests`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FormCalc

section General

variable {ι : Type*} [Fintype ι] {n p : ℕ} {𝕜 : Type*} [RCLike 𝕜] {ν : Measure (Config ι n)}

/-- The rotation field with amplitudes `f_x` and matrices `A_x`. -/
noncomputable def rotArr {ι : Type*} {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (f : ι → 𝕜)
    (A : ι → Matrix (Fin n) (Fin n) ℝ) (q : Config ι n) : Idx ι n 1 → 𝕜 :=
  oneArr fun x i => f x * ((Matrix.toEuclideanLin (A x) (q x : Amb n) i : ℝ) : 𝕜)

/-- `m_w(V)`: the minimum of `‖V - δ_w T‖² + ‖T‖²` over two-forms `T`, in any degree of `V`. -/
noncomputable def minCost (w : ι → ℝ) (V : FormSp 𝕜 ν p) : ℝ := ‖minPair (extGraph 𝕜 ν w p) V‖ ^ 2

/-- `e_x(V) = ∫ |Y_x|² + ½ ∑_z ∫ |T_xz|²` for the pair `(Y, T)` of the minimum. -/
noncomputable def labelCost (w : ι → ℝ) (V : FormSp 𝕜 ν (p + 1)) (x : ι) : ℝ :=
  siteEnergy (minPair (extGraph 𝕜 ν w (p + 1)) V).fst x +
    siteEnergy (minPair (extGraph 𝕜 ν w (p + 1)) V).snd x

end General

variable {t w n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- The components with labels in `Q`, as functions of the spins in `Q`, the others being `η`. -/
def boxArr (Q : Finset (Site t w)) (U : Config (Site t w) n → Idx (Site t w) n p → 𝕜)
    (η : Config (Site t w) n) (q : Config Q n) : Idx Q n p → 𝕜 :=
  fun I => U (glue Q q η) fun k => ((I k).1, (I k).2)

/-- The class of a field in the conditional law. -/
noncomputable def boxCls (β : ℝ) (Q : Finset (Site t w))
    (U : Config (Site t w) n → Idx (Site t w) n p → 𝕜) (η : Config (Site t w) n) :
    FormSp 𝕜 (condLaw β Q η) p :=
  cls (condLaw β Q η) (boxArr Q U η)

/-- The conditional minimal pair at penalty `β/h²`. -/
noncomputable def boxPair (β h : ℝ) (Q : Finset (Site t w))
    (U : Config (Site t w) n → Idx (Site t w) n p → 𝕜) (η : Config (Site t w) n) :
    WithLp 2 (FormSp 𝕜 (condLaw β Q η) p × FormSp 𝕜 (condLaw β Q η) (p + 1)) :=
  minPair (extGraph 𝕜 (condLaw β Q η) (fun _ => h / √β) p) (boxCls β Q U η)

/-- `𝒩(U)`, the `L^m` norm over the exterior of the conditional norm of the slow part of `U`. -/
noncomputable def slowNorm (β r : ℝ) (Q : Finset (Site t w)) (m : ℝ)
    (U : Config (Site t w) n → Idx (Site t w) n p → 𝕜) (μ : Measure (Config (Site t w) n)) : ℝ≥0∞ :=
  eLpNorm (fun η => ‖(boxPair β r Q U η).fst‖) (ENNReal.ofReal m) μ

/-- `Z(D) = tr 𝒦_{D,h} / d` for the square `D` with corner `a` and side `ℓ`. -/
noncomputable def traceRatio (β h : ℝ) (a : Site t w) (ℓ : ℕ) (η : Config (Site t w) n) : ℝ :=
  traceCost (condLaw β (square a ℓ) η) (β / h ^ 2) / ((n : ℝ) - 1)

/-- The hypothesis (e.cost.past) at order `m`, for the levels below `j` on every period divisible by
the side. `B k` is the remaining stiffness at `L^k` and `h_k = L^k B_k^{-p₀}`. The period is at
least three, as the model requires (L200). -/
def IsCostPast (n L : ℕ) (β p₀ m : ℝ) (B : ℕ → ℝ) (j : ℕ) : Prop :=
  ∀ k < j, IsRemaining n β ((L : ℝ) ^ k) (B k) ∧
    ∀ (R : ℕ) [NeZero R], 3 ≤ R → L ^ k ∣ R → ∀ a : Site R R,
      eLpNorm (traceRatio (n := n) β ((L : ℝ) ^ k * B k ^ (-p₀)) a (L ^ k)) (ENNReal.ofReal m)
        (torusLaw β R R n) ≤ ENNReal.ofReal (2 * (B k / β))

end SigmaModel.FormCalc
