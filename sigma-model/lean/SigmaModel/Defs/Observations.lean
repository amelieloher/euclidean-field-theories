module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import SigmaModel.Defs.Spins

/-!
# Regular observations and the strengths `b_j` (paper, L327–L340, L762–L772)

One observation maps a density on the torus of side `L·M` to a density on the torus of side `M`: an explicit
integral, with the average over the mark and over the sampled site already carried out. `obsIter` composes
`j` observations with strengths `b 0, …, b (j-1)`.

The strength `b j` is the limit (e.stiffness) of a sum of mixed derivatives of `-log` of the level `j`
density, which itself uses only `b 0, …, b (j-1)`. `IsStrength` is the relation "for every `j ≤ J` the limit
exists and is `b j`". Nothing is defined through a limit that may fail to exist, and
`IsStrength.unique` shows that the relation determines `b 0, …, b J`. In particular the strengths depend on
`β, L` and the bump only: neither `H` nor the cutoffs `P_cut, D_log` occur (second sentence of
Theorem B (i), L349).
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ContDiff

namespace SigmaModel

variable {n : ℕ}

/-- The bump of Definition 2.1 (L328). -/
structure IsBump (φ : ℝ → ℝ) : Prop where
  /-- smooth -/
  smooth : ContDiff ℝ ∞ φ
  /-- even -/
  even : ∀ x, φ (-x) = φ x
  /-- nonnegative -/
  nonneg : ∀ x, 0 ≤ φ x
  /-- supported on `[-.14, .14]` -/
  support : ∀ x, 0.14 < |x| → φ x = 0
  /-- positive on `[-.1, .1]` -/
  pos : ∀ x, |x| ≤ 0.1 → 0 < φ x

/-- Unnormalised weight of the site with offsets `k ∈ {0,…,L-1}²` in a square of side `L`; the centre has
offsets `(L-1)/2` (L328). -/
noncomputable def rawWeight (φ : ℝ → ℝ) (L : ℕ) (k : Fin L × Fin L) : ℝ :=
  φ (((k.1 : ℕ) - ((L : ℝ) - 1) / 2) / L) * φ (((k.2 : ℕ) - ((L : ℝ) - 1) / 2) / L)

/-- The weights `Q_{Yx}`, which sum to one. For `L ≥ 8` the sum of the raw weights is positive. -/
noncomputable def obsWeight (φ : ℝ → ℝ) (L : ℕ) (k : Fin L × Fin L) : ℝ :=
  rawWeight φ L k / ∑ k', rawWeight φ L k'

/-- The smooth selector `ψ` of Definition 4.1 (L764–L767). -/
noncomputable def selector (s : ℝ) : ℝ :=
  if s ≤ 1 / 2 then 0 else if 3 / 4 ≤ s then 1 else
    Real.exp (-1 / (s - 1 / 2)) / (Real.exp (-1 / (s - 1 / 2)) + Real.exp (-1 / (3 / 4 - s)))

/-- Density `z_d(b)⁻¹ e^{-b|v-u|²/2}` of the output given the chosen unit vector `u` (L769); the
normalisation does not depend on the unit vector `u`. -/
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

instance obsSide_neZero (L w : ℕ) [hL : NeZero L] [hw : NeZero w] : ∀ j, NeZero (obsSide L w j)
  | 0 => hw
  | j + 1 => ⟨Nat.mul_ne_zero hL.out (obsSide_neZero L w j).out⟩

theorem obsSide_eq (L w j : ℕ) : obsSide L w j = L ^ j * w := by
  induction j with
  | zero => simp [obsSide]
  | succ j ih => rw [obsSide, ih, pow_succ]; ring

/-- `j` observations with strengths `b 0, …, b (j-1)`, the first acting on the finest torus. -/
noncomputable def obsIter (φ : ℝ → ℝ) (L w : ℕ) [NeZero L] [NeZero w] : (j : ℕ) → (ℕ → ℝ) →
    (Config (Site (obsSide L w j) (obsSide L w j)) n → ℝ) → Config (Site w w) n → ℝ
  | 0, _, f => f
  | j + 1, b, f => obsIter φ L w j (fun i => b (i + 1)) (obsStep φ L (obsSide L w j) (b 0) f)

/-- `U_{j,w}` up to an additive constant (L332): the negative logarithm of the level `j` density, started
from the Gibbs law on side `L^j w`. The constant `log Z_β` does not affect derivatives. -/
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

/-- Squared Euclidean norm of the centred representative of `x` (L337). -/
def sqNorm {w : ℕ} (x : Site w w) : ℝ := (x.1.valMinAbs : ℝ) ^ 2 + (x.2.valMinAbs : ℝ) ^ 2

/-- The sum in (e.stiffness), L334–L335, with its factor `-1/4`. The site `x = 0` has weight zero. -/
noncomputable def stiffnessSum {e v : Amb n} (h : IsFrame e v) (φ : ℝ → ℝ) (L w : ℕ) [NeZero L] [NeZero w]
    (β : ℝ) (j : ℕ) (b : ℕ → ℝ) : ℝ :=
  -(1 / 4) * ∑ x : Site w w, sqNorm x *
    deriv (fun s => deriv (fun t => levelPotential φ L w β j b (twoTilt h x s t)) 0) 0

/-- The formula (e.stiffness) is literal at level `j` on the side `w`: the level density is positive, and its
negative logarithm is twice continuously differentiable along the tilts of two spins (L332–L337, L773). Without
this the total functions `log` and `deriv` could return zero. -/
def StiffnessSumValid (n : ℕ) (φ : ℝ → ℝ) (L w : ℕ) [NeZero L] [NeZero w] (β : ℝ) (j : ℕ) (b : ℕ → ℝ) : Prop :=
  (∀ V, 0 < obsIter (n := n) φ L w j b (fun q => Real.exp (-torusEnergy β q)) V) ∧
    ∀ (e v : Amb n) (h : IsFrame e v) (x : Site w w),
      ContDiff ℝ 2 fun z : ℝ × ℝ => levelPotential φ L w β j b (twoTilt h x z.1 z.2)

/-- `b 0, …, b J` are the strengths of Definition 2.1 at inverse temperature `β`: `b 0 = β`, all are
positive, and for each `j ≤ J` the formula (e.stiffness) is literal on every side `w ≥ 3` and its limit exists and
equals `b j`. -/
def IsStrength (n : ℕ) (φ : ℝ → ℝ) (L : ℕ) [NeZero L] (β : ℝ) (J : ℕ) (b : ℕ → ℝ) : Prop :=
  b 0 = β ∧ ∀ j ≤ J, 0 < b j ∧ (∀ (w : ℕ) [NeZero w], 3 ≤ w → StiffnessSumValid n φ L w β j b) ∧
    ∀ (e v : Amb n) (h : IsFrame e v),
    Tendsto (fun w : ℕ => stiffnessSum h φ L (w + 3) β j b) atTop (𝓝 (b j))

theorem obsIter_congr (φ : ℝ → ℝ) (L w : ℕ) [NeZero L] [NeZero w] {j : ℕ} {b b' : ℕ → ℝ}
    (h : ∀ i < j, b i = b' i) (f : Config (Site (obsSide L w j) (obsSide L w j)) n → ℝ) :
    obsIter φ L w j b f = obsIter φ L w j b' f := by
  induction j generalizing b b' with
  | zero => rfl
  | succ j ih =>
    simp only [obsIter]
    rw [h 0 (Nat.succ_pos j)]
    exact ih (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)) _

theorem stiffnessSum_congr {e v : Amb n} (h : IsFrame e v) (φ : ℝ → ℝ) (L w : ℕ) [NeZero L] [NeZero w]
    (β : ℝ) {j : ℕ} {b b' : ℕ → ℝ} (hb : ∀ i < j, b i = b' i) :
    stiffnessSum h φ L w β j b = stiffnessSum h φ L w β j b' := by
  unfold stiffnessSum levelPotential
  simp only [obsIter_congr φ L w hb]

theorem isFrame_basis (hn : 2 ≤ n) : IsFrame (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ))
    (EuclideanSpace.single (⟨1, by omega⟩ : Fin n) (1 : ℝ)) :=
  ⟨by simp, by simp, by simp [EuclideanSpace.inner_single_left]⟩

/-- The strengths are determined by `β`, `L` and the bump on every common range of levels. -/
theorem IsStrength.unique (hn : 2 ≤ n) {φ : ℝ → ℝ} {L : ℕ} [NeZero L] {β : ℝ} {J J' : ℕ} {b b' : ℕ → ℝ}
    (hb : IsStrength n φ L β J b) (hb' : IsStrength n φ L β J' b') :
    ∀ j, j ≤ J → j ≤ J' → b j = b' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hJ hJ'
    have h1 := (hb.2 j hJ).2.2 _ _ (isFrame_basis hn)
    have h2 := (hb'.2 j hJ').2.2 _ _ (isFrame_basis hn)
    have h3 : (fun w : ℕ => stiffnessSum (isFrame_basis hn) φ L (w + 3) β j b) =
        fun w : ℕ => stiffnessSum (isFrame_basis hn) φ L (w + 3) β j b' :=
      funext fun w => stiffnessSum_congr _ φ L (w + 3) β
        fun i hi => ih i hi (hi.le.trans hJ) (hi.le.trans hJ')
    rw [h3] at h1
    exact tendsto_nhds_unique h1 h2

end SigmaModel
