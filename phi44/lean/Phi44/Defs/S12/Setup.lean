module

public import Phi44.Defs.S12.Tuned

/-!
# The objects of the statements of Section 12 (paper, lines 3825–3872, 4012–4017, 4157, 4208–4213, 4298–4320)

* `extCoupling g gm e`: `g_i` at the extended level `e = i + 1`, with `g_{-1} = g` (line 3825).
* `ObservationChain.transferSq C J e d v φ = E[|𝒥_{i,m} v|² | φ_m = φ]` (`m = e + d - 1`), so that
  `⟨v, Q_{i,m}(φ) v⟩ = (ℓ_i/ℓ_m)² transferSq` (line 3872), computed by integrating out one level after the other from the top.
* `extEllNat`, `levelEmbed`, `weightAt`: a weight `w(x, y)` with `y` on the original torus acts on arrays at level `n` as the
  multiplication by `w(x, ℓ_n u)` (line 4014).
* `ObservationChain.spinsTo C j F = E[F | φ_j]` for a function `F` of the spins, and `spinsToField`, `spinBlockSum = B_j`,
  `spinsLawGiven`: the objects from the spins to the level `j` on the type `TorusField (side j)` (by a cast of the side
  `extSide (0 + (j + 1)) = side j`).
* `ResponseHypothesis`: Hypothesis 12.6 (`h.response`, line 4208).
* `ObservationChain.source C k j = 𝓕_j` (e.source, line 4307), `ObservationChain.gradDifference = 𝒟_{j,ᾱ}` (e.difference, line 4317).
* `farNormSq U d = ‖U‖²_{>d}` (line 4157).
-/

@[expose] public section

open MeasureTheory Complex
open scoped Matrix ComplexConjugate ENNReal

namespace Phi44

/-- `g_i` at the extended level `e = i + 1`: `g_{-1} = g` (line 3825) and `g_j = gm j`. -/
def extCoupling (g : ℝ) (gm : ℕ → ℝ) : ℕ → ℝ
  | 0 => g
  | j + 1 => gm j

/-- `‖U‖²_{>d} = ∑_{|x-y|>d} E[|U(x, y)|²]` for a tensor field with two indices (line 4157). -/
noncomputable def farNormSq {N : ℕ} [NeZero N] (μ : Measure (TorusField N))
    (U : TorusField N → TorusSite N → TorusSite N → ℂ) (d : ℝ) : ℝ≥0∞ :=
  ∑ x, ∑ y, if d < torusDist x y then ∫⁻ φ, ‖U φ x y‖ₑ ^ 2 ∂μ else 0

/-- The site `s u` of the torus of side `N` for a site `u` of the torus of side `N'` (`N = s N'`): the position on the original
torus of the site `u` at the level with `ℓ = s` (line 4014). -/
def levelEmbed {N N' : ℕ} (s : ℕ) (u : TorusSite N') : TorusSite N := fun k => ((s * (u k).val : ℕ) : ZMod N)

namespace ObservationChain

variable (C : ObservationChain)

/-- `ℓ_i` at the extended level `e = i + 1`, as a natural number. -/
def extEllNat : ℕ → ℕ
  | 0 => 1
  | e + 1 => C.b ^ e

/-- The weight `w_n(x, u) = w(x, ℓ_n u)` on arrays at the extended level `e` (line 4014). -/
def weightAt {κ : Type*} (w : κ → TorusSite (C.side 0) → ℝ) (e : ℕ) : κ → TorusSite (C.extSide e) → ℝ :=
  fun x u => w x (levelEmbed (C.extEllNat e) u)

/-- `E[|𝒥_{i,m} v|² | φ_m = φ]` for a vector `v` at the extended level `e + d` (`i = e - 1`, `m = e + d - 1`), with
`𝒥_{i,m} = 𝒥_i ⋯ 𝒥_{m-1}` (e.chain): the last link is applied first and integrated out first (Markov property). -/
noncomputable def transferSq (J : C.LinkFamily) (e : ℕ) : (d : ℕ) → e + d ≤ C.M + 1 →
    (TorusSite (C.extSide (e + d)) → ℝ) → TorusField (C.extSide (e + d)) → ℝ≥0∞
  | 0, _, v, _ => ∑ x, ‖v x‖ₑ ^ 2
  | d + 1, h, v, φ =>
      ∫⁻ ψ, transferSq J e d (by omega) (J (e + d) φ ψ *ᵥ v) ψ ∂C.stepLaw (e + d) (by omega) φ

theorem extSide_spins (j : ℕ) : C.extSide (0 + (j + 1)) = C.side j := by
  rw [Nat.zero_add]; rfl

/-- `E[F | φ_j]` for a function `F` of the spins, as a function of `φ_j` (`j ≤ M`). -/
noncomputable def spinsTo (j : ℕ) (hj : j ≤ C.M) (F : TorusField (C.side 0) → ℂ) : TorusField (C.side j) → ℂ :=
  fun φ => C.condExpUp 0 (j + 1) (by omega) F (castField (C.extSide_spins j).symm φ)

/-- `E[v | φ_j]` entry by entry for a vector field (or array) `v` of the spins. -/
noncomputable def spinsToField {κ : Type*} (j : ℕ) (hj : j ≤ C.M) (v : TorusField (C.side 0) → κ → ℂ) :
    TorusField (C.side j) → κ → ℂ :=
  fun φ x => C.spinsTo j hj (fun ψ => v ψ x) φ

/-- The law of the spins given `φ_j = φ`. -/
noncomputable def spinsLawGiven (j : ℕ) (hj : j ≤ C.M) (φ : TorusField (C.side j)) : Measure (TorusField (C.side 0)) :=
  C.stepLawUp 0 (j + 1) (by omega) (castField (C.extSide_spins j).symm φ)

/-- `B_j = B_{-1,j} = ℓ_j T^j B` from the spins to the level `j` (line 3829). -/
noncomputable def spinBlockSum (j : ℕ) (hj : j ≤ C.M) : Matrix (TorusSite (C.side j)) (TorusSite (C.side 0)) ℝ :=
  Matrix.of fun y x => C.blockSum 0 (j + 1) (by omega) (castSite (C.extSide_spins j).symm y) x

/-- The nonlinear part of the force at the level `j` (e.source, line 4307):
`𝓕_j = Π_{Y_j}^⊥(B̂_j(p) ℒ_j Y_j + ℓ_j ‖X‖⁻² E[X | φ_j])`, for the spin wave `X` of momentum `2πk/L` and the wave `Y_j` of `φ_j` with
momentum `ℓ_j p` modulo `2π`. -/
noncomputable def source (k : TorusSite (C.side 0)) (j : ℕ) (hj : j ≤ C.M) : TorusField (C.side j) → ℂ :=
  perpPart (C.extLaw (j + 1)) (wave (foldMomentum k))
    (fun φ => (blockSymbol ((C.b : ℝ) ^ j) k : ℂ) * generator (C.H j) (wave (foldMomentum k)) φ +
      (((C.b : ℝ) ^ j / (sqNorm (C.extLaw 0) (wave k)).toReal : ℝ) : ℂ) * C.spinsTo j hj (wave k) φ)

/-- The difference of the two gradients at the level `j` (e.difference, line 4317), for a function `F` of the spins with the weak
gradient `G`: `𝒟_{j,ᾱ}F = ℓ_j⁻¹ ∂_j E[F | φ_j] - ᾱ E[B_j ∂F | φ_j]`. The first gradient is the classical one (the conditional
expectation is smooth). -/
noncomputable def gradDifference (j : ℕ) (hj : j ≤ C.M) (α : ℝ) (F : TorusField (C.side 0) → ℂ)
    (G : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ) : TorusField (C.side j) → TorusSite (C.side j) → ℂ :=
  fun φ y => (((C.b : ℝ) ^ j)⁻¹ : ℂ) * classicalGrad (C.spinsTo j hj F) φ y -
    (α : ℂ) * C.spinsToField j hj (fun ψ y' => ∑ x, (C.spinBlockSum j hj y' x : ℂ) * G ψ x) φ y

end ObservationChain

/-- **Hypothesis 12.6** (`h.response`, paper lines 4208–4213): *the momentum `p`, the level `0 ≤ m ≤ M` and the numbers
`δ_0, …, δ_m ∈ (0, 1]` satisfy `g ≤ δ_0` and `δ_i ≤ b^κ δ_{i+1}` and `‖W_{ℓ_i}‖ ≤ δ_i ℓ_i` for `0 ≤ i < m`.*
The momentum is `2πk/L`; `Z` is the response family of the spin wave `X = wave k` (its characterization `IsResponseFamily` is a
hypothesis of the statements that use this one), `W_R = Z_R - α_R X`. Norms are compared squared, in `[0, ∞]`. -/
def ResponseHypothesis (C : ObservationChain) (k : TorusSite (C.side 0)) (Z : ℝ → TorusField (C.side 0) → ℂ) (κ : ℝ)
    (m : ℕ) (δ : ℕ → ℝ) : Prop :=
  m ≤ C.M ∧ (∀ i ≤ m, 0 < δ i ∧ δ i ≤ 1) ∧ C.g ≤ δ 0 ∧
    ∀ i < m, δ i ≤ (C.b : ℝ) ^ κ * δ (i + 1) ∧
      sqNorm (C.extLaw 0) (nonlinearResponse (C.extLaw 0) (wave k) (Z ((C.b : ℝ) ^ i))) ≤
        ENNReal.ofReal ((δ i * (C.b : ℝ) ^ i) ^ 2)

end Phi44
