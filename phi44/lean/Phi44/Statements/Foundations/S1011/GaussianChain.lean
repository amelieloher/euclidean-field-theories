module

public import Phi44.Defs.S1011.Chains

/-!
# Background: the Gaussian chain is a chain (paper, lines 592, 1665, 3439)

The proof of Lemma 11.3 (`l.gauss`, line 3562) applies Lemma 11.1 with `𝖡` the Gaussian chain at a stiffness `ν` with the
scheduled masses `t_i = θ b^{2(i-M)}`, in which `φ_i` has the covariance `C_i(ν, t_i)` (line 3439: "Examples are the tuned
tori, and the Gaussian chain at stiffness `ν` … with the mass `t_i` at every level `i`"). `TwoChains.Stmt` takes its chains
through `IsChain`; this file states that the energies `½⟨φ, C_i(ν, t_i)⁻¹φ⟩` form one.
-/

@[expose] public section

open scoped Matrix

namespace Phi44

/-- **Background (the Gaussian chain is a chain)** (paper lines 592, 1665, 3439; used in the proof of Lemma 11.3, line 3562,
and wherever Lemma 11.1 is applied to the Gaussian chain, lines 3564, 3722). For odd `b`, a positive side ratio `Q`, a depth
`M`, levels `k ≤ n ≤ M`, a stiffness `ν > 0` and `θ > 0`, the energies `H_i(φ) = ½⟨φ, C_i(ν, t_i)⁻¹φ⟩` on the level `i` of
the torus of depth `M` (side `levelSide Q b M i`), with the scheduled mass `t_i = schedAt b M θ i = θ b^{2(i-M)}`, form a
chain on the levels `k ≤ i ≤ n` (`IsChain`): each `e^{-H_i}` has a finite positive normaliser, each step is in the domain
of `rgStep`, and `rgStep` of `H_i` is `H_{i+1}` up to an additive constant.

Proof: `C_i(ν, t_i)` is positive definite (`ReferenceMatrices.posDef.Stmt`, `ν, t_i > 0`), so the normalised `e^{-H_i}` is a
Gaussian density (`GibbsLaw.quadratic.Stmt`) and every slice of `e.Rmap` is at most `e^{-H_i}`; the Gaussian integral
`∫ e^{-½⟨φ, C⁻¹φ⟩ - ½|Tφ - φ'|²} dφ ∝ e^{-½⟨φ', (TCT* + I)⁻¹φ'⟩}`, and `T C_i(ν, t_i) T* + I = C_{i+1}(ν, b²t_i)`
(first conjunct of `ReferenceChain.Stmt`, `b` odd) with `b²t_i = t_{i+1}`; the step moves `H_i` to the side
`b · levelSide Q b M (i + 1)` (`toStep`), on which `refCov b i` is the same matrix. Not a numbered statement.

Form. The constant of `IsChain.step` is any real (the paper's "up to an additive constant", line 3437). The hypotheses
`ν > 0`, `θ > 0` are weaker than the paper's `ν ∈ [1/2, 2]` (line 592) and the uses (`ν = ν_j ∈ [3/4, 5/4]`, `θ` of the
setup). The marginal law `gibbsLaw (H k)` is the Gaussian `refLaw b k N ν t_k` by `GibbsLaw.quadratic.Stmt` (with `g = 0`,
`A = C_k⁻¹`). -/
def GaussianChainIsChain.Stmt : Prop :=
  ∀ (b : ℕ) [NeZero b], Odd b → ∀ (Q : ℕ) [NeZero Q] (M k n : ℕ), k ≤ n → n ≤ M →
    ∀ ν θ : ℝ, 0 < ν → 0 < θ →
      IsChain b Q M k n fun i φ =>
        1 / 2 * (φ ⬝ᵥ ((refCov b i (levelSide Q b M i) ν (schedAt b M θ i))⁻¹ *ᵥ φ))

end Phi44
