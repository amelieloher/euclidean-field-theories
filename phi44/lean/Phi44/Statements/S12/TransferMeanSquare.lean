module

public import Phi44.Defs.S12.Setup
public import Phi44.Defs.S9.TunedFlow
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Lemma 12.2 (`l.metric`, paper line 3917): the mean square of the transfer
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal Matrix

namespace Phi44

/-- **Lemma 12.2** (`l.metric`, paper lines 3916–3923, proof 3853–3936).

Paper: *For `0 ≤ m ≤ M`, `-1 ≤ i ≤ m`, every field `φ` at level `m` and every vector `v` on the torus at level `m`,
(e.metric) `⟨v, Q_{i,m}(φ) v⟩ ≤ |v|² + C |v| ⟨v, (H_m''(φ) + C g_i) v⟩^{1/2}`,
where `Q_{i,m}(φ) = (ℓ_i²/ℓ_m²) E[𝒥_{i,m}^* 𝒥_{i,m} | φ_m = φ]` (line 3872) and `𝒥_{i,m} = 𝒥_i ⋯ 𝒥_{m-1}` (e.chain).*

Setting: the tuned torus of depth `M` of `T : TunedFlow D g` (`depthChain` at the tuned mass `T.lam M`; see
`ResponseComparison.Stmt`); `J` is the family of links `𝒥_{-1}, 𝒥_0, …, 𝒥_{M-1}` (`IsLinkFamily`; it exists, and its values at the
extended levels `e ≤ M` are unique, by `SpinLink.ExistsUnique.Stmt` (with `64 + λ_M > 0`) and `TransferMatrix.ExistsUnique.Stmt` of
Section 7; the values at `e > M` are unconstrained and never read). `g_i = extCoupling g (T.coup M) (i + 1)` with `g_{-1} = g` and
`g_j = T.coup M j` the coupling of the tuned torus.

Indices: extended levels `e = i + 1` and `e + (d + 1) = m + 1`, i.e. `m = e + d`; this covers `-1 ≤ i < m ≤ M`. The case `i = m`,
where `Q_{m,m} = 1`, is trivial and omitted.

`⟨v, Q_{i,m}(φ) v⟩` is `(ℓ_i/ℓ_m)² transferSq J e (d + 1) v φ`, with `transferSq = E[|𝒥_{i,m} v|² | φ_m = φ]` computed by integrating
out the levels from the top (Markov property).

Order of the constants: the rate `ϱ''` is absolute and internal to the proof; the setup as in
`ResponseComparison.Stmt`; `C₁` of the proof is chosen after `b`, inside the proof; then `C`, then `g`. One `C` serves both places
of the paper's bound (the right side increases with each of them).

Form of the Lean statement: `v` is real; the inequality is in `[0, ∞]`. The bracket `qv = ⟨v, (H_m''(φ) + C g_i) v⟩` under the
root is asserted nonnegative for the returned `C` (first conjunct: `Real.sqrt` of a negative
number is `0`, so without it the root would not be the paper's at the witness). It holds for `C` large: (S1) gives
`H_m'' ≥ -C₀ g_m` and the tuning `g_m ≤ C₁ g_i` (proof of the lemma, Step 1, line 3928), so `C ≥ C₀ C₁` suffices, and enlarging `C` keeps
the inequality (its right side increases with `C`). The uses at lines 4064–4066 (Cauchy–Schwarz) and the complex test vectors of
lines 3853, 4052 (`v = u + iw`, the two real estimates added) read the root of `qv` at this `C`. The conditional
laws are probability measures at every field (`ChainDomination.Stmt`). For `i ≥ 0` the paper identifies `Q_{i,m}` with the form of
(e.transport) (line 3873; `IsTransportedForm`), which Step 7 of the proof uses through `p.shift`; this identification
is a lemma of the proof. -/
def TransferMeanSquare.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g, ∀ M : ℕ, 1 ≤ M →
    let Ch := depthChain D.b D.Q M (T.lam M) g
    ∀ J : Ch.LinkFamily, Ch.IsLinkFamily J →
    ∀ (e d : ℕ) (h : e + (d + 1) ≤ M + 1) (φ : TorusField (levelSide D.Q D.b M (e + d)))
      (v : TorusSite (levelSide D.Q D.b M (e + d)) → ℝ),
      let nv := ∑ x, v x ^ 2
      let qv := v ⬝ᵥ (hessian (flowEnergy D.b D.Q M (T.lam M) g (e + d)) φ *ᵥ v) +
        C * extCoupling g (T.coup M) e * nv
      0 ≤ qv ∧
        ENNReal.ofReal ((Ch.extEll e / Ch.extEll (e + (d + 1))) ^ 2) * Ch.transferSq J e (d + 1) h v φ ≤
          ENNReal.ofReal (nv + C * Real.sqrt nv * Real.sqrt qv)

end Phi44
