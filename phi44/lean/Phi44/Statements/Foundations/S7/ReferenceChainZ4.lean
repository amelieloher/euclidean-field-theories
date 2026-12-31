module

public import Phi44.Defs.S7.ReferenceZ4
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Background: the chain identities on `ℤ⁴` (paper lines 608–611, 790, 2128–2134, 2164–2170)

On the torus, `J_{i,m+1} = J_{i,m} J_m` and `e.reverse` are matrix algebra (`ReferenceChain.Stmt`,
`ReferenceChain.compose.Stmt`). On `ℤ⁴` the kernels of `Defs/ReferenceZ4` are Fourier integrals, also at mass zero, and the
identities between their contractions are a separate statement, used in Step 1 of the proof of Proposition 8.12 (line 2130:
"we write `J_{0,m+1} = J_{0,m}J_m`"; `𝒞_{m+1} = J_{0,m}(C_m - Γ_m)J_{0,m}*`, the long line `C_m - Γ_m`) and in Step 5 at mass
zero on `ℤ⁴` (line 2170).

Masses as in Section 8 (line 1659) and in `StepKernels.onZ4.Stmt` (`S8a/Statements/StepKernels`): the chain has the mass
`t ∈ [0, b⁻²]` at level `m` and `b²t ∈ [0, 1]` at level `m + 1`. `ReferenceKernels.massDerivative.Stmt`,
`ReferenceTotals.onZ4.Stmt` and `StepKernels.onZ4.Stmt` (`S8a`) state other facts on `ℤ⁴` (derivatives, totals, the
identity `D^{(1)}_m = J_{0,m}Γ_mJ_{0,m}*` for the level-zero kernels `𝒞_k`); this file states the two identities of the kernels
at levels `m` and `m + 1` themselves.
-/

@[expose] public section

namespace Phi44

/-- **Background** (paper lines 608–611: "`J_{i,m} = J_i ⋯ J_{m-1}` … (e.reverse) `C_m(ν, t) = Γ_m + J_m C_{m+1}(ν, b²t) J_m*`";
line 790: the chain on `ℤ⁴` as the limit `L → ∞`, and at `t = 0` as the limit `t → 0`; used at lines 2128–2134 and 2170 in the
proof of Proposition 8.12). Not a numbered statement.

For odd `b ≥ 3`, `ν ∈ [1/2, 2]`, every level `m` and the mass `t ∈ [0, b⁻²]` at level `m` (`b²t` at level `m + 1`), on `ℤ⁴`:
* the symbols at both levels are integrable (`ReferenceZ4Integrable`);
* (composition) for `i ≤ m`, `J_{i,m+1}(x, y) = ∑_z J_{i,m}(x, z) J_m(z, y)`, a convergent sum (`HasSum`; in `ℝ` an unconditional
  sum is absolutely convergent);
* (`e.reverse`) `∑_{z, z'} J_m(x, z) C_{m+1}(z, z') J_m(y, z') = C_m(x, y) - Γ_m(x, y)`, a convergent sum over pairs.
The convolutions `C_m`, `C_{m+1}` are evaluated at a difference of sites, `C(x, y) = refCovKernelZ4 (x - y)`, as in
`ReferenceZ4.limit.Stmt`.

Form: a reparametrisation by `t ↦ b²t` of the form in which the mass `t ∈ [0, 1]`
is at level `m + 1` and `t/b²` at level `m`; here, as in `StepKernels.onZ4.Stmt` and line 1659, `t` is the mass at level `m`. The
two forms are equivalent (`b²t/b² = t`). Proof: for `t > 0`, pass the identities of the torus to the limit `L → ∞` with the
periodisations of `ReferenceZ4.limit.Stmt`, the exponential decay of the links (`e.profile`, `e.refgamma`) dominating the sums and
the long line being bounded (`e.refcov`); then `t → 0+` with the same bounds, uniform in `t`. Alternatively, multiply the
symbols: `condMeanSymbol` and `linkSymbol` compose to `condMeanSymbol` at `m + 1`, and Woodbury gives `e.reverse` away from the
single pole `q = 0` at `t = 0`. -/
def ReferenceChain.onZ4.Stmt : Prop :=
  ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∀ m : ℕ, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
    ∀ t ∈ Set.Icc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹,
      ReferenceZ4Integrable b m ν t ∧ ReferenceZ4Integrable b (m + 1) ν ((b : ℝ) ^ 2 * t) ∧
      -- `J_{i,m+1} = J_{i,m} J_m`
      (∀ i ≤ m, ∀ x y : Site,
        HasSum (fun z : Site => condMeanZ4 b i m ν t x z * refJZ4 b m ν t z y)
          (condMeanZ4 b i (m + 1) ν ((b : ℝ) ^ 2 * t) x y)) ∧
      -- e.reverse: `J_m C_{m+1} J_m* = C_m - Γ_m`
      ∀ x y : Site,
        HasSum (fun z : Site × Site =>
          refJZ4 b m ν t x z.1 * refCovKernelZ4 b (m + 1) ν ((b : ℝ) ^ 2 * t) (z.1 - z.2) * refJZ4 b m ν t y z.2)
          (refCovKernelZ4 b m ν t (x - y) - refGammaZ4 b m ν t x y)

end Phi44
