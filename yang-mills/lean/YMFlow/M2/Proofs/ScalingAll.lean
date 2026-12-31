module

public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Proofs.ScalingAll.One.Part1
public import YMFlow.M2.Proofs.ScalingAll.Part3

/-!
# l.scaling (Lemma 6.10) for `m ∈ {0,1,…,∞}`

All parts enter the long step `J_{m,j}` only through l.lift (`BodyOf`): `J1_f = A_f + ∇ψ_f` with `A_f` the
Fourier inversion of the long lift.
* (i) `part1`: l.curls writes `F = 𝓕(curl ·)`; the coefficients of `J^*F` are sums of `𝓕` against the curls of
  the columns of `J`, which are `O(b^{-2j})` (l.lift (iii)); the symbol by the Bloch argument and the
  aliasing bound of the curl of the long lift (Symbols, KmAll); the norm by interpolation.
* (ii), (ii4) `part2`, `part2_4`: QuadForm (`F = k⟨,⟩`), Parseval and the aliasing formula for `J^*k`, the
  Maxwell coefficient through l.fluctuation (`J_n^*K_n = K_{n+1} - K_{n+1}²`).
* (iii) `part3` and (iv) `part4`: the M1 proof of l.scaling for `m ≤ ∞`.
-/

public section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

/-- **Lemma l.scaling.** -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.LiftAll.Stmt N ε K) → (_root_.YMFlow.M2.KmAll.Stmt N ε K) →
    (_root_.YMFlow.M2.Curls.Stmt) → (_root_.YMFlow.M2.QuadForm.Stmt N) →
    (_root_.YMFlow.Fluctuation.Stmt N ε K) → (_root_.YMFlow.Symbols.Stmt N ε K) →
    (_root_.YMFlow.Scaling.Stmt N ε K) → _root_.YMFlow.M2.ScalingAll.Stmt N ε K := by
  intro N ε K hL hKm hCu hQ hFl hSym _
  exact ⟨part1 hKm hFl hL hSym hCu, part2 hKm hFl hL hSym hQ, part2_4 hKm hFl hL hSym hQ,
    part3 hL hKm hFl, part4 hKm hFl⟩

end YMFlow.M2.Proofs.ScalingAll
