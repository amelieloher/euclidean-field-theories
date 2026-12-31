module

public import YMFlow.M1.Statements.FlowBounds
public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Proofs.Tail.Final

/-!
# Proof of Statement 5.4 (s:tail, note:1136-1145)

`c = c_K/2`, `n₀ = 3R₀ + 10`, `d = b^{n₀} = 2h₀ + 1`.
* Step 1 (`FlowMoment`): `E_{μ_m}[exp(c_K/2 β_m Σ_q ψ(|U(q)|))] ≤ exp(C₁ |Λ_m| log β_m)`. The note bounds the
  normalisation by the second derivative of `H_m`; here the denominator is bounded by pairing `U` with
  `U⁻¹` on a small ball (`Pair`, `Wsum`), so that the first-order terms cancel term by term.
* Steps 2-3 (`n - m ≥ n₀`, `Chess`, `ChessBound`): the chessboard estimate on `Λ_0` with blocks of side
  `b^m d` for `E[G(U_m) | U_0]`, using locality, symmetry and independence given `U_0` (Statements 5.1,
  2.14) and Statements 5.2, 5.3; then Markov's inequality.
* Step 4 (`n - m < n₀`): `β_m`, `τ_m` bounded and `|U(p)| ≤ 2`.
-/

public section

namespace YMFlow.M1.Tail

open YMFlow

theorem d_odd {N : ℕ} {ε : ℝ} (K : Construction N ε) (n₀ : ℕ) :
    K.b ^ n₀ = 2 * (K.b ^ n₀ / 2) + 1 := by
  have h : (K.b ^ n₀) % 2 = 1 := Nat.odd_iff.1 (K.b_odd.pow)
  omega

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧
      _root_.YMFlow.Facts.Haar.ChartStmt N) →
    (_root_.YMFlow.Facts.SU.Stmt N) → (_root_.YMFlow.Weak.Stmt N ε K) →
    (_root_.YMFlow.Base.Stmt N ε K) → (_root_.YMFlow.Side.Stmt N ε K) →
    (_root_.YMFlow.Joint.Stmt N ε K) → (_root_.YMFlow.DerivNorm.Stmt N) →
    (_root_.YMFlow.Realise.Stmt N ε K) → (_root_.YMFlow.SiteRP.Stmt N) →
    (_root_.YMFlow.Chessboard.Stmt N) → _root_.YMFlow.Tail.Stmt N ε K := by
  intro N ε K hHaar hSU _ _ hSide hJ _ hR hS hC
  obtain ⟨C₁, -, hmom⟩ := flow_moment hHaar.1 hSU hJ
  set n₀ := 3 * K.R₀ + 10
  set h₀ := K.b ^ n₀ / 2
  have hd : K.b ^ n₀ = 2 * h₀ + 1 := d_odd K n₀
  have hn₀ : n₀ < K.b ^ n₀ := Nat.lt_pow_self (by have := K.three_le_b; omega)
  have hh : 3 * K.R₀ + 9 ≤ 2 * h₀ := by omega
  refine ⟨K.c / 2, max (C₁ * ((2 * h₀ + 1 : ℕ) : ℝ) ^ 4)
    (2 * (K.c / 2) * bigA K n₀ * (K.C * Real.exp (bigA K n₀ ^ 2))), by linarith [K.c_pos],
    fun F m hm => ?_⟩
  by_cases hcase : m + n₀ ≤ F.n
  · obtain ⟨M, hM, hside⟩ := side_split F hcase
    rw [hd] at hside
    exact large_case F hJ hR hS hC hm (hmom F m hm) hM hside hh (le_max_left _ _)
  · exact small_case F hSide hJ hm (by omega) (le_max_right _ _)

end YMFlow.M1.Tail
