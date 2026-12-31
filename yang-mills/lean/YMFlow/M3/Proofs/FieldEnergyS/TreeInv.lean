module

public import YMFlow.M3.Proofs.FieldEnergyS.HessT
public import YMFlow.M3.Proofs.FieldEnergyS.KerFL
public import YMFlow.Paper.Defs.AppBGraph

/-!
# l.fieldenergy, stage A5: `hessCoefT`, `treeInvCoef` and the clauses 5, 6 of `F2AbsConvS`

`|[tⁿ] D²Φ(e, e')(Y, Y')| ≤ C ‖Y‖ ‖Y'‖ (1 + |e|)^{2n+4} e^{-c/2 |e - e'|}` (`abs_tc_hess_le`), so `hessCoefT n` is a kernel
of polynomial growth and exponential decay (`hessCoefT_PD`); so is `G0` (`IsTreeInv0`), and by induction every
`treeInvCoef n` (`treeInvCoef_PD`). The sums of the recursion converge absolutely (`clause5_gen`, `clause6_gen`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter Set

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

section Tree

variable (K : Construction N ε) (W0 : LocalAction N c Cj) (X : Lie N)

/-- **The coefficients of the second derivative.** -/
theorem abs_tc_hess_le (hX : ‖X‖ = 1) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (e e' : Link ℤ) (Y Y' : Lie N),
    |taylorCoeff n (fun t => dirDeriv (fun A => PhiDiffZ K W0 (magField X t) (magTilde K.b X t)
      (expMul A (magTilde K.b X t))) 0 ![e, e'] ![Y, Y'])| ≤
      C * (‖Y‖ * ‖Y'‖) * (1 + (pdist e.1 0 : ℝ)) ^ (2 * n + 4) * Real.exp (-(c / 2 * pdist e.1 e'.1)) := by
  obtain ⟨C1, hC1, h1⟩ := tc_actionHess_le K X hX W0 n
  have hc : 0 < c := W0.c_pos
  have hρ0 := CρT_nonneg (c := c) K X n
  refine ⟨C1 + CρT (c := c) K X n, add_nonneg hC1 hρ0, fun e e' Y Y' => ?_⟩
  rw [tc_hess_eq K W0 X hX e e' Y Y' n]
  refine (abs_add_le _ _).trans ?_
  have hA := h1 e e' Y Y'
  have hB := abs_tc_rho_sum_le K X hc hX e e' Y Y' n
  have hd : (1 : ℝ) ≤ 1 + (pdist e.1 0 : ℝ) := by
    have : (0 : ℝ) ≤ pdist e.1 0 := Nat.cast_nonneg _
    linarith
  have hpow : (1 + (pdist e.1 0 : ℝ)) ^ n ≤ (1 + (pdist e.1 0 : ℝ)) ^ (2 * n + 4) :=
    pow_le_pow_right₀ hd (by omega)
  have hY : 0 ≤ ‖Y‖ * ‖Y'‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hE : 0 ≤ Real.exp (-(c / 2 * pdist e.1 e'.1)) := (Real.exp_pos _).le
  have hA' : C1 * (‖Y‖ * ‖Y'‖) * (1 + (pdist e.1 0 : ℝ)) ^ n * Real.exp (-(c / 2 * pdist e.1 e'.1)) ≤
      C1 * (‖Y‖ * ‖Y'‖) * (1 + (pdist e.1 0 : ℝ)) ^ (2 * n + 4) * Real.exp (-(c / 2 * pdist e.1 e'.1)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (mul_nonneg hC1 hY)) hE
  calc _ ≤ C1 * (‖Y‖ * ‖Y'‖) * (1 + (pdist e.1 0 : ℝ)) ^ (2 * n + 4) * Real.exp (-(c / 2 * pdist e.1 e'.1)) +
        CρT (c := c) K X n * (‖Y‖ * ‖Y'‖) * (1 + (pdist e.1 0 : ℝ)) ^ (2 * n + 4) *
          Real.exp (-(c / 2 * pdist e.1 e'.1)) := add_le_add (hA.trans hA') hB
    _ = _ := by ring

/-- **`hessCoefT n`** has polynomial growth and exponential decay. -/
theorem hessCoefT_PD (hX : ‖X‖ = 1) (n : ℕ) : PD (hessCoefT K W0 X n) := by
  obtain ⟨C, hC, h⟩ := abs_tc_hess_le K W0 X hX n
  refine PD.of_le hC (half_pos W0.c_pos) (M := 2 * n + 4) fun p p' => ?_
  have h1 := h p.1.1 p'.1.1 (lieBasis N p.1.2) (lieBasis N p'.1.2)
  rw [Lib.SUChart.norm_lieBasis, Lib.SUChart.norm_lieBasis, mul_one, mul_one] at h1
  exact h1

/-- **`G0`** has exponential decay. -/
theorem G0_PD {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} (hG0 : IsTreeInv0 K W0 X G0) : PD G0 := by
  obtain ⟨⟨c₀, C₀, hc₀, hb⟩, -⟩ := hG0
  refine PD.of_le (le_max_right C₀ 0) hc₀ (M := 0) fun p p' => ?_
  have h1 := hb p p'
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  refine h1.trans ?_
  rw [pow_zero, mul_one]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

theorem treeInvCoef_zero (G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ) : treeInvCoef K W0 X G0 0 = G0 := by
  rw [treeInvCoef]

theorem treeInvCoef_succ (G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ) (n : ℕ) :
    treeInvCoef K W0 X G0 (n + 1) = fun p p'' => -∑' p' : FreeLinkZ K.b N, G0 p p' * ∑ k : Fin (n + 1),
      ∑' p''' : FreeLinkZ K.b N, hessCoefT K W0 X ((k : ℕ) + 1) p' p''' * treeInvCoef K W0 X G0 (n - k) p''' p'' := by
  rw [treeInvCoef]

variable {K W0 X}

/-- **`treeInvCoef n`** has polynomial growth and exponential decay. -/
theorem treeInvCoef_PD (hX : ‖X‖ = 1) {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} (hG0 : IsTreeInv0 K W0 X G0)
    (n : ℕ) : PD (treeInvCoef K W0 X G0 n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [treeInvCoef_zero]; exact G0_PD K W0 X hG0
    | succ n =>
      rw [treeInvCoef_succ]
      have hS : PD fun p' p'' : FreeLinkZ K.b N => ∑ k : Fin (n + 1),
          ∑' p''' : FreeLinkZ K.b N, hessCoefT K W0 X ((k : ℕ) + 1) p' p''' * treeInvCoef K W0 X G0 (n - k) p''' p'' :=
        PD.sum Finset.univ fun k _ =>
          ((hessCoefT_PD K W0 X hX ((k : ℕ) + 1)).conv (ih (n - k) (by omega))).2
      exact ((G0_PD K W0 X hG0).conv hS).2.neg

/-- **Clause 5 of `F2AbsConvS`.** -/
theorem clause5_gen (hX : ‖X‖ = 1) {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} (hG0 : IsTreeInv0 K W0 X G0)
    (n k : ℕ) (p' p'' : FreeLinkZ K.b N) :
    Summable fun p''' : FreeLinkZ K.b N =>
      |hessCoefT K W0 X (k + 1) p' p''' * treeInvCoef K W0 X G0 (n - k) p''' p''| :=
  ((hessCoefT_PD K W0 X hX (k + 1)).conv (treeInvCoef_PD hX hG0 (n - k))).1 p' p''

/-- **Clause 6 of `F2AbsConvS`.** -/
theorem clause6_gen (hX : ‖X‖ = 1) {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} (hG0 : IsTreeInv0 K W0 X G0)
    (n : ℕ) (p p'' : FreeLinkZ K.b N) :
    Summable fun p' : FreeLinkZ K.b N =>
      |G0 p p' * ∑ k : Fin (n + 1), ∑' p''' : FreeLinkZ K.b N,
        hessCoefT K W0 X ((k : ℕ) + 1) p' p''' * treeInvCoef K W0 X G0 (n - k) p''' p''| := by
  have hS : PD fun p' p'' : FreeLinkZ K.b N => ∑ k : Fin (n + 1),
      ∑' p''' : FreeLinkZ K.b N, hessCoefT K W0 X ((k : ℕ) + 1) p' p''' * treeInvCoef K W0 X G0 (n - k) p''' p'' :=
    PD.sum Finset.univ fun k _ => ((hessCoefT_PD K W0 X hX ((k : ℕ) + 1)).conv (treeInvCoef_PD hX hG0 (n - k))).2
  exact ((G0_PD K W0 X hG0).conv hS).1 p p''

end Tree

end YMFlow.M3.Proofs.FieldEnergyS
