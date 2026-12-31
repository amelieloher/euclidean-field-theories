module

public import YMFlow.M2.Proofs.FixedField.P3.RegW
public import YMFlow.M2.Proofs.FixedField.P3.RegL
public import YMFlow.M2.Proofs.FixedField.P3.Density
public import YMFlow.M2.Proofs.FixedField.P1.Lcoeff
public import YMFlow.Lib.Series.Series02

/-!
# l.fixedfield (i), helper: decay of `𝔣^ℓ = D²ℓ(0)`

`|D²ℓ(0)[e₁,e₂]| ≤ C e^{-c₁/2 (|e₁| + |e₂|)}` from the bound of order two of `log 𝒞` (x.critcoeff), the
entries of `ℓ` being anchored at the coarse cell `0`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P3

open YMFlow YMFlow.M2

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {r ρ c₁ C₁ : ℝ}
  {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}

theorem exp_ptDiam_le (hc₁ : 0 ≤ c₁) (es : Fin 2 → Link ℤ) :
    Real.exp (-(c₁ * (ptDiam (Fin.append ![(0 : Pt ℤ), 0] fun i => (es i).1) : ℝ))) ≤
      Real.exp (-(c₁ / 2 * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0))) := by
  have h0 := YMFlow.Lib.Series.pdist_le_ptDiam_append ![(0 : Pt ℤ), 0] (fun i => (es i).1) 0 0
  have h1 := YMFlow.Lib.Series.pdist_le_ptDiam_append ![(0 : Pt ℤ), 0] (fun i => (es i).1) 0 1
  simp only [Matrix.cons_val_zero] at h0 h1
  rw [P2.pdist_zero_left] at h0 h1
  have h0' : (pdist (es 0).1 0 : ℝ) ≤ ptDiam (Fin.append ![(0 : Pt ℤ), 0] fun i => (es i).1) := by
    exact_mod_cast h0
  have h1' : (pdist (es 1).1 0 : ℝ) ≤ ptDiam (Fin.append ![(0 : Pt ℤ), 0] fun i => (es i).1) := by
    exact_mod_cast h1
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  nlinarith

theorem abs_dLst_zero_le (hρ : 0 < ρ) (hc₁ : 0 ≤ c₁) (hBZ : CritCoeff.BoundZ K W0 r ρ 2 c₁ C₁)
    (hfam : IsCritFamZ K W0 r ρ Ustar Cst Lst) (FI : S2.FreeIx K.b N) (a : FreeIdx K.b N)
    (es : Fin 2 → Link ℤ) (Ys : Fin 2 → Lie N) :
    |dirDeriv (coarseChart (fun V => Lst V (FI.e (0, a)) (FI.e (0, a))) 1) 0 es Ys| ≤
      max C₁ 0 * Real.exp (-(c₁ / 2 * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0))) * ∏ i, ‖Ys i‖ := by
  have h := ((hBZ Ustar Cst Lst hfam 1 (YMFlow.Lib.Taylor.abs_one_lt K hρ)).2 (FI.e (0, a))
    (FI.e (0, a))).2.2.2 es Ys
  rw [FI.cell 0 a] at h
  refine h.trans ?_
  have hP : 0 ≤ ∏ i, ‖Ys i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  refine mul_le_mul_of_nonneg_right ?_ hP
  exact mul_le_mul (le_max_left _ _) (exp_ptDiam_le hc₁ es) (Real.exp_pos _).le (le_max_right _ _)

/-- **The decay of `𝔣^ℓ`.** -/
theorem norm_Fell_le (hρ : 0 < ρ) (hc₁ : 0 ≤ c₁)
    (hBZ : ∀ n : ℕ, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ CritCoeff.BoundZ K W0 r ρ n c₁ C₁)
    (hBZ2 : CritCoeff.BoundZ K W0 r ρ 2 c₁ C₁)
    (hfam : IsCritFamZ K W0 r ρ Ustar Cst Lst) (FI : S2.FreeIx K.b N) (es : Fin 2 → Link ℤ) :
    ‖P1.ddForm (coarseChart (P1.ellF FI Lst) 1) 2 es‖ ≤
      (Fintype.card (FreeIdx K.b N) * max C₁ 0) *
        Real.exp (-(c₁ / 2 * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0))) := by
  set E := Real.exp (-(c₁ / 2 * ((pdist (es 0).1 0 : ℝ) + pdist (es 1).1 0))) with hE
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun Ys => ?_
  rw [P1.ddForm_apply (P1.smooth_ellB hρ hBZ hfam FI 2), P1.dirDeriv_ellB hρ hBZ hfam FI, Real.norm_eq_abs,
    abs_mul]
  have hP : 0 ≤ ∏ i, ‖Ys i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hs : |∑ a : FreeIdx K.b N, dirDeriv (coarseChart (fun V => Lst V (FI.e (0, a)) (FI.e (0, a))) 1) 0 es Ys| ≤
      ∑ _a : FreeIdx K.b N, max C₁ 0 * E * ∏ i, ‖Ys i‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun a _ => abs_dLst_zero_le hρ hc₁ hBZ2 hfam FI a es Ys)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hh : |(-(1 / 2) : ℝ)| ≤ 1 := by norm_num [abs_of_neg]
  have h0 : 0 ≤ (Fintype.card (FreeIdx K.b N) : ℝ) * (max C₁ 0 * E * ∏ i, ‖Ys i‖) := by positivity
  calc |(-(1 / 2) : ℝ)| * |∑ a : FreeIdx K.b N, dirDeriv (coarseChart (fun V => Lst V (FI.e (0, a))
          (FI.e (0, a))) 1) 0 es Ys| ≤ 1 * ((Fintype.card (FreeIdx K.b N) : ℝ) * (max C₁ 0 * E * ∏ i, ‖Ys i‖)) :=
        mul_le_mul hh hs (abs_nonneg _) zero_le_one
    _ = _ := by ring

end YMFlow.M2.Proofs.FixedField.P3
