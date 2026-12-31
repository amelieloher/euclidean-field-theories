module

public import YMFlow.M1.Proofs.GaussCompare.Terms
public import YMFlow.M1.Proofs.GaussCompare.Wnorm
public import YMFlow.Lib.Misc.Misc09

/-!
# The sums over the links (helper of GaussCompare, note:1053)

`GaussPolyAbsConv`, the bound of `E[P(X)]` and the comparison of two expectations, from the bounds of
one term (`Terms`) and the convergence of `‖P‖°_ν` (`Wnorm`).
-/

public section

namespace YMFlow.M1.GaussCompare

open MeasureTheory ProbabilityTheory YMFlow

variable {N d : ℕ}

/-- The hypotheses of the statement on one field. -/
structure One (rμ C0 : ℝ) (μ : Field ℤ (Lie N))
    (Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ) : Prop where
  r1 : 1 ≤ rμ
  c1 : 1 ≤ C0
  psd : ∀ (l : ℕ) (es : Fin l → Link ℤ), (covMatGen Γ es).PosSemidef
  hμ : ∀ e, ‖μ e‖ ≤ rμ
  hΓ : ∀ q q', |Γ q q'| ≤ C0

/-- The constant of the statement. -/
noncomputable def constC (N : ℕ) : ℝ := Lib.Misc.nn N ^ 4 * bigK * 288

theorem one_le_constC (N : ℕ) : 1 ≤ constC N := by
  have h1 := one_le_nn N
  have h2 := one_le_bigK
  unfold constC
  have : 1 ≤ Lib.Misc.nn N ^ 4 := one_le_pow₀ h1
  nlinarith

theorem gaussPolyAbsConv (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {rμ C0 : ℝ}
    {μ : Field ℤ (Lie N)} {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ}
    (O : One rμ C0 μ Γ) (hd : d ≤ 4) (P : Poly N d) (hP : P.wnorm 0 ≠ ⊤) :
    GaussPolyAbsConv P μ Γ := by
  intro l hl
  have hl4 : l ≤ 4 := by have := Finset.mem_range.1 hl; omega
  have hld : l ≤ d := by have := Finset.mem_range.1 hl; omega
  refine ⟨fun es => ⟨O.psd l es, integrable_term hM (O.psd l es) _ _⟩, ?_⟩
  have hs := (wnorm_summable P 0 hP hld).mul_left (Lib.Misc.nn N ^ l * bigK * (rμ + C0) ^ l)
  refine Summable.of_nonneg_of_le (fun es => integral_nonneg fun x => abs_nonneg _) (fun es => ?_) hs
  have := integral_abs_term_le hM (O.psd l es) hl4 (P.coef l es) (fun i => μ (es i)) O.r1 O.c1
    (fun i => O.hμ _) (fun q => (le_abs_self _).trans (O.hΓ _ _))
  simpa [mul_comm, mul_left_comm, mul_assoc] using this

theorem term_abs_le (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {rμ C0 : ℝ}
    {μ : Field ℤ (Lie N)} {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ}
    (O : One rμ C0 μ Γ) (hd : d ≤ 4) {l : ℕ} (hld : l ≤ d) (es : Fin l → Link ℤ)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) :
    |gaussTermGen Γ μ es F| ≤ constC N * (rμ + C0) ^ d * ‖F‖ := by
  have hB : 1 ≤ rμ + C0 := by linarith [O.r1, O.c1]
  have h1 := integral_abs_term_le hM (O.psd l es) (hld.trans hd) F (fun i => μ (es i)) O.r1 O.c1
    (fun i => O.hμ _) (fun q => (le_abs_self _).trans (O.hΓ _ _))
  have h2 : |gaussTermGen Γ μ es F| ≤ ∫ x, |F (fun i => μ (es i) + ∑ a, x (i, a) • lieBasis N a)|
      ∂(multivariateGaussian 0 (covMatGen Γ es)) := by
    unfold gaussTermGen
    exact abs_integral_le_integral_abs
  refine h2.trans (h1.trans ?_)
  have hn := one_le_nn N
  have hK := one_le_bigK
  have e1 : Lib.Misc.nn N ^ l ≤ Lib.Misc.nn N ^ 4 := pow_le_pow_right₀ hn (hld.trans hd)
  have e2 : (rμ + C0) ^ l ≤ (rμ + C0) ^ d := pow_le_pow_right₀ hB hld
  unfold constC
  have hF := norm_nonneg F
  calc Lib.Misc.nn N ^ l * bigK * ‖F‖ * (rμ + C0) ^ l ≤ (Lib.Misc.nn N ^ 4 * bigK) * ‖F‖ * (rμ + C0) ^ d := by
        gcongr
    _ ≤ (Lib.Misc.nn N ^ 4 * bigK * 288) * (rμ + C0) ^ d * ‖F‖ := by
        have : 0 ≤ Lib.Misc.nn N ^ 4 * bigK * ‖F‖ * (rμ + C0) ^ d := by
                   have := pow_nonneg (by linarith : (0 : ℝ) ≤ rμ + C0) d
                   positivity
        nlinarith

theorem abs_expGen_le (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {rμ C0 : ℝ}
    {μ : Field ℤ (Lie N)} {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ}
    (O : One rμ C0 μ Γ) (hd : d ≤ 4) (P : Poly N d) (hP : P.wnorm 0 ≠ ⊤) :
    |gaussPolyExpGen P μ Γ| ≤ constC N * (rμ + C0) ^ d * (P.wnorm 0).toReal := by
  have hc : 0 ≤ constC N * (rμ + C0) ^ d := by
    have := one_le_constC N
    have := pow_nonneg (by linarith [O.r1, O.c1] : (0 : ℝ) ≤ rμ + C0) d
    positivity
  rw [wnorm_toReal P 0 hP, Finset.mul_sum]
  unfold gaussPolyExpGen
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  have hld : l ≤ d := by have := Finset.mem_range.1 hl; omega
  have hs : Summable fun es : Fin l → Link ℤ => constC N * (rμ + C0) ^ d * ‖P.coef l es‖ := by
    simpa using (wnorm_summable P 0 hP hld).mul_left (constC N * (rμ + C0) ^ d)
  have := tsum_of_norm_bounded hs.hasSum (fun es => by
    rw [Real.norm_eq_abs]
    exact term_abs_le hM O hd hld es (P.coef l es))
  simpa [tsum_mul_left] using this

/-- The hypotheses of the statement on the two fields. -/
structure Hyp (rμ C0 δ κ' ν : ℝ) (μ μ' : Field ℤ (Lie N))
    (Γ Γ' : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ) : Prop where
  one : One rμ C0 μ Γ
  one' : One rμ C0 μ' Γ'
  hδ : 0 ≤ δ
  hκ : 0 ≤ κ'
  hν : 2 * κ' ≤ ν
  hμδ : ∀ e, ‖μ e - μ' e‖ ≤ δ * Real.exp (κ' * (pdist e.1 0 : ℝ))
  hΓδ : ∀ q q', |Γ q q' - Γ' q q'| ≤
    δ * Real.exp (κ' * ((pdist q.1.1 0 : ℝ) + (pdist q'.1.1 0 : ℝ)))

theorem term_diff_es (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {rμ C0 δ κ' ν : ℝ}
    {μ μ' : Field ℤ (Lie N)} {Γ Γ' : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ}
    (H : Hyp rμ C0 δ κ' ν μ μ' Γ Γ') (hd : d ≤ 4) (hd1 : 1 ≤ d) {l : ℕ} (hld : l ≤ d)
    (es : Fin l → Link ℤ) (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) :
    |gaussTermGen Γ μ es F - gaussTermGen Γ' μ' es F| ≤
      constC N * (rμ + C0) ^ (d - 1) * δ * (Real.exp (ν * tupleRadius es) * ‖F‖) := by
  have hB : 1 ≤ rμ + C0 := by linarith [H.one.r1, H.one.c1]
  have hB0 : 0 < rμ + C0 := by linarith
  set R : ℝ := (tupleRadius es : ℝ) with hR
  have hR0 : 0 ≤ R := Nat.cast_nonneg _
  have hi : ∀ i, ((pdist (es i).1 0 : ℕ) : ℝ) ≤ R := fun i => by
    rw [hR]
    exact_mod_cast Finset.le_sup (f := fun i => pdist (es i).1 0) (Finset.mem_univ i)
  set η : ℝ := δ * Real.exp (ν * R) with hη
  have hη0 : 0 ≤ η := by have := H.hδ; positivity
  have hκν : κ' ≤ ν := by linarith [H.hκ, H.hν]
  have hμe : ∀ i, δ * Real.exp (κ' * (pdist (es i).1 0 : ℝ)) ≤ η := fun i => by
    rw [hη]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) H.hδ
    calc κ' * ((pdist (es i).1 0 : ℕ) : ℝ) ≤ κ' * R := mul_le_mul_of_nonneg_left (hi i) H.hκ
      _ ≤ ν * R := mul_le_mul_of_nonneg_right hκν hR0
  have hΓe : ∀ i j : Fin l, δ * Real.exp (κ' * (((pdist (es i).1 0 : ℕ) : ℝ) +
      ((pdist (es j).1 0 : ℕ) : ℝ))) ≤ η := fun i j => by
    rw [hη]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) H.hδ
    calc κ' * (((pdist (es i).1 0 : ℕ) : ℝ) + ((pdist (es j).1 0 : ℕ) : ℝ)) ≤ κ' * (R + R) :=
          mul_le_mul_of_nonneg_left (add_le_add (hi i) (hi j)) H.hκ
      _ ≤ ν * R := by nlinarith [H.hν]
  have key := term_diff_le hM (H.one.psd l es) (H.one'.psd l es) (hld.trans hd) F
    (fun i => μ (es i)) (fun i => μ' (es i)) (η := η) H.one.r1 H.one.c1 hη0
    (fun i => H.one.hμ _) (fun i => H.one'.hμ _)
    (fun p q => ⟨H.one.hΓ _ _, H.one'.hΓ _ _⟩)
    (fun i => (H.hμδ (es i)).trans (hμe i))
    (fun p q => (H.hΓδ _ _).trans (hΓe p.1 q.1))
  unfold gaussTermGen
  have hn := one_le_nn N
  have e1 : Lib.Misc.nn N ^ l ≤ Lib.Misc.nn N ^ 4 := pow_le_pow_right₀ hn (hld.trans hd)
  have e2 : (rμ + C0) ^ l ≤ (rμ + C0) ^ d := pow_le_pow_right₀ hB hld
  have hd' : (rμ + C0) ^ d = (rμ + C0) * (rμ + C0) ^ (d - 1) := by
    rw [← pow_succ' (rμ + C0) (d - 1), Nat.sub_add_cancel hd1]
  have hF := norm_nonneg F
  have hK := one_le_bigK
  have hP1 : 0 ≤ (rμ + C0) ^ (d - 1) := pow_nonneg hB0.le _
  have hnn : 0 ≤ Lib.Misc.nn N ^ 4 := by positivity
  refine le_of_mul_le_mul_left ?_ hB0
  calc (rμ + C0) * |_| ≤ Lib.Misc.nn N ^ l * 288 * ‖F‖ * (rμ + C0) ^ l * η := key
    _ ≤ Lib.Misc.nn N ^ 4 * 288 * ‖F‖ * ((rμ + C0) * (rμ + C0) ^ (d - 1)) * η := by
        rw [← hd']
        gcongr
    _ ≤ (rμ + C0) * (constC N * (rμ + C0) ^ (d - 1) * δ * (Real.exp (ν * R) * ‖F‖)) := by
        unfold constC
        rw [hη]
        have : 0 ≤ Lib.Misc.nn N ^ 4 * 288 * ‖F‖ * ((rμ + C0) * (rμ + C0) ^ (d - 1)) * (δ * Real.exp (ν * R)) := by
          have := H.hδ
          positivity
        nlinarith [mul_nonneg this (by linarith : (0 : ℝ) ≤ bigK - 1)]

theorem abs_diff_le (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {rμ C0 δ κ' ν : ℝ}
    {μ μ' : Field ℤ (Lie N)} {Γ Γ' : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ}
    (H : Hyp rμ C0 δ κ' ν μ μ' Γ Γ') (hd : d ≤ 4) (hd1 : 1 ≤ d) (P : Poly N d)
    (hP : P.wnorm ν ≠ ⊤) :
    |gaussPolyExpGen P μ Γ - gaussPolyExpGen P μ' Γ'| ≤
      constC N * (rμ + C0) ^ (d - 1) * δ * (P.wnorm ν).toReal := by
  have hν0 : 0 ≤ ν := by linarith [H.hκ, H.hν]
  have hP0 := wnorm_zero_ne_top P hν0 hP
  rw [wnorm_toReal P ν hP, Finset.mul_sum]
  unfold gaussPolyExpGen
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  have hld : l ≤ d := by have := Finset.mem_range.1 hl; omega
  have hc : 0 ≤ constC N * (rμ + C0) ^ (d - 1) * δ := by
    have := one_le_constC N
    have := pow_nonneg (by linarith [H.one.r1, H.one.c1] : (0 : ℝ) ≤ rμ + C0) (d - 1)
    have := H.hδ
    positivity
  have hs : Summable fun es : Fin l → Link ℤ =>
      constC N * (rμ + C0) ^ (d - 1) * δ * (Real.exp (ν * tupleRadius es) * ‖P.coef l es‖) :=
    (wnorm_summable P ν hP hld).mul_left _
  have hT : Summable fun es : Fin l → Link ℤ => gaussTermGen Γ μ es (P.coef l es) :=
    Summable.of_norm_bounded (wnorm_summable P 0 hP0 hld |>.mul_left (constC N * (rμ + C0) ^ d))
      fun es => by
        rw [Real.norm_eq_abs]
        simpa using term_abs_le hM H.one hd hld es (P.coef l es)
  have hT' : Summable fun es : Fin l → Link ℤ => gaussTermGen Γ' μ' es (P.coef l es) :=
    Summable.of_norm_bounded (wnorm_summable P 0 hP0 hld |>.mul_left (constC N * (rμ + C0) ^ d))
      fun es => by
        rw [Real.norm_eq_abs]
        simpa using term_abs_le hM H.one' hd hld es (P.coef l es)
  rw [← Summable.tsum_sub hT hT']
  have := tsum_of_norm_bounded hs.hasSum (fun es => by
    rw [Real.norm_eq_abs]
    exact term_diff_es hM H hd hd1 hld es (P.coef l es))
  simpa [tsum_mul_left] using this

end YMFlow.M1.GaussCompare
