module

public import SigmaModel.Proofs.Bg.Oper.Heat.FormBounds
public import SigmaModel.Proofs.FormCalc.Response.Graph

/-!
# Spectral pairing estimates
The Hilbert space estimates in L6053–L6068.
-/

public section

open scoped NNReal InnerProductSpace Topology
open Filter RCLike

namespace SigmaModel.ScreenDecrease

open Bg Spectrum HeatCalculus FormCalc

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {G : Submodule ℂ (WithLp 2 (E × F))} [G.HasOrthogonalProjection]
  {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}

/-- The norm of a real multiplier is obtained by squaring its symbol. -/
theorem multiplier_norm_sq (hP : IsCalculus P) {q : ℝ≥0 → ℝ}
    (hq : IsSymbol (fun r => (q r : ℂ))) (u : E) :
    ‖P (fun r => (q r : ℂ)) u‖ ^ 2 =
      (⟪u, P (fun r => (q r ^ 2 : ℝ)) u⟫_ℂ).re := by
  rw [← RCLike.re_to_complex, ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← ContinuousLinearMap.adjoint_inner_right, realSymbolAdjoint hP hq,
    ← mul_apply_eq_comp, ← hP.mul _ _ hq hq]
  simp only [pow_two, Complex.ofReal_mul]

omit [CompleteSpace F] in
/-- A resolvent-dominated multiplier maps the inverse form norm to the Hilbert norm. -/
theorem multiplier_le (hP : IsFormCalculus G P) {q : ℝ≥0 → ℝ}
    (hq : IsSymbol (fun r => (q r : ℂ))) {C : ℝ}
    (hle : ∀ r, q r ^ 2 ≤ C * (1 + (r : ℝ))⁻¹) (u : E) :
    ‖P (fun r => (q r : ℂ)) u‖ ^ 2 ≤ C * ‖minPair G u‖ ^ 2 := by
  obtain ⟨v, ⟨hv, he⟩, hu⟩ := hP.resolvent 1 zero_lt_one u
  have hv' : minPair G u = v := by
    apply FormCalc.Response.minPair_unique G u v hv.1
    intro w hw
    have h := hv.2 w hw
    rw [inner_sub_left]
    simp only [RCLike.ofReal_one, one_mul] at h
    linear_combination -h
  have hr : P (resolventSymbol 1) u = (minPair G u).fst := by rw [hv', he]
  have hsq : IsSymbol (fun r => (q r ^ 2 : ℝ)) := by
    simpa only [pow_two, Complex.ofReal_mul] using symbolMul hq hq
  have hc : IsSymbol (fun r => ((C * (1 + (r : ℝ))⁻¹ : ℝ) : ℂ)) := by
    simpa only [Complex.ofReal_mul, resolventSymbol, one_mul, Complex.ofReal_inv,
      Complex.ofReal_add, Complex.ofReal_one] using
      symbolMul (symbolConst (C : ℂ)) (resolvent_isSymbol (s := 1) zero_le_one)
  rw [multiplier_norm_sq hP.calculus hq]
  have hh := calculusRealOrder hP.calculus hsq hc hle u
  refine hh.trans_eq ?_
  have heq : (fun r : ℝ≥0 => ((C * (1 + (r : ℝ))⁻¹ : ℝ) : ℂ)) =
      fun r => (C : ℂ) * resolventSymbol 1 r := by
    funext r
    simp [resolventSymbol]
  rw [heq, hP.calculus.smul _ _ (resolvent_isSymbol zero_le_one)]
  change (⟪u, (C : ℂ) • P (resolventSymbol 1) u⟫_ℂ).re = _
  rw [inner_smul_right, hr, ← FormCalc.Response.minPair_norm]
  change ((C : ℂ) * ((‖minPair G u‖ ^ 2 : ℝ) : ℂ)).re = _
  rw [← Complex.ofReal_mul, Complex.ofReal_re]


/-- A multiplier whose square, divided by the resolvent, is bounded by the energy.
The possibly unbounded quotient is truncated before using the bounded calculus. -/
theorem multiplier_pair_le (hP : IsFormCalculus G P) {q : ℝ≥0 → ℝ}
    (hq : IsSymbol (fun r => (q r : ℂ))) {C : ℝ} (hC : 0 < C)
    (hle : ∀ r, q r ^ 2 * (1 + (r : ℝ)) ≤ C * (r : ℝ))
    (u v : E) (d : F) (hd : WithLp.toLp 2 (v, d) ∈ G) :
    ‖⟪P (fun r => (q r : ℂ)) u, v⟫_ℂ‖ ≤
      √C * ‖minPair G u‖ * ‖d‖ := by
  let a (r : ℝ≥0) := (√(1 + (r : ℝ)))⁻¹
  have ha (r : ℝ≥0) : 0 < a r := by dsimp [a]; positivity
  have ha2 (r : ℝ≥0) : a r ^ 2 = (1 + (r : ℝ))⁻¹ := by
    dsimp [a]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have has : IsSymbol (fun r => (a r : ℂ)) := by
    refine realSymbol (by dsimp [a]; fun_prop) 1 fun r => ?_
    rw [abs_of_pos (ha r)]
    apply inv_le_one_of_one_le₀
    exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right r.2)
  have hnorm := multiplier_le hP has (C := 1) (fun r => by rw [ha2, one_mul]) u
  have hn : ‖P (fun r => (a r : ℂ)) u‖ ≤ ‖minPair G u‖ := by
    rw [one_mul] at hnorm
    nlinarith [norm_nonneg (P (fun r => (a r : ℂ)) u), norm_nonneg (minPair G u)]
  let b (j : ℕ) (r : ℝ≥0) := if (r : ℝ) ≤ j then q r / a r else 0
  have hb (j : ℕ) (r : ℝ≥0) : b j r ^ 2 ≤ C * (r : ℝ) := by
    dsimp [b]
    split
    · rw [div_pow, ha2, div_inv_eq_mul]
      exact hle r
    · simpa using mul_nonneg hC.le r.2
  have hbm (j : ℕ) : Measurable (b j) := by
    have hqm : Measurable q := by
      have h := Complex.continuous_re.measurable.comp hq.1
      simpa only [Function.comp_def, Complex.ofReal_re] using h
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      (hqm.div (by dsimp [a]; fun_prop)) measurable_const
  have hbs (j : ℕ) : IsSymbol (fun r => (b j r : ℂ)) := by
    refine realSymbol (hbm j) (√(C * j)) fun r => ?_
    by_cases hj : (r : ℝ) ≤ j
    · apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      exact (hb j r).trans (mul_le_mul_of_nonneg_left hj hC.le)
    · rw [show b j r = 0 by simp [b, hj], abs_zero]
      positivity
  have hbe (j : ℕ) :
      ‖P (fun r => (b j r : ℂ)) v‖ ≤ √C * ‖d‖ := by
    let c := (√C)⁻¹
    have hc : 0 < c := by dsimp [c]; positivity
    have hs := symbolMul (symbolConst (c : ℂ)) (hbs j)
    have hs' (r : ℝ≥0) : ‖(c : ℂ) * (b j r : ℂ)‖ ^ 2 ≤ (r : ℝ) := by
      rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
      dsimp [c]
      rw [inv_pow, Real.sq_sqrt hC.le, ← div_eq_inv_mul]
      exact (div_le_iff₀ hC).mpr
        (by simpa only [mul_comm] using hb j r)
    have hp := SpectrumBessel.proof E F G P hP v d hd _ hs hs'
    rw [hP.calculus.smul _ _ (hbs j)] at hp
    change ‖(c : ℂ) • P (fun r => (b j r : ℂ)) v‖ ^ 2 ≤ _ at hp
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc] at hp
    have hle' : c * ‖P (fun r => (b j r : ℂ)) v‖ ≤ ‖d‖ := by
      nlinarith [norm_nonneg d, norm_nonneg (P (fun r => (b j r : ℂ)) v)]
    dsimp [c] at hle'
    rwa [← div_eq_inv_mul, div_le_iff₀ (Real.sqrt_pos.2
      hC), mul_comm] at hle'
  let m (j : ℕ) (r : ℝ≥0) : ℂ := (a r : ℂ) * (b j r : ℂ)
  have hm (j : ℕ) : IsSymbol (m j) := symbolMul has (hbs j)
  have he (j : ℕ) (r : ℝ≥0) :
      m j r = if (r : ℝ) ≤ j then (q r : ℂ) else 0 := by
    dsimp [m, b]
    split_ifs
    · rw [← Complex.ofReal_mul]
      congr 1
      field_simp [(ha r).ne']
    · simp
  obtain ⟨B, hB⟩ := hq.2
  have hBn : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hlim (r : ℝ≥0) : Tendsto (fun j => m j r) atTop (𝓝 (q r : ℂ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ⌈(r : ℝ)⌉₊] with j hj
    rw [he, ite_eq_left (le_trans (Nat.le_ceil _) (by exact_mod_cast hj))]
  have ht := hP.calculus.strong_limit m _ B hm hq
    (fun j r => by rw [he]; split_ifs
                   · exact hB r
                   · simpa only [norm_zero] using hBn) hlim u
  have hcont : Continuous fun w : E => ‖⟪w, v⟫_ℂ‖ := by fun_prop
  apply le_of_tendsto (hcont.continuousAt.tendsto.comp ht)
  apply Eventually.of_forall
  intro j
  change ‖⟪P (m j) u, v⟫_ℂ‖ ≤ _
  rw [show m j = (fun r => (b j r : ℂ) * (a r : ℂ)) by funext r; exact mul_comm _ _,
    hP.calculus.mul _ _ (hbs j) has, mul_apply_eq_comp,
    ← ContinuousLinearMap.adjoint_inner_right, realSymbolAdjoint hP.calculus (hbs j)]
  exact (norm_inner_le_norm _ _).trans (by
    calc
      _ ≤ ‖minPair G u‖ * (√C * ‖d‖) :=
        mul_le_mul hn (hbe j) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring)

end SigmaModel.ScreenDecrease
