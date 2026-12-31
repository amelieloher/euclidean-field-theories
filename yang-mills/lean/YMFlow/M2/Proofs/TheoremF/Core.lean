module

public import YMFlow.M2.Proofs.TheoremF.Bootstrap

/-!
# t.expansion: the estimate (05:198-208), for numbers indexed by events

At each event (`β`, the exit level, the flow and `m ≤ M`): `β_m ≥ 1`, `x = 1/β_m`, `Λ = β_m² var_m ≥ v₀/2`
with an expansion of order `q` in `x` whose constant coefficient is `σ_m²`, `β_m² cov_m[F,F']` with an
expansion of order `q`, and `w = g_m⁻¹ x = σ_m/√Λ + c_m x + c'_m x² √Λ/σ_m ∈ [1/4, 4]` (from
`β_m/2 ≤ g_m⁻¹ ≤ 2β_m`). Then `g_m⁻² cov_m[F,F'] = w² β_m² cov_m[F,F']` has an expansion of order `q` in
`g_m` with converging coefficients and the constant coefficient `v̄_{m,0}`.
-/

public section

noncomputable section

open Polynomial Filter Topology

namespace YMFlow.M2.Proofs.TheoremF

/-- The polynomial `Σ_{i ≤ q} c_{n,i} X^i`. -/
def polyOf (q : ℕ) (c : ℕ → ℕ → ℝ) (n : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (q + 1), Polynomial.C (c n i) * X ^ i

private theorem polyOf_conv {q : ℕ} {c : ℕ → ℕ → ℝ}
    (hc : ∀ i, i ≤ q → ∃ l, Tendsto (fun n => c n i) atTop (𝓝 l)) : ConvPoly (polyOf q c) :=
  ConvPoly.sum _ fun i hi => (ConvPoly.C (hc i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))).mul
    (ConvPoly.const _)

private theorem polyOf_eval (q : ℕ) (c : ℕ → ℕ → ℝ) (n : ℕ) (x : ℝ) :
    eval x (polyOf q c n) = ∑ i ∈ Finset.range (q + 1), c n i * x ^ i := by
  simp [polyOf, eval_finsetSum]

private theorem polyOf_coeff0 (q : ℕ) (c : ℕ → ℕ → ℝ) (n : ℕ) : (polyOf q c n).coeff 0 = c n 0 := by
  rw [coeff_zero_eq_eval_zero, polyOf_eval, Finset.sum_range_succ']
  simp

private theorem expW_of_bound {E : Type*} {μ : E → ℕ} {x f : E → ℝ} {q : ℕ} {c : ℕ → ℕ → ℝ}
    {C : ℝ} (hx0 : ∀ e, 0 ≤ x e) (hc : ∀ i, i ≤ q → ∃ l, Tendsto (fun n => c n i) atTop (𝓝 l))
    (h : ∀ e, |f e - ∑ i ∈ Finset.range (q + 1), c (μ e) i * x e ^ i| ≤ C * x e ^ (q + 1)) :
    ExpW x μ q f (polyOf q c) := by
  refine ⟨polyOf_conv hc, max C 0, le_max_right _ _, fun e => ?_⟩
  show |f e - eval (x e) (polyOf q c (μ e))| ≤ max C 0 * x e ^ (q + 1)
  rw [polyOf_eval]
  exact (h e).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (hx0 e) _))

/-- **The estimate of t.expansion** at a family of events. -/
theorem core {E : Type*} (μ : E → ℕ) (q : ℕ) (bet Λ cov gInv : E → ℝ) (σ c c' : ℕ → ℝ)
    (u vb : ℕ → ℕ → ℝ) (v₀ Cu Cv : ℝ) (hv₀ : 0 < v₀) (hbet : ∀ e, 1 ≤ bet e)
    (hΛ : ∀ e, v₀ / 2 ≤ Λ e) (hσ : ∀ n, Real.sqrt v₀ ≤ σ n)
    (hσl : ∃ l, Tendsto σ atTop (𝓝 l)) (hcl : ∃ l, Tendsto c atTop (𝓝 l))
    (hc'l : ∃ l, Tendsto c' atTop (𝓝 l)) (hu0 : ∀ n, u n 0 = σ n ^ 2)
    (hul : ∀ i, i ≤ q → ∃ l, Tendsto (fun n => u n i) atTop (𝓝 l))
    (hvl : ∀ i, i ≤ q → ∃ l, Tendsto (fun n => vb n i) atTop (𝓝 l))
    (hΛexp : ∀ e, |Λ e - ∑ i ∈ Finset.range (q + 1), u (μ e) i * (bet e)⁻¹ ^ i| ≤
      Cu * (bet e)⁻¹ ^ (q + 1))
    (hBexp : ∀ e, |bet e ^ 2 * cov e - ∑ i ∈ Finset.range (q + 1), vb (μ e) i * (bet e)⁻¹ ^ i| ≤
      Cv * (bet e)⁻¹ ^ (q + 1))
    (hw : ∀ e, gInv e * (bet e)⁻¹ = σ (μ e) * (Real.sqrt (Λ e))⁻¹ + c (μ e) * (bet e)⁻¹ ^ 1 +
      c' (μ e) * (bet e)⁻¹ ^ 2 * Real.sqrt (Λ e) * (σ (μ e))⁻¹)
    (hg : ∀ e, bet e / 2 ≤ gInv e ∧ gInv e ≤ 2 * bet e) :
    ∃ v : ℕ → ℕ → ℝ, (∀ i, i ≤ q → ∃ l, Tendsto (fun n => v n i) atTop (𝓝 l)) ∧
      (∀ n, v n 0 = vb n 0) ∧ ∃ C, 0 < C ∧ ∀ e,
        |gInv e ^ 2 * cov e - ∑ i ∈ Finset.range (q + 1), v (μ e) i * (1 / gInv e) ^ i| ≤
          C * (1 / gInv e) ^ (q + 1) := by
  -- the parameters `x = 1/β_m` and `g = 1/g_m⁻¹`
  have hbpos : ∀ e, 0 < bet e := fun e => lt_of_lt_of_le one_pos (hbet e)
  have hgpos : ∀ e, 0 < gInv e := fun e => lt_of_lt_of_le (by linarith [hbpos e]) (hg e).1
  set x : E → ℝ := fun e => (bet e)⁻¹ with hx
  set gg : E → ℝ := fun e => 1 / gInv e with hgg
  set w : E → ℝ := fun e => gInv e * (bet e)⁻¹ with hwdef
  have hpx : Param x 1 := ⟨zero_le_one, fun e => ⟨inv_nonneg.2 (hbpos e).le, inv_le_one_of_one_le₀ (hbet e)⟩⟩
  have hx2 : ∀ e, x e ≤ 2 * gg e := fun e => by
    simp only [hx, hgg]
    rw [inv_eq_one_div, div_le_iff₀ (hbpos e), mul_comm, ← mul_assoc, mul_one_div,
      le_div_iff₀ (hgpos e)]
    nlinarith [(hg e).2]
  have hg2 : ∀ e, gg e ≤ 2 * x e := fun e => by
    simp only [hx, hgg]
    rw [div_le_iff₀ (hgpos e), inv_eq_one_div, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (hbpos e)]
    nlinarith [(hg e).1]
  have hpg : Param gg 2 := ⟨by norm_num, fun e => ⟨by simp only [hgg]; exact (one_div_pos.2 (hgpos e)).le,
    (hg2 e).trans (by nlinarith [(hpx.2 e).2])⟩⟩
  have hxgw : ∀ e, x e = gg e * w e := fun e => by
    simp only [hx, hgg, hwdef]; field_simp [(hgpos e).ne']
  -- the expansion of `Λ` and its square root and inverse square root, in `x`
  have hσpos : 0 < Real.sqrt v₀ := Real.sqrt_pos.2 hv₀
  have hΛx : ExpW x μ q Λ (polyOf q u) := expW_of_bound (fun e => (hpx.2 e).1) hul hΛexp
  obtain ⟨S, hS, hS0⟩ := ExpW.sqrt hpx hσpos hΛx (fun n => by rw [polyOf_coeff0, hu0]) hσ hσl
    (fun e => le_trans (by positivity) (hΛ e))
  have hδ' : 0 < Real.sqrt (v₀ / 2) := Real.sqrt_pos.2 (by positivity)
  obtain ⟨R, hR, hR0⟩ := ExpW.inv hpx hσpos hδ' hS hS0 hσ hσl
    (fun e => Real.sqrt_le_sqrt (hΛ e))
  have hσi := conv_inv hσpos hσ hσl
  -- the expansion of `w` in `x`
  have hT1 := (ExpW.seq (μ := μ) (t := x) (k := q) hσl).mul0 hpx hR
  have hT2 := (ExpW.seq (μ := μ) (t := x) (k := q) hcl).mul0 hpx (ExpW.tpow q 1)
  have hT3 := (((ExpW.seq (μ := μ) (t := x) (k := q) hc'l).mul0 hpx (ExpW.tpow q 2)).mul0 hpx hS).mul0
    hpx (ExpW.seq hσi)
  have hW := ((hT1.add hT2).add hT3).congr_eq (f' := w) fun e => by
    simp only [hwdef, hx]; rw [hw e]
  obtain ⟨Ω, hΩ, hΩ0⟩ := hW.recenter hpx hpg hxgw hx2 (fun n => by
    have hσn : σ n ≠ 0 := (lt_of_lt_of_le hσpos (hσ n)).ne'
    rw [coeff_zero_eq_eval_zero]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, hR0, hS0]
    field_simp
    ring)
  -- the expansion of `β_m² cov` in `g`
  have hBx : ExpW x μ q (fun e => bet e ^ 2 * cov e) (polyOf q vb) := expW_of_bound (fun e => (hpx.2 e).1) hvl hBexp
  have hB := (hΩ.compSum hpg q (c := vb) fun i hi =>
    hvl i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).mono hpg (Nat.le_succ q)
  have hBg : ExpW gg μ q (fun e => bet e ^ 2 * cov e) _ := hB.congr <|
    (hBx.2.transfer (by norm_num) (fun e => (hpx.2 e).1) hx2).of_eq fun e => by
      rw [polyOf_eval]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hxgw e, ← mul_pow]
  -- `g_m⁻² cov = w² β_m² cov`
  have hFin := ((hΩ.pow hpg 2).mul0 hpg hBg).congr_eq (f' := fun e => gInv e ^ 2 * cov e)
    fun e => by
      simp only [hwdef]
      field_simp [(hbpos e).ne']
  obtain ⟨C, hC0, hC⟩ := hFin.trunc hpg
  refine ⟨fun n i => (Ω n ^ 2 * ∑ i ∈ Finset.range (q + 1),
      Polynomial.C (vb n i) * (X ^ i * Ω n ^ i)).coeff i, fun i _ => hFin.1.2 i, fun n => ?_,
    C, hC0, hC⟩
  show (Ω n ^ 2 * ∑ i ∈ Finset.range (q + 1), Polynomial.C (vb n i) * (X ^ i * Ω n ^ i)).coeff 0 =
    vb n 0
  rw [mul_coeff_zero, compSum_coeff0, coeff_zero_eq_eval_zero, eval_pow,
    ← coeff_zero_eq_eval_zero, hΩ0]
  ring

end YMFlow.M2.Proofs.TheoremF
