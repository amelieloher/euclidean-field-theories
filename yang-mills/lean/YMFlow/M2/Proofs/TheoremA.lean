module

public import YMFlow.M2.Statements.Main
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import YMFlow.Lib.Torus.Torus03

/-!
# Theorem t.xi (Theorem A)

Composition of t.xi.limit (Steps 1-3 of the proof: the continuous witness with the absolute floor `a`)
with t.xi.transfer (Steps 4-5: `ξ(μ) ≥ 2h/log(8/a)`) and the exit level (e.Re): with `h = Rℓ_M/4 ≥ ℓ_M`
and `R_e < b ℓ_M`, the constant `c = 2δ/(b log(8/a))` gives `ξ(β) ≥ c β^{-θ} exp(12π²β/(11N²))`.
-/

public section

namespace YMFlow.M2.Proofs.TheoremA

open YMFlow

/-- The side unit `L₀ b^j b^M` is even (`4 ∣ L₀`). -/
private theorem even_sideA {N : ℕ} {ε : ℝ} (K : Construction N ε) (j M : ℕ) :
    Even ((K.sideA j M : ℕ+) : ℕ) := by
  have h2 : 2 ∣ K.L₀ := dvd_trans (by norm_num) K.four_dvd_L₀
  exact even_iff_two_dvd.2 ((h2.mul_right _).mul_right _)

/-- `h = (R/4) b^M ≥ b^M` when `4 ∣ R` and `4 ≤ R`. -/
private theorem pow_le_xiHeight {N : ℕ} {ε : ℝ} (K : Construction N ε) {R : ℕ} (hR : 4 ≤ R)
    (hR4 : 4 ∣ R) (M : ℕ) : K.b ^ M ≤ M2.xiHeight K R M := by
  obtain ⟨k, rfl⟩ := hR4
  have hk : 1 ≤ k := by omega
  have : M2.xiHeight K (4 * k) M = k * K.b ^ M := by
    unfold M2.xiHeight
    rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num : 0 < 4)]
  rw [this]
  exact Nat.le_mul_of_pos_left _ hk

/-- The arithmetic of (e.Re): `c β^{-θ} e^E ≤ 2h/ℓ` for `c = 2δ/(bℓ)`, `R_e = δβ^{-θ}e^E < b·b^M`,
`b^M ≤ h`. -/
private theorem final_bound {b ℓ δ P h Re : ℝ} (hb : 0 < b) (hℓ : 0 < ℓ) (hRe : Re < b * P)
    (hP : P ≤ h) (hδ : 0 < δ) :
    2 * δ / (b * ℓ) * (Re / δ) ≤ 2 * h / ℓ := by
  have e1 : 2 * δ / (b * ℓ) * (Re / δ) = 2 * Re / (b * ℓ) := by
    field_simp
  rw [e1, div_le_div_iff₀ (mul_pos hb hℓ) hℓ]
  have : Re ≤ b * h := le_trans hRe.le (mul_le_mul_of_nonneg_left hP hb.le)
  nlinarith

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.Exit.Stmt N ε K) → (_root_.YMFlow.M2.XiCov.Stmt N ε K) →
    (_root_.YMFlow.M2.XiLimit.Stmt N ε K) → (_root_.YMFlow.M2.XiTransfer.Stmt N) →
    _root_.YMFlow.M2.TheoremA.Stmt N ε K := by
  intro N ε K _ _ hL hT θ hθ C hC
  obtain ⟨R, hR, hR4, β₁, hβ₁⟩ := hL θ hθ C hC
  refine ⟨β₁, fun βss hss δ j βbar hX => ?_⟩
  obtain ⟨a, ha, hwit⟩ := hβ₁ βss hss δ j βbar hX
  have hS := hX.1
  have hδ : 0 < δ := hS.1
  have hβbar : 0 < βbar := hS.2.1
  have hb : (0 : ℝ) < K.b := by have := K.three_le_b; positivity
  set ℓ := Real.log (8 / min a 4) with hℓdef
  have hmin : 0 < min a 4 := lt_min ha (by norm_num)
  have hℓ : 0 < ℓ := by
    apply Real.log_pos
    rw [lt_div_iff₀ hmin]
    linarith [min_le_right a 4]
  refine ⟨hS, 2 * δ / (K.b * ℓ), by positivity, fun β hβ M hM μ hμ => ?_⟩
  obtain ⟨Hh, hcont, hgauge, hdep, hval, hcov⟩ := hwit β hβ M hM μ hμ
  have h1 : 1 ≤ M2.xiHeight K R M :=
    le_trans (Nat.one_le_pow _ _ (by have := K.three_le_b; omega)) (pow_le_xiHeight K hR hR4 M)
  -- the slab clause: `ballLinks` bounds the base, the filter of `Y0` and the library lemma
  -- `natAbs_le_of_pdist` bound the target
  have hslab : ∀ e ∈ CondExp.Y0 (M2.xiHeight K R M), |e.1 3| ≤ (M2.xiHeight K R M : ℤ) ∧
      |e.tgt 3| ≤ (M2.xiHeight K R M : ℤ) := by
    intro e he
    simp only [CondExp.Y0, Finset.mem_filter, ballLinks, Finset.mem_product,
      Fintype.mem_piFinset, Finset.mem_Icc] at he
    refine ⟨abs_le.2 (he.1.1 3), ?_⟩
    rw [Int.abs_eq_natAbs]
    exact_mod_cast YMFlow.Lib.Torus.natAbs_le_of_pdist he.2 3
  obtain ⟨ha4, hξ⟩ := hT K.two_le_N β (by linarith) (K.sideA j M) (even_sideA K j M) μ hμ
    (M2.xiHeight K R M) h1 Hh hcont hgauge ⟨CondExp.Y0 (M2.xiHeight K R M), hslab, hdep⟩
    hval a ha hcov
  rw [min_eq_left ha4] at hℓdef
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hξ
  rw [← hℓdef]
  have hPh : ((K.b : ℝ) ^ M) ≤ (M2.xiHeight K R M : ℝ) := by
    exact_mod_cast pow_le_xiHeight K hR hR4 M
  have hRe : exitRadiusTh N θ δ β < K.b * (K.b : ℝ) ^ M := by
    rw [← pow_succ']; exact hM.2
  have key := final_bound hb hℓ hRe hPh hδ
  have e2 : 2 * δ / (K.b * ℓ) * β ^ (-θ) * Real.exp (oneLoopExponent N β) =
      2 * δ / (K.b * ℓ) * (exitRadiusTh N θ δ β / δ) := by
    unfold exitRadiusTh; field_simp
  rw [e2]
  exact key

end YMFlow.M2.Proofs.TheoremA
