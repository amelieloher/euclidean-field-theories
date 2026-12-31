module

public import YMFlow.M3.Proofs.TwoVertices.Count
public import YMFlow.M3.Proofs.TwoVertices.Sizes

/-!
# l.twovertices, helper: reindexing and dominated sums

The pairs of configurations with the first cell point `0` are `(c₁, (y, c))`, the second configuration the shift of
`c` (cell point `0`) by `y` (`Φ`). A family bounded by `K(1+D)^P e^{-aD}` (`D = d₁ + d₂`) and vanishing unless
`|y| ≤ ρ(1 + D)` is summable with the sum at most `KM(2ρ+1)⁴` (`dom_sum`). Away from the region of small
configurations, `R ≤ T₀(1 + D)` turns powers of `R` into powers of `1 + D` (`regionA_le`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

variable {N : ℕ} {b : ℕ}

/-- The pairs `(c₁, (y, c))`. -/
abbrev QI (N b k₁ k₂ : ℕ) : Type := Cfg0 N b (k₁ + 2) × (Pt ℤ × Cfg0 N b (k₂ + 2))

/-- `d₁ + d₂`. -/
def qD {k₁ k₂ : ℕ} (q : QI N b k₁ k₂) : ℝ := cfgDist b q.1.1 + cfgDist b q.2.2.1

theorem qD_nonneg {k₁ k₂ : ℕ} (q : QI N b k₁ k₂) : 0 ≤ qD q :=
  add_nonneg (cfgDist_nonneg _) (cfgDist_nonneg _)

/-- The reindexing. -/
def Φ (b : ℕ) {k₁ k₂ : ℕ} (q : QI N b k₁ k₂) : (Fin (k₁ + 3) → JSlot N) × (Fin (k₂ + 3) → JSlot N) :=
  (q.1.1, shiftCfg b q.2.1 q.2.2.1)

theorem Φ_injective (hb : 1 ≤ b) (k₁ k₂ : ℕ) : Function.Injective (Φ (N := N) b (k₁ := k₁) (k₂ := k₂)) := by
  intro q q' h
  simp only [Φ, Prod.mk.injEq] at h
  have h2 : cfgEquiv hb (k₂ + 2) q.2 = cfgEquiv hb (k₂ + 2) q'.2 := by
    rw [cfgEquiv_apply, cfgEquiv_apply]; exact h.2
  exact Prod.ext (Subtype.ext h.1) ((cfgEquiv hb (k₂ + 2)).injective h2)

theorem mem_range_Φ (hb : 1 ≤ b) {k₁ k₂ : ℕ} (P : (Fin (k₁ + 3) → JSlot N) × (Fin (k₂ + 3) → JSlot N))
    (h : sCellPt b (P.1 0).1 = 0) : P ∈ Set.range (Φ (N := N) b (k₁ := k₁) (k₂ := k₂)) := by
  refine ⟨(⟨P.1, h⟩, (cfgEquiv hb (k₂ + 2)).symm P.2), ?_⟩
  have := (cfgEquiv hb (k₂ + 2)).apply_symm_apply P.2
  rw [cfgEquiv_apply] at this
  simp only [Φ, this]

theorem support_sub_range (hb : 1 ≤ b) {k₁ k₂ : ℕ}
    (f : (Fin (k₁ + 3) → JSlot N) × (Fin (k₂ + 3) → JSlot N) → ℝ)
    (hf : ∀ P, sCellPt b (P.1 0).1 ≠ 0 → f P = 0) :
    Function.support f ⊆ Set.range (Φ (N := N) b (k₁ := k₁) (k₂ := k₂)) := by
  intro P hP
  by_contra hn
  exact hP (hf P fun h => hn (mem_range_Φ hb P h))

/-! ## Dominated sums -/

theorem abs_tsum_le_of {α : Type*} {F G : α → ℝ} (hG : Summable G) (h : ∀ q, |F q| ≤ G q) :
    Summable F ∧ |∑' q, F q| ≤ ∑' q, G q := by
  have hF : Summable F := Summable.of_norm_bounded hG fun q => by rw [Real.norm_eq_abs]; exact h q
  refine ⟨hF, abs_le.mpr ⟨?_, ?_⟩⟩
  · rw [← tsum_neg]
    exact Summable.tsum_le_tsum (fun q => by have := h q; rw [abs_le] at this; linarith) hG.neg hF
  · exact Summable.tsum_le_tsum (fun q => (le_abs_self _).trans (h q)) hF hG

/-- **Dominated sums over the pairs.** -/
theorem dom_sum (hb : 1 ≤ b) (k₁ k₂ : ℕ) {a : ℝ} (ha : 0 < a) (P : ℕ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (F : QI N b k₁ k₂ → ℝ) (K ρ : ℝ), 0 ≤ K → 0 ≤ ρ →
      (∀ q, |F q| ≤ K * ((1 + qD q) ^ P * Real.exp (-(a * qD q)))) →
      (∀ q, F q ≠ 0 → enorm4 (ptR q.2.1) ≤ ρ * (1 + qD q)) →
      Summable F ∧ |∑' q, F q| ≤ K * M * (2 * ρ + 1) ^ 4 := by
  obtain ⟨C, hC0, hC⟩ := poly_exp_le P ha
  obtain ⟨M₀, hM₀⟩ := domFn_summable (N := N) hb (k₁ + 2) (k₂ + 2) (a := a / 2) (by positivity)
  have hM0 : 0 ≤ M₀ := by
    have := hM₀ 0 le_rfl
    have h0 : 0 ≤ ∑' q, domFn (N := N) b (k₁ := k₁ + 2) (k₂ := k₂ + 2) (a / 2) 0 q :=
      tsum_nonneg fun q => domFn_nonneg _ _ q
    simp only [mul_zero, zero_add, one_pow, mul_one] at this
    linarith [this.2]
  refine ⟨C * M₀, mul_nonneg hC0 hM0, fun F K ρ hK hρ hF hy => ?_⟩
  obtain ⟨hs, ht⟩ := hM₀ ρ hρ
  have hpt : ∀ q, |F q| ≤ K * C * domFn b (a / 2) ρ q := by
    intro q
    by_cases h0 : F q = 0
    · rw [h0, abs_zero]
      exact mul_nonneg (mul_nonneg hK hC0) (domFn_nonneg _ _ _)
    · have hi := hy q h0
      unfold domFn
      have e1 : ρ * (1 + cfgDist b q.1.1 + cfgDist b q.2.2.1) = ρ * (1 + qD q) := by unfold qD; ring
      rw [e1, if_pos hi, mul_one]
      have e2 : cfgDist b q.1.1 + cfgDist b q.2.2.1 = qD q := rfl
      rw [e2, mul_assoc]
      exact (hF q).trans (mul_le_mul_of_nonneg_left (hC _ (qD_nonneg q)) hK)
  obtain ⟨hFs, hFt⟩ := abs_tsum_le_of (hs.mul_left (K * C)) hpt
  refine ⟨hFs, hFt.trans ?_⟩
  rw [tsum_mul_left]
  calc K * C * ∑' q, domFn b (a / 2) ρ q ≤ K * C * (M₀ * (2 * ρ + 1) ^ 4) :=
        mul_le_mul_of_nonneg_left ht (mul_nonneg hK hC0)
    _ = _ := by ring

/-- **Away from the small configurations**: `R ≤ T₀(1 + D)` turns `R^P` into `T₀^{P+2}(1+D)^{P+2}R⁻²`. -/
theorem regionA_le {x K B R T₀ D : ℝ} (P : ℕ) (hR : 0 < R) (hT : 0 ≤ T₀) (hD : 0 ≤ D) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hx : |x| ≤ K * R ^ P * B) (h : x ≠ 0 → R ≤ T₀ * (1 + D)) :
    |x| ≤ K * T₀ ^ (P + 2) * (1 + D) ^ (P + 2) * R⁻¹ ^ 2 * B := by
  by_cases h0 : x = 0
  · rw [h0, abs_zero]; positivity
  have hR' := h h0
  have e : R ^ P = R ^ (P + 2) * R⁻¹ ^ 2 := by
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hR.ne', one_pow, mul_one]
  have h1 : R ^ (P + 2) ≤ (T₀ * (1 + D)) ^ (P + 2) := pow_le_pow_left₀ hR.le hR' _
  calc |x| ≤ K * R ^ P * B := hx
    _ = K * R ^ (P + 2) * R⁻¹ ^ 2 * B := by rw [e]; ring
    _ ≤ K * (T₀ * (1 + D)) ^ (P + 2) * R⁻¹ ^ 2 * B := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-! ## Sums over one vertex inside the sum over the pairs -/

theorem tsum_eq_zero_of_c₁ {k₁ k₂ : ℕ} {F : QI N b k₁ k₂ → ℝ} (hF : Summable F)
    (h : ∀ p : Pt ℤ × Cfg0 N b (k₂ + 2), ∑' c₁, F (c₁, p) = 0) : ∑' q, F q = 0 := by
  set E : (Pt ℤ × Cfg0 N b (k₂ + 2)) × Cfg0 N b (k₁ + 2) ≃ QI N b k₁ k₂ := Equiv.prodComm _ _
  have hF' : Summable (F ∘ E) := (E.summable_iff (f := F)).mpr hF
  rw [← E.tsum_eq F]
  change ∑' x, (F ∘ E) x = 0
  rw [hF'.tsum_prod' fun p => hF'.prod_factor p]
  exact (tsum_congr fun p => h p).trans tsum_zero

theorem tsum_eq_zero_of_c {k₁ k₂ : ℕ} {F : QI N b k₁ k₂ → ℝ} (hF : Summable F)
    (h : ∀ (c₁ : Cfg0 N b (k₁ + 2)) (y : Pt ℤ), ∑' c, F (c₁, (y, c)) = 0) : ∑' q, F q = 0 := by
  rw [hF.tsum_prod' fun c₁ => hF.prod_factor c₁]
  refine (tsum_congr fun c₁ => ?_).trans tsum_zero
  have h1 := hF.prod_factor c₁
  rw [h1.tsum_prod' fun y => h1.prod_factor y]
  exact (tsum_congr fun y => h c₁ y).trans tsum_zero

end YMFlow.M3.Proofs.TwoVertices
