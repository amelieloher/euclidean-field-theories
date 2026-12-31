module

public import YMFlow.M3.Proofs.TwoVertices.PartIII2

/-!
# l.twovertices, helper: part (iii), the assembly

`T = 1_{¬G}T + 1_{G∩Y}(T - S₁₀ - S₀₁ + S₀₀) + (1_{Sm₁∩Y} - 1_{¬G∩Sm₁∩Y})S₁₀ + (1_{Sm₂∩Y} - 1_{¬G∩Sm₂∩Y})S₀₁
- (1_Y - 1_{¬G∩Y})S₀₀`; the sums of `1_{Sm₁∩Y}S₁₀` (over the second vertex), `1_{Sm₂∩Y}S₀₁` and `1_Y S₀₀` (over the
first vertex) vanish by the cancellations (c).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

variable {N : ℕ} {b : ℕ}

/-- **The eight pieces.** -/
theorem sum_decomp3 {ι : Type*} {T S1 S2 S0 : ι → ℝ} {G Y A B : ι → Prop} [DecidablePred G] [DecidablePred Y]
    [DecidablePred A] [DecidablePred B] (hTY : ∀ i, T i ≠ 0 → G i → Y i) (hGA : ∀ i, G i → A i)
    (hGB : ∀ i, G i → B i)
    (h1 : Summable fun i => if G i then 0 else T i)
    (h2 : Summable fun i => if G i ∧ Y i then T i - S1 i - S2 i + S0 i else 0)
    (h3 : Summable fun i => if A i ∧ Y i then S1 i else 0)
    (h4 : Summable fun i => if ¬ G i ∧ A i ∧ Y i then S1 i else 0)
    (h5 : Summable fun i => if B i ∧ Y i then S2 i else 0)
    (h6 : Summable fun i => if ¬ G i ∧ B i ∧ Y i then S2 i else 0)
    (h7 : Summable fun i => if Y i then S0 i else 0)
    (h8 : Summable fun i => if ¬ G i ∧ Y i then S0 i else 0)
    (z3 : ∑' i, (if A i ∧ Y i then S1 i else 0) = 0) (z5 : ∑' i, (if B i ∧ Y i then S2 i else 0) = 0)
    (z7 : ∑' i, (if Y i then S0 i else 0) = 0) :
    ∑' i, T i = (∑' i, if G i then 0 else T i) + (∑' i, if G i ∧ Y i then T i - S1 i - S2 i + S0 i else 0) -
      (∑' i, if ¬ G i ∧ A i ∧ Y i then S1 i else 0) - (∑' i, if ¬ G i ∧ B i ∧ Y i then S2 i else 0) +
      ∑' i, if ¬ G i ∧ Y i then S0 i else 0 := by
  have H := (((((((h1.hasSum.add h2.hasSum).add h3.hasSum).sub h4.hasSum).add h5.hasSum).sub h6.hasSum).sub
    h7.hasSum).add h8.hasSum)
  rw [z3, z5, z7] at H
  have e : (fun i => (if G i then 0 else T i) + (if G i ∧ Y i then T i - S1 i - S2 i + S0 i else 0) +
      (if A i ∧ Y i then S1 i else 0) - (if ¬ G i ∧ A i ∧ Y i then S1 i else 0) +
      (if B i ∧ Y i then S2 i else 0) - (if ¬ G i ∧ B i ∧ Y i then S2 i else 0) -
      (if Y i then S0 i else 0) + (if ¬ G i ∧ Y i then S0 i else 0)) = T := by
    funext i
    by_cases hG : G i
    · have hA := hGA i hG
      have hB := hGB i hG
      by_cases hY : Y i
      · simp [hG, hY, hA, hB]; ring
      · have hT : T i = 0 := by
          by_contra h; exact hY (hTY i h hG)
        simp [hG, hY, hT]
    · by_cases hA : A i <;> by_cases hB : B i <;> by_cases hY : Y i <;> simp [hG, hY, hA, hB]
  rw [e] at H
  rw [H.tsum_eq]
  ring

theorem abs5_le (a b c d e : ℝ) : |a + b - c - d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [neg_abs_le a, neg_abs_le b, le_abs_self c, le_abs_self d, neg_abs_le e]
  · linarith [le_abs_self a, le_abs_self b, neg_abs_le c, neg_abs_le d, le_abs_self e]

theorem add5_alg {a K M₂ M₄ g Φ R L x₁ x₂ x₄ x₆ x₈ : ℝ} (h1 : x₁ ≤ a * g * Φ * R ^ 8 * L)
    (h2 : x₂ ≤ M₂ * (K * Φ * L * R ^ 4 * g) * R ^ 4) (h4 : x₄ ≤ M₄ * (K * Φ * L) * (g * R ^ 8))
    (h6 : x₆ ≤ M₄ * (K * Φ * L) * (g * R ^ 8)) (h8 : x₈ ≤ M₄ * (K * Φ * L) * (g * R ^ 8)) :
    x₁ + x₂ + x₄ + x₆ + x₈ ≤ (a + M₂ * K + 3 * (M₄ * K)) * g * Φ * R ^ 8 * L := by
  have e2 : M₂ * (K * Φ * L * R ^ 4 * g) * R ^ 4 = M₂ * K * (g * Φ * R ^ 8 * L) := by ring
  have e4 : M₄ * (K * Φ * L) * (g * R ^ 8) = M₄ * K * (g * Φ * R ^ 8 * L) := by ring
  have e1 : a * g * Φ * R ^ 8 * L = a * (g * Φ * R ^ 8 * L) := by ring
  have e : (a + M₂ * K + 3 * (M₄ * K)) * g * Φ * R ^ 8 * L =
      a * (g * Φ * R ^ 8 * L) + M₂ * K * (g * Φ * R ^ 8 * L) + 3 * (M₄ * K * (g * Φ * R ^ 8 * L)) := by ring
  rw [e]; rw [e1] at h1; rw [e2] at h2; rw [e4] at h4 h6 h8
  linarith

theorem r2_le2 {R : ℝ} (hR : 1 ≤ R) : R ^ 2 ≤ R⁻¹ ^ 2 * R ^ 8 := by
  have h0 : R ≠ 0 := by positivity
  have e : R⁻¹ ^ 2 * R ^ 8 = R ^ 6 := by field_simp
  rw [e]; exact pow_le_pow_right₀ hR (by norm_num)

theorem perm_a {a b c d : ℝ} : a * b * c * d = a * c * b * d := by ring

theorem perm_b {a b c d : ℝ} : a * b * c * d = b * c * a * d := by ring

/-- **The cancellation of `S₁₀` at the second vertex.** -/
theorem cancel_S10 (hb : 1 ≤ b) (X : Lie N) {k₁ k₂ : ℕ} {V₁ : ℝ → (Fin (k₁ + 3) → JSlot N) → Fin 3 → ℝ}
    {V₂ : ℝ → (Fin (k₂ + 3) → JSlot N) → Fin 3 → ℝ}
    {w : ℝ → (Fin (k₁ + 3) → JSlot N) → (Fin (k₂ + 3) → JSlot N) → ℝ}
    {f : Fin 3 → Option Dir → Option Dir → ℝ → Fin 3 → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ}
    {C₀ R : ℝ} {p₁ : (Fin (k₁ + 3) → JSlot N) → ℝ} {p₂ : (Fin (k₂ + 3) → JSlot N) → ℝ} {w' : Pt ℤ → ℝ}
    (hw3 : ∀ c₁ c₂, w R c₁ c₂ = p₁ c₁ * p₂ c₂ * w' (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1))
    (hV : ∀ c, TwoVertices.cellSum0 b (V₂ R) p₂ c = 0) (hp : TwoVertices.ShiftInv b p₂)
    (hV0 : ∀ (u : Pt ℤ) c, V₂ R (shiftCfg b u c) 0 = V₂ R c 0)
    (hsum : Summable fun c : Cfg0 N b (k₂ + 2) => p₂ c.1 * V₂ R c.1 0)
    (hF : Summable fun q : QI N b k₁ k₂ =>
      if 32 * (1 + |C₀|) * cfgDist b q.1.1 ≤ R ∧ Yd R q then S10 b X V₁ V₂ w f R q else 0) :
    ∑' q : QI N b k₁ k₂,
      (if 32 * (1 + |C₀|) * cfgDist b q.1.1 ≤ R ∧ Yd R q then S10 b X V₁ V₂ w f R q else 0) = 0 := by
  refine tsum_eq_zero_of_c hF fun c₁ y => ?_
  by_cases h : 32 * (1 + |C₀|) * cfgDist b c₁.1 ≤ R ∧ (R / 2 ≤ enorm4 (ptR y) ∧ enorm4 (ptR y) ≤ 3 * R)
  · refine (tsum_congr fun c => ?_).trans (cancel_v2 hV hp hV0 y (p₁ c₁.1 * w' (0 - y)) (V₁ R c₁.1)
      (g10 b X f R c₁.1 (ptR y)) 2 hsum hb)
    refine (if_pos h).trans ?_
    show w R c₁.1 (shiftCfg b y c.1) * _ = _
    rw [hw3, c₁.2, cellPt_shiftCfg hb y c, perm_a]
    rfl
  · exact (tsum_congr fun c => if_neg h).trans tsum_zero

/-- **The cancellation of `S₀₁` at the first vertex.** -/
theorem cancel_S01 (hb : 1 ≤ b) (X : Lie N) {k₁ k₂ : ℕ} {V₁ : ℝ → (Fin (k₁ + 3) → JSlot N) → Fin 3 → ℝ}
    {V₂ : ℝ → (Fin (k₂ + 3) → JSlot N) → Fin 3 → ℝ}
    {w : ℝ → (Fin (k₁ + 3) → JSlot N) → (Fin (k₂ + 3) → JSlot N) → ℝ}
    {f : Fin 3 → Option Dir → Option Dir → ℝ → Fin 3 → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ}
    {C₀ R : ℝ} {p₁ : (Fin (k₁ + 3) → JSlot N) → ℝ} {p₂ : (Fin (k₂ + 3) → JSlot N) → ℝ} {w' : Pt ℤ → ℝ}
    (hw3 : ∀ c₁ c₂, w R c₁ c₂ = p₁ c₁ * p₂ c₂ * w' (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1))
    (hV : ∀ c, TwoVertices.cellSum0 b (V₁ R) p₁ c = 0)
    (hsum : Summable fun c : Cfg0 N b (k₁ + 2) => p₁ c.1 * V₁ R c.1 0)
    (hF : Summable fun q : QI N b k₁ k₂ =>
      if 32 * (1 + |C₀|) * cfgDist b q.2.2.1 ≤ R ∧ Yd R q then S01 b X V₁ V₂ w f R q else 0) :
    ∑' q : QI N b k₁ k₂,
      (if 32 * (1 + |C₀|) * cfgDist b q.2.2.1 ≤ R ∧ Yd R q then S01 b X V₁ V₂ w f R q else 0) = 0 := by
  refine tsum_eq_zero_of_c₁ hF fun pr => ?_
  by_cases h : 32 * (1 + |C₀|) * cfgDist b pr.2.1 ≤ R ∧ (R / 2 ≤ enorm4 (ptR pr.1) ∧ enorm4 (ptR pr.1) ≤ 3 * R)
  · refine (tsum_congr fun c₁ => ?_).trans (cancel_v1 hV
      (p₂ (shiftCfg b pr.1 pr.2.1) * w' (0 - pr.1)) (V₂ R (shiftCfg b pr.1 pr.2.1))
      (g01 b X f R (shiftCfg b pr.1 pr.2.1)) 2 hsum hb)
    refine (if_pos h).trans ?_
    show w R c₁.1 (shiftCfg b pr.1 pr.2.1) * _ = _
    rw [hw3, c₁.2, cellPt_shiftCfg hb pr.1 pr.2, perm_b]
    rfl
  · exact (tsum_congr fun c₁ => if_neg h).trans tsum_zero

/-- **The cancellation of `S₀₀` at the first vertex.** -/
theorem cancel_S00 (hb : 1 ≤ b) (X : Lie N) {k₁ k₂ : ℕ} {V₁ : ℝ → (Fin (k₁ + 3) → JSlot N) → Fin 3 → ℝ}
    {V₂ : ℝ → (Fin (k₂ + 3) → JSlot N) → Fin 3 → ℝ}
    {w : ℝ → (Fin (k₁ + 3) → JSlot N) → (Fin (k₂ + 3) → JSlot N) → ℝ}
    {f : Fin 3 → Option Dir → Option Dir → ℝ → Fin 3 → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ}
    {R : ℝ} {p₁ : (Fin (k₁ + 3) → JSlot N) → ℝ} {p₂ : (Fin (k₂ + 3) → JSlot N) → ℝ} {w' : Pt ℤ → ℝ}
    (hw3 : ∀ c₁ c₂, w R c₁ c₂ = p₁ c₁ * p₂ c₂ * w' (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1))
    (hV : ∀ c, TwoVertices.cellSum0 b (V₁ R) p₁ c = 0)
    (hsum : Summable fun c : Cfg0 N b (k₁ + 2) => p₁ c.1 * V₁ R c.1 0)
    (hF : Summable fun q : QI N b k₁ k₂ => if Yd R q then S00 b X V₁ V₂ w f R q else 0) :
    ∑' q : QI N b k₁ k₂, (if Yd R q then S00 b X V₁ V₂ w f R q else 0) = 0 := by
  refine tsum_eq_zero_of_c₁ hF fun pr => ?_
  by_cases h : R / 2 ≤ enorm4 (ptR pr.1) ∧ enorm4 (ptR pr.1) ≤ 3 * R
  · refine (tsum_congr fun c₁ => ?_).trans (cancel_v1 hV
      (p₂ (shiftCfg b pr.1 pr.2.1) * w' (0 - pr.1)) (v0 (V₂ R (shiftCfg b pr.1 pr.2.1)))
      (g00 b X f R (shiftCfg b pr.1 pr.2.1) (ptR pr.1)) 2 hsum hb)
    refine (if_pos h).trans ?_
    show w R c₁.1 (shiftCfg b pr.1 pr.2.1) * _ = _
    rw [hw3, c₁.2, cellPt_shiftCfg hb pr.1 pr.2, perm_b]
    rfl
  · exact (tsum_congr fun c₁ => if_neg h).trans tsum_zero

end YMFlow.M3.Proofs.TwoVertices
