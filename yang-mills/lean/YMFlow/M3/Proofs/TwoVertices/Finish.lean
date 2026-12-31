module

public import YMFlow.M3.Proofs.TwoVertices.PartI2
import YMFlow.Lib.Taylor.Taylor22

/-!
# l.twovertices, helper: the conclusion (i), the summability of the summands, the final form of the bounds
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

variable {N : ℕ} {b : ℕ}

theorem one_le_L {R C : ℝ} (hR : 2 ≤ R) (hC : 0 ≤ C) : 1 ≤ (1 + Real.log R) ^ C :=
  Real.one_le_rpow (Lib.Taylor.one_le_one_add_log hR) hC

/-- **The final form of a bound.** -/
theorem bound_of {F g Ψ S0 S1 S2 : ℝ → ℝ}
    (hΦ : ∀ R, 2 ≤ R → 0 ≤ g R * (Ψ R * (S0 R * S1 R * S2 R)))
    (h : ∃ K Ĉ : ℝ, 0 ≤ Ĉ ∧ ∀ R, 2 ≤ R →
      |F R| ≤ K * g R * (Ψ R * (S0 R * S1 R * S2 R)) * R ^ 8 * ((1 + Real.log R) ^ Ĉ) ^ 3) :
    ∃ C : ℝ, ∀ R, 2 ≤ R → |F R| ≤ C * g R * Ψ R * S0 R * S1 R * S2 R * R ^ 8 * (1 + Real.log R) ^ C := by
  obtain ⟨K, Ĉ, hĈ, h⟩ := h
  refine ⟨max K (Ĉ * 3), fun R hR => ?_⟩
  have hl : 0 < 1 + Real.log R := by linarith [Lib.Taylor.one_le_one_add_log hR]
  have e : ((1 + Real.log R) ^ Ĉ) ^ 3 = (1 + Real.log R) ^ (Ĉ * 3) := by
    rw [Real.rpow_mul hl.le]; norm_num
  have h1 : (1 + Real.log R) ^ (Ĉ * 3) ≤ (1 + Real.log R) ^ max K (Ĉ * 3) := logpow_mono hR (le_max_right _ _)
  have h0 := hΦ R hR
  have hR8 : (0 : ℝ) ≤ R ^ 8 := by positivity
  have hL0 : 0 ≤ (1 + Real.log R) ^ (Ĉ * 3) := logpow_nonneg R _ hR
  calc |F R| ≤ K * g R * (Ψ R * (S0 R * S1 R * S2 R)) * R ^ 8 * ((1 + Real.log R) ^ Ĉ) ^ 3 := h R hR
    _ = K * (g R * (Ψ R * (S0 R * S1 R * S2 R)) * R ^ 8) * (1 + Real.log R) ^ (Ĉ * 3) := by rw [e]; ring
    _ ≤ max K (Ĉ * 3) * (g R * (Ψ R * (S0 R * S1 R * S2 R)) * R ^ 8) * (1 + Real.log R) ^ max K (Ĉ * 3) := by
        gcongr
        · exact le_max_left _ _
    _ = _ := by ring

/-- A piece of the size `KΦR²` within `max K 0 · g Φ R⁸ L³`. -/
theorem comb_A {x K Φ R L g : ℝ} (hR : 1 ≤ R) (hΦ : 0 ≤ Φ) (hL : 1 ≤ L) (hg : R⁻¹ ^ 2 ≤ g)
    (h : |x| ≤ K * Φ * R ^ 2) : |x| ≤ max K 0 * g * Φ * R ^ 8 * L ^ 3 := by
  have hR0 : 0 < R := by linarith
  have e : R ^ 2 = R⁻¹ ^ 2 * R ^ 8 * R⁻¹ ^ 4 := by field_simp
  have h4 : R⁻¹ ^ 4 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hR0.le) (inv_le_one_of_one_le₀ hR)
  have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL
  have hg0 : 0 ≤ g := (by positivity : (0 : ℝ) ≤ R⁻¹ ^ 2).trans hg
  calc |x| ≤ K * Φ * R ^ 2 := h
    _ ≤ max K 0 * Φ * R ^ 2 := by gcongr; exact le_max_left _ _
    _ = max K 0 * Φ * (R⁻¹ ^ 2 * R ^ 8 * R⁻¹ ^ 4) := by rw [← e]
    _ ≤ max K 0 * Φ * (g * R ^ 8 * 1) := by
        have := le_max_right K 0
        gcongr
    _ ≤ max K 0 * Φ * (g * R ^ 8 * L ^ 3) := by
        have := le_max_right K 0
        gcongr
    _ = _ := by ring

/-- **Part (i).** -/
theorem part_i (hb : 1 ≤ b) (X : Lie N) {k₁ k₂ : ℕ} {V₁ : ℝ → (Fin (k₁ + 3) → JSlot N) → Fin 3 → ℝ}
    {V₂ : ℝ → (Fin (k₂ + 3) → JSlot N) → Fin 3 → ℝ} (hV₁ : IsVertex b X V₁) (hV₂ : IsVertex b X V₂)
    {L : Fin 3 → ℝ → TKer N JSite JSite} {Sz : Fin 3 → ℝ → ℝ} {Ψ : ℝ → ℝ}
    {w : ℝ → (Fin (k₁ + 3) → JSlot N) → (Fin (k₂ + 3) → JSlot N) → ℝ} {C₀ : ℝ}
    (hΨ : ∀ R, 2 ≤ R → 0 ≤ Ψ R)
    (hL : ∀ a, TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) (L a) (Sz a))
    (hw : ∀ R c₁ c₂, 2 ≤ R → |w R c₁ c₂| ≤ Ψ R * (1 + max (cfgDist b c₁) (cfgDist b c₂)) ^ C₀)
    (hsupp : ∀ R n c₁ c₂, 2 ≤ R → twoVertexSummand b (V₁ R) (V₂ R) (fun a => L a R) (w R) n (c₁, c₂) ≠ 0 →
      R - C₀ * (1 + max (cfgDist b c₁) (cfgDist b c₂)) ≤
          enorm4 (ptR (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1)) ∧
        enorm4 (ptR (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1)) ≤
          2 * R + C₀ * (1 + max (cfgDist b c₁) (cfgDist b c₂))) :
    ∃ K Ĉ : ℝ, 0 ≤ Ĉ ∧ ∀ R, 2 ≤ R →
      |twoVertexSum b (V₁ R) (V₂ R) (fun a => L a R) (w R) 2| ≤
        K * 1 * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * R ^ 8 * ((1 + Real.log R) ^ Ĉ) ^ 3 := by
  obtain ⟨KA, hA⟩ := regionA_T hb X hV₁ hV₂ hΨ hL hw hsupp
  obtain ⟨KB, Ĉ, hKB, hĈ, hB⟩ := good_I hb X hV₁ hV₂ hΨ hL hw hsupp
  refine ⟨max KA 0 + KB, Ĉ, hĈ, fun R hR => ?_⟩
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hΦ : 0 ≤ Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R) := by
    have := hΨ R hR; have := (hL 0).1 R hR; have := (hL 1).1 R hR; have := (hL 2).1 R hR; positivity
  obtain ⟨hsA, htA⟩ := hA R hR
  obtain ⟨hsB, htB⟩ := hB R hR
  rw [sum_TT hb]
  have e : (fun q : QI N b k₁ k₂ => TT b V₁ V₂ L w R 2 q) = fun q =>
      (if Gd C₀ R q then 0 else TT b V₁ V₂ L w R 2 q) + (if Gd C₀ R q then TT b V₁ V₂ L w R 2 q else 0) := by
    funext q; split_ifs <;> simp
  rw [e, hsA.tsum_add hsB]
  have hL1 := one_le_L hR hĈ
  have h1 := comb_A (g := 1) hR1 hΦ hL1 (by
    rw [inv_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hR1)) htA
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ max KA 0 * 1 * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * R ^ 8 * ((1 + Real.log R) ^ Ĉ) ^ 3 +
        KB * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * R ^ 8 * ((1 + Real.log R) ^ Ĉ) ^ 3 := add_le_add h1 htB
    _ = _ := by ring

/-- **The summands are summable.** -/
theorem summable_T (hb : 1 ≤ b) (X : Lie N) {k₁ k₂ : ℕ} {V₁ : ℝ → (Fin (k₁ + 3) → JSlot N) → Fin 3 → ℝ}
    {V₂ : ℝ → (Fin (k₂ + 3) → JSlot N) → Fin 3 → ℝ} (hV₁ : IsVertex b X V₁) (hV₂ : IsVertex b X V₂)
    {L : Fin 3 → ℝ → TKer N JSite JSite} {Sz : Fin 3 → ℝ → ℝ} {Ψ : ℝ → ℝ}
    {w : ℝ → (Fin (k₁ + 3) → JSlot N) → (Fin (k₂ + 3) → JSlot N) → ℝ} {C₀ : ℝ}
    (hΨ : ∀ R, 2 ≤ R → 0 ≤ Ψ R)
    (hL : ∀ a, TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) (L a) (Sz a))
    (hw : ∀ R c₁ c₂, 2 ≤ R → |w R c₁ c₂| ≤ Ψ R * (1 + max (cfgDist b c₁) (cfgDist b c₂)) ^ C₀)
    (hsupp : ∀ R n c₁ c₂, 2 ≤ R → twoVertexSummand b (V₁ R) (V₂ R) (fun a => L a R) (w R) n (c₁, c₂) ≠ 0 →
      R - C₀ * (1 + max (cfgDist b c₁) (cfgDist b c₂)) ≤
          enorm4 (ptR (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1)) ∧
        enorm4 (ptR (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1)) ≤
          2 * R + C₀ * (1 + max (cfgDist b c₁) (cfgDist b c₂))) :
    ∀ R : ℝ, 2 ≤ R → ∀ n, Summable fun p => |twoVertexSummand b (V₁ R) (V₂ R) (fun a => L a R) (w R) n p| := by
  obtain ⟨K, a, P, hK, ha, hT⟩ := crude_T hb X hV₁ hV₂ hΨ hL hw hsupp
  obtain ⟨M, hM, h⟩ := pieceSum (N := N) hb k₁ k₂ ha (σ := 3 * (1 + |C₀|)) (by positivity) P
  intro R hR n
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hΦ : 0 ≤ Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R) := by
    have := hΨ R hR; have := (hL 0).1 R hR; have := (hL 1).1 R hR; have := (hL 2).1 R hR; positivity
  obtain ⟨hs, -⟩ := h (fun q => TT b V₁ V₂ L w R n q) (K * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * R ^ P) R hR1
    (by positivity) (fun q => hT R hR n q) (fun q h0 => supp_y hR1 (supp_TT hb hsupp hR n q h0).2)
  exact (summable_TT_iff hb V₁ V₂ L w R n).mp hs.abs

end YMFlow.M3.Proofs.TwoVertices
