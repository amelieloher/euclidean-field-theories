module

public import YMFlow.M3.Proofs.TwoVertices.PartIII3

/-!
# l.twovertices, helper: part (iii), the bound
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

variable {N : ℕ} {b : ℕ}

/-- **Part (iii).** -/
theorem part_iii (hb : 1 ≤ b) (X : Lie N) {k₁ k₂ : ℕ} {V₁ : ℝ → (Fin (k₁ + 3) → JSlot N) → Fin 3 → ℝ}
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
          2 * R + C₀ * (1 + max (cfgDist b c₁) (cfgDist b c₂)))
    (p₁ : ℝ → (Fin (k₁ + 3) → JSlot N) → ℝ) (p₂ : ℝ → (Fin (k₂ + 3) → JSlot N) → ℝ) (w' : ℝ → Pt ℤ → ℝ)
    (f : Fin 3 → Option Dir → Option Dir → ℝ → Fin 3 → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ)
    (hw3 : ∀ R c₁ c₂, w R c₁ c₂ = p₁ R c₁ * p₂ R c₂ * w' R (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1))
    (hpS : ∀ R, 2 ≤ R → TwoVertices.ShiftInv b (p₂ R))
    (hp₁ : ∀ R c₁, 2 ≤ R → |p₁ R c₁| ≤ (1 + cfgDist b c₁) ^ C₀)
    (hp₂ : ∀ R c₂, 2 ≤ R → |p₂ R c₂| ≤ (1 + cfgDist b c₂) ^ C₀)
    (hf : ∀ a o o' α β, HasSizeFun (fun R j => f a o o' R j α β) (Sz a))
    (hL' : ∀ a, TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b)
      (fun R => L a R - TwoVertices.lineLead2 b X (f a) R) (fun R => Sz a R * R⁻¹ ^ 2))
    (hc₁ : ∀ R, 2 ≤ R → ∀ c, TwoVertices.cellSum0 b (V₁ R) (p₁ R) c = 0)
    (hc₂ : ∀ R, 2 ≤ R → ∀ c, TwoVertices.cellSum0 b (V₂ R) (p₂ R) c = 0) :
    ∃ K Ĉ : ℝ, 0 ≤ Ĉ ∧ ∀ R, 2 ≤ R →
      |twoVertexSum b (V₁ R) (V₂ R) (fun a => L a R) (w R) 2| ≤
        K * R⁻¹ ^ 2 * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * R ^ 8 * ((1 + Real.log R) ^ Ĉ) ^ 3 := by
  obtain ⟨-, -, Cv₁, cv₁, hcv₁, hdec₁⟩ := id hV₁
  obtain ⟨hinv, -, Cv₂, cv₂, hcv₂, hdec₂⟩ := id hV₂
  obtain ⟨KA, hA⟩ := regionA_T hb X hV₁ hV₂ hΨ hL hw hsupp
  obtain ⟨K, a, Cu, P, hK, ha, hCu, hE⟩ := est_III hb X hV₁ hV₂ hΨ hL hw hf hL'
  obtain ⟨M₂, hM₂, hP₂⟩ := pieceSum (N := N) hb k₁ k₂ ha (σ := 3 * (1 + |C₀|)) (by positivity) P
  obtain ⟨M₄, hM₄, hP₄⟩ := regionA_sum (N := N) hb k₁ k₂ ha (σ := 3 * (1 + |C₀|)) (T₀ := 40 * (1 + |C₀|))
    (by positivity) (by positivity) (P + 4)
  refine ⟨max KA 0 + M₂ * K + 3 * (M₄ * K), Cu, hCu, fun R hR => ?_⟩
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hΦ : 0 ≤ (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) := by
    have := hΨ R hR; have := (hL 0).1 R hR; have := (hL 1).1 R hR; have := (hL 2).1 R hR; positivity
  have hLu := one_le_L hR hCu
  have hL3 : 0 ≤ ((1 + Real.log R) ^ Cu) ^ 3 := pow_nonneg (zero_le_one.trans hLu) 3
  have hε2 : 0 ≤ R⁻¹ ^ 2 := pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hR1)) 2
  have hK4 : 0 ≤ K * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * ((1 + Real.log R) ^ Cu) ^ 3 := mul_nonneg (mul_nonneg hK hΦ) hL3
  have hR4 : 0 ≤ R ^ 4 := pow_nonneg (zero_le_one.trans hR1) 4
  have hZE : ∀ q : QI N b k₁ k₂, 0 ≤ (1 + qD q) ^ P * Real.exp (-(a * qD q)) := fun q =>
    mul_nonneg (pow_nonneg (by linarith [qD_nonneg q]) _) (Real.exp_nonneg _)
  have hZE' : ∀ q : QI N b k₁ k₂, 0 ≤ (1 + qD q) ^ (P + 4) * Real.exp (-(a * qD q)) := fun q =>
    mul_nonneg (pow_nonneg (by linarith [qD_nonneg q]) _) (Real.exp_nonneg _)
  have hZ1 : ∀ q : QI N b k₁ k₂, 1 ≤ 1 + qD q := fun q => by linarith [qD_nonneg q]
  have hRP : 0 ≤ R ^ (P + 4) := pow_nonneg (zero_le_one.trans hR1) _
  obtain ⟨hs₁, ht₁⟩ := hA R hR
  -- the mixed difference
  obtain ⟨hs₂, ht₂⟩ := hP₂ (fun q => if Gd C₀ R q ∧ Yd R q then TT b V₁ V₂ L w R 2 q - S10 b X V₁ V₂ w f R q -
      S01 b X V₁ V₂ w f R q + S00 b X V₁ V₂ w f R q else 0)
    (K * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * ((1 + Real.log R) ^ Cu) ^ 3 * R ^ 4 * R⁻¹ ^ 2) R hR1 (mul_nonneg (mul_nonneg hK4 hR4) hε2) (fun q => by
      split_ifs with h
      · exact (hE R hR q h.2).1 h.1
      · rw [abs_zero]; exact mul_nonneg (mul_nonneg (mul_nonneg hK4 hR4) hε2) (hZE q))
    (fun q h0 => by
      split_ifs at h0 with h
      · exact Yd_y hR1 h.2
      · exact absurd rfl h0)
  -- the pieces which cancel
  obtain ⟨hs₃, -⟩ := hP₂ (fun q => if 32 * (1 + |C₀|) * cfgDist b q.1.1 ≤ R ∧ Yd R q then
      S10 b X V₁ V₂ w f R q else 0)
    (K * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * ((1 + Real.log R) ^ Cu) ^ 3 * R ^ 4) R hR1 (mul_nonneg hK4 hR4) (fun q => by
      split_ifs with h
      · exact (hE R hR q h.2).2.1 h.1
      · rw [abs_zero]; exact mul_nonneg (mul_nonneg hK4 hR4) (hZE q))
    (fun q h0 => by
      split_ifs at h0 with h
      · exact Yd_y hR1 h.2
      · exact absurd rfl h0)
  obtain ⟨hs₅, -⟩ := hP₂ (fun q => if 32 * (1 + |C₀|) * cfgDist b q.2.2.1 ≤ R ∧ Yd R q then
      S01 b X V₁ V₂ w f R q else 0)
    (K * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * ((1 + Real.log R) ^ Cu) ^ 3 * R ^ 4) R hR1 (mul_nonneg hK4 hR4) (fun q => by
      split_ifs with h
      · exact (hE R hR q h.2).2.2.1 h.1
      · rw [abs_zero]; exact mul_nonneg (mul_nonneg hK4 hR4) (hZE q))
    (fun q h0 => by
      split_ifs at h0 with h
      · exact Yd_y hR1 h.2
      · exact absurd rfl h0)
  obtain ⟨hs₇, -⟩ := hP₂ (fun q => if Yd R q then S00 b X V₁ V₂ w f R q else 0)
    (K * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * ((1 + Real.log R) ^ Cu) ^ 3 * R ^ 4) R hR1 (mul_nonneg hK4 hR4) (fun q => by
      split_ifs with h
      · exact (hE R hR q h).2.2.2
      · rw [abs_zero]; exact mul_nonneg (mul_nonneg hK4 hR4) (hZE q))
    (fun q h0 => by
      split_ifs at h0 with h
      · exact Yd_y hR1 h
      · exact absurd rfl h0)
  -- the pieces away from the small pairs
  obtain ⟨hs₄, ht₄⟩ := hP₄ (fun q => if ¬ Gd C₀ R q ∧ 32 * (1 + |C₀|) * cfgDist b q.1.1 ≤ R ∧ Yd R q then
      S10 b X V₁ V₂ w f R q else 0) (K * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * ((1 + Real.log R) ^ Cu) ^ 3) R hR1 hK4 (fun q => by
      split_ifs with h
      · exact ((hE R hR q h.2.2).2.1 h.2.1).trans (mono_PE P hK4 hR1 (hZ1 q) (Real.exp_nonneg _))
      · rw [abs_zero]; exact mul_nonneg (mul_nonneg hK4 hRP) (hZE' q))
    (fun q h0 => by
      split_ifs at h0 with h
      · exact ⟨not_Gd h.1, Yd_y hR1 h.2.2⟩
      · exact absurd rfl h0)
  obtain ⟨hs₆, ht₆⟩ := hP₄ (fun q => if ¬ Gd C₀ R q ∧ 32 * (1 + |C₀|) * cfgDist b q.2.2.1 ≤ R ∧ Yd R q then
      S01 b X V₁ V₂ w f R q else 0) (K * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * ((1 + Real.log R) ^ Cu) ^ 3) R hR1 hK4 (fun q => by
      split_ifs with h
      · exact ((hE R hR q h.2.2).2.2.1 h.2.1).trans (mono_PE P hK4 hR1 (hZ1 q) (Real.exp_nonneg _))
      · rw [abs_zero]; exact mul_nonneg (mul_nonneg hK4 hRP) (hZE' q))
    (fun q h0 => by
      split_ifs at h0 with h
      · exact ⟨not_Gd h.1, Yd_y hR1 h.2.2⟩
      · exact absurd rfl h0)
  obtain ⟨hs₈, ht₈⟩ := hP₄ (fun q => if ¬ Gd C₀ R q ∧ Yd R q then
      S00 b X V₁ V₂ w f R q else 0) (K * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * ((1 + Real.log R) ^ Cu) ^ 3) R hR1 hK4 (fun q => by
      split_ifs with h
      · exact ((hE R hR q h.2).2.2.2).trans (mono_PE P hK4 hR1 (hZ1 q) (Real.exp_nonneg _))
      · rw [abs_zero]; exact mul_nonneg (mul_nonneg hK4 hRP) (hZE' q))
    (fun q h0 => by
      split_ifs at h0 with h
      · exact ⟨not_Gd h.1, Yd_y hR1 h.2⟩
      · exact absurd rfl h0)
  -- the cancellations
  have hsum₁0 := summable_pV (G := fun _ => (1 : ℝ)) (Mg := 1) hb X hcv₁ (hdec₁ R hR)
    (fun c => hp₁ R c hR) (fun _ => le_of_eq abs_one)
  have hsum₁ : Summable fun c : Cfg0 N b (k₁ + 2) => p₁ R c.1 * V₁ R c.1 0 := by
    simpa only [mul_one] using hsum₁0
  have hsum₂0 := summable_pV (G := fun _ => (1 : ℝ)) (Mg := 1) hb X hcv₂ (hdec₂ R hR)
    (fun c => hp₂ R c hR) (fun _ => le_of_eq abs_one)
  have hsum₂ : Summable fun c : Cfg0 N b (k₂ + 2) => p₂ R c.1 * V₂ R c.1 0 := by
    simpa only [mul_one] using hsum₂0
  have hV0 : ∀ (u : Pt ℤ) c, V₂ R (shiftCfg b u c) 0 = V₂ R c 0 := fun u c => by
    have h := hinv R hR u c 0
    exact (vertexFrame_zero X _ _).symm.trans (h.trans (vertexFrame_zero X _ _))
  have z₃ := cancel_S10 hb X (V₁ := V₁) (f := f) (C₀ := C₀) (hw3 R) (hc₂ R hR) (hpS R hR) hV0 hsum₂ hs₃
  have z₅ := cancel_S01 hb X (V₂ := V₂) (f := f) (C₀ := C₀) (hw3 R) (hc₁ R hR) hsum₁ hs₅
  have z₇ := cancel_S00 hb X (V₂ := V₂) (f := f) (hw3 R) (hc₁ R hR) hsum₁ hs₇
  rw [sum_TT hb, sum_decomp3 (fun q h0 hG => Gd_Y hG (supp_TT hb hsupp hR 2 q h0)) (fun q hG => hG.2.1)
    (fun q hG => hG.2.2) hs₁ hs₂ hs₃ hs₄ hs₅ hs₆ hs₇ hs₈ z₃ z₅ z₇]
  have h₁ := comb_A (g := R⁻¹ ^ 2) hR1 hΦ hLu le_rfl ht₁
  have hr := r2_le2 hR1
  have hM4K : 0 ≤ M₄ * (K * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * ((1 + Real.log R) ^ Cu) ^ 3) := mul_nonneg hM₄ hK4
  exact (abs5_le _ _ _ _ _).trans (add5_alg h₁ ht₂ (ht₄.trans (mul_le_mul_of_nonneg_left hr hM4K))
    (ht₆.trans (mul_le_mul_of_nonneg_left hr hM4K)) (ht₈.trans (mul_le_mul_of_nonneg_left hr hM4K)))

end YMFlow.M3.Proofs.TwoVertices
