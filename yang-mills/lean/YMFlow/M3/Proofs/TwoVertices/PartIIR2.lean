module

public import YMFlow.M3.Proofs.TwoVertices.PartIIR

/-!
# l.twovertices, helper: part (ii'), the assembly

As for (ii), with the cancellation (c) at the second vertex, summed over the configurations of the second vertex
of cell point `0` shifted to the cell point `y` (the factor `p` and `V₂(·)₀` are invariant under the shift).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

variable {N : ℕ} {b : ℕ}

/-- **The cancellation at the second vertex.** -/
theorem cancel_Q3R (hb : 1 ≤ b) (X : Lie N) {k₁ k₂ : ℕ} {V₁ : ℝ → (Fin (k₁ + 3) → JSlot N) → Fin 3 → ℝ}
    {V₂ : ℝ → (Fin (k₂ + 3) → JSlot N) → Fin 3 → ℝ}
    {w : ℝ → (Fin (k₁ + 3) → JSlot N) → (Fin (k₂ + 3) → JSlot N) → ℝ}
    {f : Fin 3 → Option Dir → ℝ → Fin 3 → TwoVertices.STyp → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ}
    {C₀ R : ℝ} {p : (Fin (k₂ + 3) → JSlot N) → ℝ} {w' : Pt ℤ → (Fin (k₁ + 3) → JSlot N) → ℝ}
    (hw2 : ∀ c₁ c₂, w R c₁ c₂ = p c₂ * w' (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1) c₁)
    (hV : ∀ c, TwoVertices.cellSum0 b (V₂ R) p c = 0) (hp : TwoVertices.ShiftInv b p)
    (hV0 : ∀ (u : Pt ℤ) c, V₂ R (shiftCfg b u c) 0 = V₂ R c 0)
    (hsum : Summable fun c : Cfg0 N b (k₂ + 2) => p c.1 * V₂ R c.1 0)
    (hF : Summable fun q : QI N b k₁ k₂ =>
      if 32 * (1 + |C₀|) * cfgDist b q.1.1 ≤ R ∧ Yd R q then S0IIR b X V₁ V₂ w f R q else 0) :
    ∑' q : QI N b k₁ k₂,
      (if 32 * (1 + |C₀|) * cfgDist b q.1.1 ≤ R ∧ Yd R q then S0IIR b X V₁ V₂ w f R q else 0) = 0 := by
  refine tsum_eq_zero_of_c hF fun c₁ y => ?_
  by_cases h : 32 * (1 + |C₀|) * cfgDist b c₁.1 ≤ R ∧ (R / 2 ≤ enorm4 (ptR y) ∧ enorm4 (ptR y) ≤ 3 * R)
  · refine (tsum_congr fun c => ?_).trans (cancel_v2 hV hp hV0 y (w' (0 - y) c₁.1) (V₁ R c₁.1)
      (gIIR b X f R c₁.1 (ptR y)) 2 hsum hb)
    refine (if_pos h).trans ?_
    show w R c₁.1 (shiftCfg b y c.1) * _ = _
    rw [hw2, c₁.2, cellPt_shiftCfg hb y c, mul_comm (p _)]
    rfl
  · exact (tsum_congr fun c => if_neg h).trans tsum_zero

/-- **Part (ii').** -/
theorem part_iiR (hb : 1 ≤ b) (X : Lie N) {k₁ k₂ : ℕ} {V₁ : ℝ → (Fin (k₁ + 3) → JSlot N) → Fin 3 → ℝ}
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
    (p : ℝ → (Fin (k₂ + 3) → JSlot N) → ℝ) (w' : ℝ → Pt ℤ → (Fin (k₁ + 3) → JSlot N) → ℝ)
    (f : Fin 3 → Option Dir → ℝ → Fin 3 → TwoVertices.STyp → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ)
    (hw2 : ∀ R c₁ c₂, w R c₁ c₂ = p R c₂ * w' R (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1) c₁)
    (hpS : ∀ R, 2 ≤ R → TwoVertices.ShiftInv b (p R))
    (hp : ∀ R c₂, 2 ≤ R → |p R c₂| ≤ (1 + cfgDist b c₂) ^ C₀)
    (hf : ∀ a o τ α β, HasSizeFun (fun R j => f a o R j τ α β) (Sz a))
    (hL' : ∀ a, TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b)
      (fun R => L a R - TwoVertices.lineLeadR b X (f a) R) (fun R => Sz a R * R⁻¹))
    (hc : ∀ R, 2 ≤ R → ∀ c, TwoVertices.cellSum0 b (V₂ R) (p R) c = 0) :
    ∃ K Ĉ : ℝ, 0 ≤ Ĉ ∧ ∀ R, 2 ≤ R →
      |twoVertexSum b (V₁ R) (V₂ R) (fun a => L a R) (w R) 2| ≤
        K * R⁻¹ * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * R ^ 8 * ((1 + Real.log R) ^ Ĉ) ^ 3 := by
  obtain ⟨hinv, -, Cv, cv, hcv, hdec⟩ := id hV₂
  obtain ⟨KA, hA⟩ := regionA_T hb X hV₁ hV₂ hΨ hL hw hsupp
  obtain ⟨K, a, Cu, P, hK, ha, hCu, hE⟩ := est_IIR hb X hV₁ hV₂ hΨ hL hw hf (by simpa only [pow_one] using hL')
  obtain ⟨M₂, hM₂, hP₂⟩ := pieceSum (N := N) hb k₁ k₂ ha (σ := 3 * (1 + |C₀|)) (by positivity) P
  obtain ⟨M₄, hM₄, hP₄⟩ := regionA_sum (N := N) hb k₁ k₂ ha (σ := 3 * (1 + |C₀|)) (T₀ := 40 * (1 + |C₀|))
    (by positivity) (by positivity) (P + 4)
  refine ⟨max KA 0 + M₂ * K + M₄ * K, Cu, hCu, fun R hR => ?_⟩
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hΦ : 0 ≤ Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R) := by
    have := hΨ R hR; have := (hL 0).1 R hR; have := (hL 1).1 R hR; have := (hL 2).1 R hR; positivity
  have hLu := one_le_L hR hCu
  have hL3 : 0 ≤ ((1 + Real.log R) ^ Cu) ^ 3 := pow_nonneg (zero_le_one.trans hLu) 3
  have hε : 0 ≤ R⁻¹ := inv_nonneg.mpr (zero_le_one.trans hR1)
  have hK4 : 0 ≤ K * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * ((1 + Real.log R) ^ Cu) ^ 3 :=
    mul_nonneg (mul_nonneg hK hΦ) hL3
  have hR4 : 0 ≤ R ^ 4 := pow_nonneg (zero_le_one.trans hR1) 4
  have hZE : ∀ q : QI N b k₁ k₂, 0 ≤ (1 + qD q) ^ P * Real.exp (-(a * qD q)) := fun q =>
    mul_nonneg (pow_nonneg (by linarith [qD_nonneg q]) _) (Real.exp_nonneg _)
  have hZE' : ∀ q : QI N b k₁ k₂, 0 ≤ (1 + qD q) ^ (P + 4) * Real.exp (-(a * qD q)) := fun q =>
    mul_nonneg (pow_nonneg (by linarith [qD_nonneg q]) _) (Real.exp_nonneg _)
  obtain ⟨hs₁, ht₁⟩ := hA R hR
  obtain ⟨hs₂, ht₂⟩ := hP₂ (fun q => if Gd C₀ R q ∧ Yd R q then
      TT b V₁ V₂ L w R 2 q - S0IIR b X V₁ V₂ w f R q else 0)
    (K * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * ((1 + Real.log R) ^ Cu) ^ 3 * R ^ 4 * R⁻¹) R hR1
    (mul_nonneg (mul_nonneg hK4 hR4) hε) (fun q => by
      split_ifs with h
      · exact ((hE R hR q h.2).1 h.1)
      · rw [abs_zero]; exact mul_nonneg (mul_nonneg (mul_nonneg hK4 hR4) hε) (hZE q))
    (fun q h0 => by
      split_ifs at h0 with h
      · exact Yd_y hR1 h.2
      · exact absurd rfl h0)
  obtain ⟨hs₃, -⟩ := hP₂ (fun q => if 32 * (1 + |C₀|) * cfgDist b q.1.1 ≤ R ∧ Yd R q then
      S0IIR b X V₁ V₂ w f R q else 0)
    (K * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * ((1 + Real.log R) ^ Cu) ^ 3 * R ^ 4) R hR1
    (mul_nonneg hK4 hR4) (fun q => by
      split_ifs with h
      · exact ((hE R hR q h.2).2 h.1)
      · rw [abs_zero]; exact mul_nonneg (mul_nonneg hK4 hR4) (hZE q))
    (fun q h0 => by
      split_ifs at h0 with h
      · exact Yd_y hR1 h.2
      · exact absurd rfl h0)
  obtain ⟨hs₄, ht₄⟩ := hP₄ (fun q => if ¬ Gd C₀ R q ∧ 32 * (1 + |C₀|) * cfgDist b q.1.1 ≤ R ∧ Yd R q then
      S0IIR b X V₁ V₂ w f R q else 0)
    (K * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * ((1 + Real.log R) ^ Cu) ^ 3) R hR1 hK4 (fun q => by
      split_ifs with h
      · exact ((hE R hR q h.2.2).2 h.2.1).trans
          (mono_PE P hK4 hR1 (by linarith [qD_nonneg q]) (Real.exp_nonneg _))
      · rw [abs_zero]
        exact mul_nonneg (mul_nonneg hK4 (pow_nonneg (zero_le_one.trans hR1) _)) (hZE' q))
    (fun q h0 => by
      split_ifs at h0 with h
      · exact ⟨not_Gd h.1, Yd_y hR1 h.2.2⟩
      · exact absurd rfl h0)
  have hsum0 := summable_pV (G := fun _ => (1 : ℝ)) (Mg := 1) hb X hcv (hdec R hR)
    (fun c => hp R c hR) (fun _ => le_of_eq abs_one)
  have hsum : Summable fun c : Cfg0 N b (k₂ + 2) => p R c.1 * V₂ R c.1 0 := by
    simpa only [mul_one] using hsum0
  have hV0 : ∀ (u : Pt ℤ) c, V₂ R (shiftCfg b u c) 0 = V₂ R c 0 := fun u c => by
    have h := hinv R hR u c 0
    exact (vertexFrame_zero X _ _).symm.trans (h.trans (vertexFrame_zero X _ _))
  have h0₃ := cancel_Q3R hb X (V₁ := V₁) (f := f) (C₀ := C₀) (hw2 R) (hc R hR) (hpS R hR) hV0 hsum hs₃
  rw [sum_TT hb, sum_decomp (fun q h0 hG => Gd_Y hG (supp_TT hb hsupp hR 2 q h0)) (fun q hG => hG.2.1)
    hs₁ hs₂ hs₃ hs₄, h0₃, add_zero]
  have h₁ := comb_A (g := R⁻¹) hR1 hΦ hLu (inv_sq_le hR1) ht₁
  have h₄ : |∑' q : QI N b k₁ k₂, (if ¬ Gd C₀ R q ∧ 32 * (1 + |C₀|) * cfgDist b q.1.1 ≤ R ∧ Yd R q then
      S0IIR b X V₁ V₂ w f R q else 0)| ≤ M₄ * (K * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) *
        ((1 + Real.log R) ^ Cu) ^ 3) * (R⁻¹ * R ^ 8) :=
    ht₄.trans (mul_le_mul_of_nonneg_left (r2_le hR1) (mul_nonneg hM₄ hK4))
  exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (add3_alg h₁ ht₂ h₄)

end YMFlow.M3.Proofs.TwoVertices
