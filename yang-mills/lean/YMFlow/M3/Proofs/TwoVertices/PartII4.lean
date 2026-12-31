module

public import YMFlow.M3.Proofs.TwoVertices.PartII3

/-!
# l.twovertices, helper: part (ii), the assembly

`T = 1_{¬G} T + 1_{G∩Y}(T - S₀) + 1_{Sm∩Y} S₀ - 1_{¬G∩Sm∩Y} S₀`; the third sum vanishes by the cancellation (c) at
the first vertex (summed over the configurations of the first vertex), the others are estimated by `est_II`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

variable {N : ℕ} {b : ℕ}

/-- **The four pieces.** -/
theorem sum_decomp {ι : Type*} {T S : ι → ℝ} {G Y Sm : ι → Prop} [DecidablePred G] [DecidablePred Y]
    [DecidablePred Sm] (hTY : ∀ i, T i ≠ 0 → G i → Y i) (hGS : ∀ i, G i → Sm i)
    (h1 : Summable fun i => if G i then 0 else T i) (h2 : Summable fun i => if G i ∧ Y i then T i - S i else 0)
    (h3 : Summable fun i => if Sm i ∧ Y i then S i else 0)
    (h4 : Summable fun i => if ¬ G i ∧ Sm i ∧ Y i then S i else 0) :
    ∑' i, T i = (∑' i, if G i then 0 else T i) + (∑' i, if G i ∧ Y i then T i - S i else 0) +
      (∑' i, if Sm i ∧ Y i then S i else 0) - ∑' i, if ¬ G i ∧ Sm i ∧ Y i then S i else 0 := by
  rw [← h1.tsum_add h2, ← (h1.add h2).tsum_add h3, ← ((h1.add h2).add h3).tsum_sub h4]
  refine tsum_congr fun i => ?_
  by_cases hG : G i
  · have hS := hGS i hG
    by_cases hY : Y i
    · simp [hG, hY, hS]
    · have hT : T i = 0 := by
        by_contra h; exact hY (hTY i h hG)
      simp [hG, hY, hT]
  · by_cases hS : Sm i <;> by_cases hY : Y i <;> simp [hG, hY, hS]

theorem mono_PE {K R Z E : ℝ} (P : ℕ) (hK : 0 ≤ K) (hR : 1 ≤ R) (hZ : 1 ≤ Z) (hE : 0 ≤ E) :
    K * R ^ 4 * (Z ^ P * E) ≤ K * R ^ (P + 4) * (Z ^ (P + 4) * E) := by
  have h1 : R ^ 4 ≤ R ^ (P + 4) := pow_le_pow_right₀ hR (by omega)
  have h2 : Z ^ P ≤ Z ^ (P + 4) := pow_le_pow_right₀ hZ (by omega)
  gcongr

theorem r2_le {R : ℝ} (hR : 1 ≤ R) : R ^ 2 ≤ R⁻¹ * R ^ 8 := by
  have h0 : R ≠ 0 := by positivity
  have e : R⁻¹ * R ^ 8 = R ^ 7 := by field_simp
  rw [e]; exact pow_le_pow_right₀ hR (by norm_num)

theorem inv_sq_le {R : ℝ} (hR : 1 ≤ R) : R⁻¹ ^ 2 ≤ R⁻¹ :=
  pow_le_of_le_one (inv_nonneg.mpr (zero_le_one.trans hR)) (inv_le_one_of_one_le₀ hR) two_ne_zero

theorem add3_alg {a K M₂ M₄ g Φ R L x₁ x₂ x₃ : ℝ} (h1 : x₁ ≤ a * g * Φ * R ^ 8 * L)
    (h2 : x₂ ≤ M₂ * (K * Φ * L * R ^ 4 * g) * R ^ 4) (h3 : x₃ ≤ M₄ * (K * Φ * L) * (g * R ^ 8)) :
    x₁ + x₂ + x₃ ≤ (a + M₂ * K + M₄ * K) * g * Φ * R ^ 8 * L := by
  have e2 : M₂ * (K * Φ * L * R ^ 4 * g) * R ^ 4 = M₂ * K * g * Φ * R ^ 8 * L := by ring
  have e3 : M₄ * (K * Φ * L) * (g * R ^ 8) = M₄ * K * g * Φ * R ^ 8 * L := by ring
  have e : (a + M₂ * K + M₄ * K) * g * Φ * R ^ 8 * L =
      a * g * Φ * R ^ 8 * L + M₂ * K * g * Φ * R ^ 8 * L + M₄ * K * g * Φ * R ^ 8 * L := by ring
  rw [e]; rw [e2] at h2; rw [e3] at h3
  exact add_le_add (add_le_add h1 h2) h3

/-- **The cancellation at the first vertex.** -/
theorem cancel_Q3 (hb : 1 ≤ b) (X : Lie N) {k₁ k₂ : ℕ} {V₁ : ℝ → (Fin (k₁ + 3) → JSlot N) → Fin 3 → ℝ}
    {V₂ : ℝ → (Fin (k₂ + 3) → JSlot N) → Fin 3 → ℝ}
    {w : ℝ → (Fin (k₁ + 3) → JSlot N) → (Fin (k₂ + 3) → JSlot N) → ℝ}
    {f : Fin 3 → Option Dir → ℝ → Fin 3 → TwoVertices.STyp → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ}
    {C₀ R : ℝ} {p : (Fin (k₁ + 3) → JSlot N) → ℝ} {w' : Pt ℤ → (Fin (k₂ + 3) → JSlot N) → ℝ}
    (hw2 : ∀ c₁ c₂, w R c₁ c₂ = p c₁ * w' (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1) c₂)
    (hV : ∀ c, TwoVertices.cellSum0 b (V₁ R) p c = 0)
    (hsum : Summable fun c : Cfg0 N b (k₁ + 2) => p c.1 * V₁ R c.1 0)
    (hF : Summable fun q : QI N b k₁ k₂ =>
      if 32 * (1 + |C₀|) * cfgDist b q.2.2.1 ≤ R ∧ Yd R q then S0II b X V₁ V₂ w f R q else 0) :
    ∑' q : QI N b k₁ k₂,
      (if 32 * (1 + |C₀|) * cfgDist b q.2.2.1 ≤ R ∧ Yd R q then S0II b X V₁ V₂ w f R q else 0) = 0 := by
  refine tsum_eq_zero_of_c₁ hF fun pr => ?_
  by_cases h : 32 * (1 + |C₀|) * cfgDist b pr.2.1 ≤ R ∧ (R / 2 ≤ enorm4 (ptR pr.1) ∧ enorm4 (ptR pr.1) ≤ 3 * R)
  · refine (tsum_congr fun c₁ => ?_).trans (cancel_v1 hV (w' (0 - pr.1) (shiftCfg b pr.1 pr.2.1))
      (V₂ R (shiftCfg b pr.1 pr.2.1)) (gII b X f R (shiftCfg b pr.1 pr.2.1)) 2 hsum hb)
    refine (if_pos h).trans ?_
    show w R c₁.1 (shiftCfg b pr.1 pr.2.1) * _ = _
    rw [hw2, c₁.2, cellPt_shiftCfg hb pr.1 pr.2, mul_comm (p c₁.1)]
    rfl
  · exact (tsum_congr fun c₁ => if_neg h).trans tsum_zero

/-- **Part (ii).** -/
theorem part_ii (hb : 1 ≤ b) (X : Lie N) {k₁ k₂ : ℕ} {V₁ : ℝ → (Fin (k₁ + 3) → JSlot N) → Fin 3 → ℝ}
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
    (p : ℝ → (Fin (k₁ + 3) → JSlot N) → ℝ) (w' : ℝ → Pt ℤ → (Fin (k₂ + 3) → JSlot N) → ℝ)
    (f : Fin 3 → Option Dir → ℝ → Fin 3 → TwoVertices.STyp → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ)
    (hw2 : ∀ R c₁ c₂, w R c₁ c₂ = p R c₁ * w' R (sCellPt b (c₁ 0).1 - sCellPt b (c₂ 0).1) c₂)
    (hp : ∀ R c₁, 2 ≤ R → |p R c₁| ≤ (1 + cfgDist b c₁) ^ C₀)
    (hf : ∀ a o τ α β, HasSizeFun (fun R j => f a o R j τ α β) (Sz a))
    (hL' : ∀ a, TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b)
      (fun R => L a R - TwoVertices.lineLead b X (f a) R) (fun R => Sz a R * R⁻¹))
    (hc : ∀ R, 2 ≤ R → ∀ c, TwoVertices.cellSum0 b (V₁ R) (p R) c = 0) :
    ∃ K Ĉ : ℝ, 0 ≤ Ĉ ∧ ∀ R, 2 ≤ R →
      |twoVertexSum b (V₁ R) (V₂ R) (fun a => L a R) (w R) 2| ≤
        K * R⁻¹ * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * R ^ 8 * ((1 + Real.log R) ^ Ĉ) ^ 3 := by
  obtain ⟨-, -, Cv, cv, hcv, hdec⟩ := id hV₁
  obtain ⟨KA, hA⟩ := regionA_T hb X hV₁ hV₂ hΨ hL hw hsupp
  obtain ⟨K, a, Cu, P, hK, ha, hCu, hE⟩ := est_II hb X hV₁ hV₂ hΨ hL hw hf (by simpa only [pow_one] using hL')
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
      TT b V₁ V₂ L w R 2 q - S0II b X V₁ V₂ w f R q else 0)
    (K * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * ((1 + Real.log R) ^ Cu) ^ 3 * R ^ 4 * R⁻¹) R hR1
    (mul_nonneg (mul_nonneg hK4 hR4) hε) (fun q => by
      split_ifs with h
      · exact ((hE R hR q h.2).1 h.1)
      · rw [abs_zero]; exact mul_nonneg (mul_nonneg (mul_nonneg hK4 hR4) hε) (hZE q))
    (fun q h0 => by
      split_ifs at h0 with h
      · exact Yd_y hR1 h.2
      · exact absurd rfl h0)
  obtain ⟨hs₃, -⟩ := hP₂ (fun q => if 32 * (1 + |C₀|) * cfgDist b q.2.2.1 ≤ R ∧ Yd R q then
      S0II b X V₁ V₂ w f R q else 0)
    (K * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * ((1 + Real.log R) ^ Cu) ^ 3 * R ^ 4) R hR1
    (mul_nonneg hK4 hR4) (fun q => by
      split_ifs with h
      · exact ((hE R hR q h.2).2 h.1)
      · rw [abs_zero]; exact mul_nonneg (mul_nonneg hK4 hR4) (hZE q))
    (fun q h0 => by
      split_ifs at h0 with h
      · exact Yd_y hR1 h.2
      · exact absurd rfl h0)
  obtain ⟨hs₄, ht₄⟩ := hP₄ (fun q => if ¬ Gd C₀ R q ∧ 32 * (1 + |C₀|) * cfgDist b q.2.2.1 ≤ R ∧ Yd R q then
      S0II b X V₁ V₂ w f R q else 0)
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
  have hsum : Summable fun c : Cfg0 N b (k₁ + 2) => p R c.1 * V₁ R c.1 0 := by
    simpa only [mul_one] using hsum0
  have h0₃ := cancel_Q3 hb X (V₂ := V₂) (f := f) (C₀ := C₀) (hw2 R) (hc R hR) hsum hs₃
  rw [sum_TT hb, sum_decomp (fun q h0 hG => Gd_Y hG (supp_TT hb hsupp hR 2 q h0)) (fun q hG => hG.2.2)
    hs₁ hs₂ hs₃ hs₄, h0₃, add_zero]
  have h₁ := comb_A (g := R⁻¹) hR1 hΦ hLu (inv_sq_le hR1) ht₁
  have h₄ : |∑' q : QI N b k₁ k₂, (if ¬ Gd C₀ R q ∧ 32 * (1 + |C₀|) * cfgDist b q.2.2.1 ≤ R ∧ Yd R q then
      S0II b X V₁ V₂ w f R q else 0)| ≤ M₄ * (K * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) *
        ((1 + Real.log R) ^ Cu) ^ 3) * (R⁻¹ * R ^ 8) :=
    ht₄.trans (mul_le_mul_of_nonneg_left (r2_le hR1) (mul_nonneg hM₄ hK4))
  exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (add3_alg h₁ ht₂ h₄)

end YMFlow.M3.Proofs.TwoVertices
