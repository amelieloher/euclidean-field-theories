module

public import YMFlow.M3.Proofs.TwoVertices.Crude
import YMFlow.Lib.Misc.Misc06
import YMFlow.Lib.Taylor.Taylor06

/-!
# l.twovertices, helper: the crude bound of the summand

`|T(q)| ≤ KΨS₁S₂S₃R^P(1+D)^Pe^{-aD}` at every pair, with the lines by their crude bound `C S (R + |x|)^C`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

variable {N : ℕ} {b : ℕ}

/-- The crude bound of a line at a pair. -/
theorem line_q {k₁ k₂ : ℕ} (hb : 1 ≤ b) {L : TKer N JSite JSite} {KL S R σ : ℝ} {PL : ℕ} (hR : 1 ≤ R) (hσ : 0 ≤ σ)
    (hKL : 0 ≤ KL) (hS : 0 ≤ S)
    (hL : ∀ (n : Fin 3) (s s' : JSite) (α β : LieIdx N), |L n s s' α β| ≤ KL * S *
        (R + enorm4 ((jointSiteSites b).pos s) + enorm4 ((jointSiteSites b).pos s')) ^ PL)
    (q : QI N b k₁ k₂) (hy : enorm4 (ptR q.2.1) ≤ σ * R * (1 + qD q)) (r₁ : Fin (k₁ + 3)) (r₂ : Fin (k₂ + 3))
    (j : Fin 3) :
    |L.lab j (q.1.1 r₁) (cB q r₂)| ≤ (KL * (σ + 3) ^ PL * R ^ PL) * S * (1 + qD q) ^ PL * R ^ (j : ℕ) := by
  have hD := qD_nonneg q
  have h1 : enorm4 ((jointSiteSites b).pos (q.1.1 r₁).1) ≤ qD q :=
    (enorm4_pos_le q.1 r₁).trans (by unfold qD; linarith [cfgDist_nonneg (b := b) q.2.2.1])
  have h2 : enorm4 ((jointSiteSites b).pos (cB q r₂).1) ≤ qD q + σ * R * (1 + qD q) := by
    have e : (jointSiteSites b).pos (cB q r₂).1 =
        ((jointSiteSites b).pos (cB q r₂).1 - ptR q.2.1) + ptR q.2.1 := by abel
    rw [e]
    refine (Lib.Taylor.enorm4_add_le _ _).trans (add_le_add ?_ hy)
    exact (pos_c₂_le hb q.2.1 q.2.2 r₂).trans (by unfold qD; linarith [cfgDist_nonneg (b := b) q.1.1])
  have h3 : R + enorm4 ((jointSiteSites b).pos (q.1.1 r₁).1) + enorm4 ((jointSiteSites b).pos (cB q r₂).1) ≤
      (σ + 3) * R * (1 + qD q) := by
    have : qD q ≤ R * (1 + qD q) := by nlinarith
    nlinarith
  have h4 := hL j (q.1.1 r₁).1 (cB q r₂).1 (q.1.1 r₁).2 (cB q r₂).2
  have g1 := Lib.Misc.enorm4_nonneg ((jointSiteSites b).pos (q.1.1 r₁).1)
  have g2 := Lib.Misc.enorm4_nonneg ((jointSiteSites b).pos (cB q r₂).1)
  have h5 : (R + enorm4 ((jointSiteSites b).pos (q.1.1 r₁).1) + enorm4 ((jointSiteSites b).pos (cB q r₂).1)) ^ PL ≤
      ((σ + 3) * R * (1 + qD q)) ^ PL := pow_le_pow_left₀ (by linarith) h3 _
  have h6 : (1 : ℝ) ≤ R ^ (j : ℕ) := one_le_pow₀ hR
  calc |L.lab j (q.1.1 r₁) (cB q r₂)| ≤ KL * S * ((σ + 3) * R * (1 + qD q)) ^ PL :=
        h4.trans (mul_le_mul_of_nonneg_left h5 (mul_nonneg hKL hS))
    _ = (KL * (σ + 3) ^ PL * R ^ PL) * S * (1 + qD q) ^ PL * 1 := by rw [mul_pow, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)

/-- **The crude bound of the summand.** -/
theorem crude_T (hb : 1 ≤ b) (X : Lie N) {k₁ k₂ : ℕ} {V₁ : ℝ → (Fin (k₁ + 3) → JSlot N) → Fin 3 → ℝ}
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
    ∃ (K a : ℝ) (P : ℕ), 0 ≤ K ∧ 0 < a ∧ ∀ R : ℝ, 2 ≤ R → ∀ (n : Fin 3) (q : QI N b k₁ k₂),
      |TT b V₁ V₂ L w R n q| ≤
        K * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * R ^ P * ((1 + qD q) ^ P * Real.exp (-(a * qD q))) := by
  obtain ⟨-, -, Cv₁, cv₁, hcv₁, hV₁'⟩ := hV₁
  obtain ⟨-, -, Cv₂, cv₂, hcv₂, hV₂'⟩ := hV₂
  obtain ⟨KL, PL, hKL, hLc⟩ := lines_crude X hL
  set σ : ℝ := 3 * (1 + |C₀|) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  set P₀ := ⌈max C₀ 0⌉₊
  set K₁ := KV N X k₁ * max Cv₁ 0 * ((k₁ : ℝ) + 4) ^ 2
  set K₂ := KV N X k₂ * max Cv₂ 0 * (1 + ((k₂ : ℝ) + 3) * (σ + 1)) ^ 2
  have hK₁ : 0 ≤ K₁ := mul_nonneg (mul_nonneg (KV_nonneg X k₁) (le_max_right _ _)) (by positivity)
  have hK₂ : 0 ≤ K₂ := mul_nonneg (mul_nonneg (KV_nonneg X k₂) (le_max_right _ _)) (by positivity)
  set K' := KL * (σ + 3) ^ PL
  have hK' : 0 ≤ K' := mul_nonneg hKL (by positivity)
  set P := P₀ + 2 * 4 + 3 * PL + 2
  refine ⟨3 ^ 5 * 9 ^ 5 * K₁ * K₂ * K' ^ 3, min cv₁ cv₂, P, by positivity, lt_min hcv₁ hcv₂,
    fun R hR n q => ?_⟩
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hSz : ∀ a, 0 ≤ Sz a R := fun a => (hL a).1 R hR
  have hD := qD_nonneg q
  have hZ : 1 ≤ 1 + qD q := by linarith
  set E := Real.exp (-(min cv₁ cv₂ * qD q))
  have hΨR := hΨ R hR
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hS0 := hSz 0
  have hS1 := hSz 1
  have hS2 := hSz 2
  by_cases h0 : TT b V₁ V₂ L w R n q = 0
  · rw [h0, abs_zero]; positivity
  have hs := supp_TT hb hsupp hR n q h0
  have hy : enorm4 (ptR q.2.1) ≤ σ * R * (1 + qD q) := supp_y hR1 hs.2
  have hv1 := vtx1_q X (hV₁' R hR) hR1 q
  have hv2 := vtx2_q hb X (hV₂' R hR) hR1 hσ0 q hy
  have hl : ∀ (a : Fin 3) (r₁ : Fin (k₁ + 3)) (r₂ : Fin (k₂ + 3)) (j : Fin 3),
      |(L a R).lab j (q.1.1 r₁) (cB q r₂)| ≤ (K' * R ^ PL) * Sz a R * (1 + qD q) ^ PL * R ^ (j : ℕ) :=
    fun a r₁ r₂ j => line_q hb hR1 hσ0 hKL (hSz a) (hLc R hR a) q hy r₁ r₂ j
  set A0 := K₁ * ((1 + qD q) ^ 4 * Real.exp (-(cv₁ * cfgDist b q.1.1)))
  set A1 := K₂ * ((1 + qD q) ^ 4 * Real.exp (-(cv₂ * cfgDist b q.2.2.1)))
  set A2 := (K' * R ^ PL) * Sz 0 R * (1 + qD q) ^ PL
  set A3 := (K' * R ^ PL) * Sz 1 R * (1 + qD q) ^ PL
  set A4 := (K' * R ^ PL) * Sz 2 R * (1 + qD q) ^ PL
  have hA0 : 0 ≤ A0 := mul_nonneg hK₁ (mul_nonneg (by positivity) (Real.exp_nonneg _))
  have hA1 : 0 ≤ A1 := mul_nonneg hK₂ (mul_nonneg (by positivity) (Real.exp_nonneg _))
  have hA2 : 0 ≤ A2 := mul_nonneg (mul_nonneg (by positivity) hS0) (by positivity)
  have hA3 : 0 ≤ A3 := mul_nonneg (mul_nonneg (by positivity) hS1) (by positivity)
  have hA4 : 0 ≤ A4 := mul_nonneg (mul_nonneg (by positivity) hS2) (by positivity)
  have hcp := coefProd_le (ρ := R) (A := ![A0, A1, A2, A3, A4]) (f := ![V₁ R q.1.1, V₂ R (cB q),
      fun m => (L 0 R).lab m (q.1.1 0) (cB q 0), fun m => (L 1 R).lab m (q.1.1 1) (cB q 1),
      fun m => (L 2 R).lab m (q.1.1 2) (cB q 2)]) (by linarith) (fun k j => by
    fin_cases k
    · exact hv1 j
    · exact hv2 j
    · exact hl 0 0 0 j
    · exact hl 1 1 1 j
    · exact hl 2 2 2 j) n
  rw [prod_five] at hcp
  have hw' := wt_q hb q (hw R q.1.1 (cB q) hR)
  have hEE : Real.exp (-(cv₁ * cfgDist b q.1.1)) * Real.exp (-(cv₂ * cfgDist b q.2.2.1)) ≤ E :=
    exp_pair_le (cfgDist_nonneg _) (cfgDist_nonneg _)
  have h5 := five_assemble (W := w R q.1.1 (cB q)) (A₀ := A0) (A₁ := A1) (A₂ := A2) (A₃ := A3) (A₄ := A4)
    (K₁ := K₁) (K₂ := K₂) (KA := K' * R ^ PL) (S₀ := Sz 0 R) (S₁ := Sz 1 R) (S₂ := Sz 2 R) (Ψ := Ψ R)
    (Z := 1 + qD q) (p₀ := P₀) (p₁ := 4) (p₂ := PL) hZ hK₁ hK₂ (by positivity) hS0 hS1 hS2 (Real.exp_nonneg _)
    (Real.exp_nonneg _) hA0 hA1 hA2 hA3 hA4 le_rfl le_rfl le_rfl le_rfl le_rfl hw' hEE
  rw [TT_eq, abs_mul]
  have hn : R ^ n.val ≤ R ^ 2 := pow_le_pow_right₀ hR1 (by omega)
  have hRP : R ^ (3 * PL) * R ^ 2 ≤ R ^ P := by
    rw [← pow_add]; exact pow_le_pow_right₀ hR1 (by omega)
  have hZP : (1 + qD q) ^ (P₀ + 2 * 4 + 3 * PL) ≤ (1 + qD q) ^ P := pow_le_pow_right₀ hZ (by omega)
  have hP5 : 0 ≤ 3 ^ 5 * (9 ^ 5 * (A0 * A1 * A2 * A3 * A4)) := by positivity
  calc |w R q.1.1 (cB q)| * |coefProd _ n|
      ≤ |w R q.1.1 (cB q)| * (3 ^ 5 * (9 ^ 5 * (A0 * A1 * A2 * A3 * A4)) * R ^ n.val) :=
        mul_le_mul_of_nonneg_left hcp (abs_nonneg _)
    _ = |w R q.1.1 (cB q)| * (3 ^ 5 * (9 ^ 5 * (A0 * A1 * A2 * A3 * A4))) * R ^ n.val := by ring
    _ ≤ (3 ^ 5 * 9 ^ 5 * K₁ * K₂ * (K' * R ^ PL) ^ 3) * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) *
          ((1 + qD q) ^ (P₀ + 2 * 4 + 3 * PL) * E) * R ^ 2 :=
        mul_le_mul h5 hn (by positivity) ((mul_nonneg (abs_nonneg _) hP5).trans h5)
    _ = 3 ^ 5 * 9 ^ 5 * K₁ * K₂ * K' ^ 3 * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * (R ^ (3 * PL) * R ^ 2) *
          ((1 + qD q) ^ (P₀ + 2 * 4 + 3 * PL) * E) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ 3 ^ 5 * 9 ^ 5 * K₁ * K₂ * K' ^ 3 * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * R ^ P *
          ((1 + qD q) ^ P * E) := by gcongr

end YMFlow.M3.Proofs.TwoVertices
