module

public import YMFlow.M3.Proofs.TwoVertices.CrudeT
public import YMFlow.Lib.Misc.Misc06
import YMFlow.Lib.Taylor.Taylor06

/-!
# l.twovertices, helper: part (i)

Away from the small configurations the crude bound and `R ≤ 40c₀(1+D)` give `R²` (`regionA_T`). On the small
configurations `R/2 ≤ |y| ≤ 3R`, the displacements of the lines lie in the annulus, every line is at most
`C S_a (R²)^j(1 + log R)^C` (`lineVal`), and the vertices `C(1+D)⁴e^{-cd}R^j`: the summand is at most
`CΨS₁S₂S₃R⁴(1+log R)^{3C}(1+D)^Pe^{-aD}`, and the sum over `y` in the ball of radius `~R` gives `R⁸`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

variable {N : ℕ} {b : ℕ}

/-- **A lead between two points near `0` and near `Y`.** -/
theorem lineVal (X : Lie N) {R Mf c : ℝ} (hR : 2 ≤ R) {P Q Y : Dir → ℝ} (hY1 : R / 2 ≤ enorm4 Y)
    (hY2 : enorm4 Y ≤ 3 * R) (hP : enorm4 P ≤ R / 16) (hQ : enorm4 (Q - Y) ≤ R / 16) (hc : |c| ≤ 1)
    {f : ℕ → LieIdx N → (Dir → ℝ) → ℝ} (hf : ∀ j : ℕ, j ≤ 2 → ∀ γ, AnnB (f j γ) R (Mf * (R ^ 2) ^ j))
    (n : ℕ) (hn : n ≤ 2) (α : LieIdx N) :
    |lineModel X (Lib.Misc.kU P Q) (fun j γ => c * f j γ (P - Q)) n α| ≤ (KLm X * 37 ^ 2 * 6 * Mf) * (R ^ 2) ^ n := by
  have e : P - Q + Y = P - (Q - Y) := by abel
  have h1 : enorm4 (P - Q + Y) ≤ R / 8 := by
    rw [e]; exact (enorm4_sub_le _ _).trans (by linarith)
  have hann := ann_of hY1 hY2 h1
  have hQ' : enorm4 Q ≤ R / 16 + 3 * R := by
    have e2 : Q = (Q - Y) + Y := by abel
    rw [e2]; exact (Lib.Taylor.enorm4_add_le _ _).trans (by linarith)
  exact lead_val_le X hR hann.1 hann.2 (by linarith) hc hf n hn α

/-- The line at a pair through its representation on the annulus. -/
theorem line_rep_eq (X : Lie N) {L : ℝ → TKer N JSite JSite}
    {Fn : TwoVertices.STyp → TwoVertices.STyp → LieIdx N → LieIdx N → ℝ → Fin 3 → (Dir → ℝ) → ℝ} {R : ℝ}
    (hrep : ∀ (j : Fin 3) s s' α β,
      R / 4 ≤ enorm4 ((jointSiteSites b).pos s - (jointSiteSites b).pos s') →
      enorm4 ((jointSiteSites b).pos s - (jointSiteSites b).pos s') ≤ 4 * R →
      taylorCoeff j (fun t => (L R).frame X (jointSiteSites b) (jointSiteSites b) t s s' α β) =
        Fn (sType b s) (sType b s') α β R j ((jointSiteSites b).pos s - (jointSiteSites b).pos s'))
    (sl₁ sl₂ : JSlot N) (h1 : R / 4 ≤ enorm4 ((jointSiteSites b).pos sl₁.1 - (jointSiteSites b).pos sl₂.1))
    (h2 : enorm4 ((jointSiteSites b).pos sl₁.1 - (jointSiteSites b).pos sl₂.1) ≤ 4 * R) (j : Fin 3) :
    (L R).lab j sl₁ sl₂ = lineModel X (Lib.Misc.kU ((jointSiteSites b).pos sl₁.1) ((jointSiteSites b).pos sl₂.1))
      (fun i γ => 1 * Fn (sType b sl₁.1) (sType b sl₂.1) γ sl₂.2 R (f3 i)
        ((jointSiteSites b).pos sl₁.1 - (jointSiteSites b).pos sl₂.1)) j sl₁.2 := by
  rw [show (L R).lab j sl₁ sl₂ = L R j sl₁.1 sl₂.1 sl₁.2 sl₂.2 from rfl, raw_line X _ _ (L R) j]
  refine lineModel_congr X _ _ _ fun i hi γ => ?_
  have hi2 : i ≤ 2 := le_trans hi (by omega)
  rw [one_mul, ← hrep (f3 i) sl₁.1 sl₂.1 γ sl₂.2 h1 h2, fin3_cast hi2]

/-- **A line at a small pair.** -/
theorem lineI_q (hb : 1 ≤ b) (X : Lie N) {L : ℝ → TKer N JSite JSite}
    {Fn : TwoVertices.STyp → TwoVertices.STyp → LieIdx N → LieIdx N → ℝ → Fin 3 → (Dir → ℝ) → ℝ} {R Mf : ℝ}
    (hR : 2 ≤ R)
    (hrep : ∀ (j : Fin 3) s s' α β,
      R / 4 ≤ enorm4 ((jointSiteSites b).pos s - (jointSiteSites b).pos s') →
      enorm4 ((jointSiteSites b).pos s - (jointSiteSites b).pos s') ≤ 4 * R →
      taylorCoeff j (fun t => (L R).frame X (jointSiteSites b) (jointSiteSites b) t s s' α β) =
        Fn (sType b s) (sType b s') α β R j ((jointSiteSites b).pos s - (jointSiteSites b).pos s'))
    (hann : ∀ (s s' : JSite) (α β : LieIdx N) (j : ℕ), j ≤ 2 →
      AnnB (Fn (sType b s) (sType b s') α β R (f3 j)) R (Mf * (R ^ 2) ^ j))
    {k₁ k₂ : ℕ} (q : QI N b k₁ k₂) (hd₁ : 32 * cfgDist b q.1.1 ≤ R) (hd₂ : 32 * cfgDist b q.2.2.1 ≤ R)
    (hY : Yd R q) (r₁ : Fin (k₁ + 3)) (r₂ : Fin (k₂ + 3)) (j : Fin 3) :
    |(L R).lab j (q.1.1 r₁) (cB q r₂)| ≤ (KLm X * 37 ^ 2 * 6 * Mf) * (R ^ 2) ^ (j : ℕ) := by
  have hm : enorm4 ((jointSiteSites b).pos (q.1.1 r₁).1) ≤ R / 16 :=
    (enorm4_pos_le q.1 r₁).trans (by linarith [cfgDist_nonneg (b := b) q.1.1])
  have hm' : enorm4 ((jointSiteSites b).pos (cB q r₂).1 - ptR q.2.1) ≤ R / 16 :=
    (pos_c₂_le hb q.2.1 q.2.2 r₂).trans (by linarith [cfgDist_nonneg (b := b) q.2.2.1])
  have e : (jointSiteSites b).pos (q.1.1 r₁).1 - (jointSiteSites b).pos (cB q r₂).1 + ptR q.2.1 =
      (jointSiteSites b).pos (q.1.1 r₁).1 - ((jointSiteSites b).pos (cB q r₂).1 - ptR q.2.1) := by abel
  have h1 : enorm4 ((jointSiteSites b).pos (q.1.1 r₁).1 - (jointSiteSites b).pos (cB q r₂).1 + ptR q.2.1) ≤
      R / 8 := by rw [e]; exact (enorm4_sub_le _ _).trans (by linarith)
  have ha := ann_of hY.1 hY.2 h1
  rw [line_rep_eq X hrep (q.1.1 r₁) (cB q r₂) (by linarith [ha.1]) (by linarith [ha.2]) j]
  exact lineVal X hR hY.1 hY.2 hm hm' (by simp) (fun i hi γ => hann _ _ γ _ i hi) j (by omega) _

/-! ## Away from the small configurations -/

theorem regionA_sum (hb : 1 ≤ b) (k₁ k₂ : ℕ) {a σ T₀ : ℝ} (ha : 0 < a) (hσ : 0 ≤ σ) (hT₀ : 0 ≤ T₀) (P : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (F : QI N b k₁ k₂ → ℝ) (K R : ℝ), 1 ≤ R → 0 ≤ K →
      (∀ q, |F q| ≤ K * R ^ P * ((1 + qD q) ^ P * Real.exp (-(a * qD q)))) →
      (∀ q, F q ≠ 0 → R ≤ T₀ * (1 + qD q) ∧ enorm4 (ptR q.2.1) ≤ σ * R * (1 + qD q)) →
      Summable F ∧ |∑' q, F q| ≤ M * K * R ^ 2 := by
  obtain ⟨M, hM, h⟩ := pieceSum (N := N) hb k₁ k₂ ha hσ (P + 2 + P)
  refine ⟨M * T₀ ^ (P + 2), by positivity, fun F K R hR hK hF hA => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨hs, ht⟩ := h F (K * T₀ ^ (P + 2) * R⁻¹ ^ 2) R hR (by positivity) (fun q => by
    have hB : 0 ≤ (1 + qD q) ^ P * Real.exp (-(a * qD q)) :=
      mul_nonneg (pow_nonneg (by linarith [qD_nonneg q]) _) (Real.exp_nonneg _)
    have h1 := regionA_le P hR0 hT₀ (qD_nonneg q) hK hB (hF q) (fun h0 => (hA q h0).1)
    refine h1.trans (le_of_eq ?_)
    rw [pow_add (1 + qD q) (P + 2) P]
    ring) (fun q h0 => (hA q h0).2)
  refine ⟨hs, ht.trans (le_of_eq ?_)⟩
  field_simp

/-- **The summand away from the small configurations.** -/
theorem regionA_T (hb : 1 ≤ b) (X : Lie N) {k₁ k₂ : ℕ} {V₁ : ℝ → (Fin (k₁ + 3) → JSlot N) → Fin 3 → ℝ}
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
    ∃ K : ℝ, ∀ R : ℝ, 2 ≤ R →
      Summable (fun q : QI N b k₁ k₂ => if Gd C₀ R q then 0 else TT b V₁ V₂ L w R 2 q) ∧
      |∑' q : QI N b k₁ k₂, (if Gd C₀ R q then 0 else TT b V₁ V₂ L w R 2 q)| ≤
        K * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * R ^ 2 := by
  obtain ⟨K, a, P, hK, ha, hT⟩ := crude_T hb X hV₁ hV₂ hΨ hL hw hsupp
  obtain ⟨M, hM, h⟩ := regionA_sum (N := N) hb k₁ k₂ ha (σ := 3 * (1 + |C₀|)) (T₀ := 40 * (1 + |C₀|))
    (by positivity) (by positivity) P
  refine ⟨M * K, fun R hR => ?_⟩
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hS : 0 ≤ Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R) := by
    have := hΨ R hR; have := (hL 0).1 R hR; have := (hL 1).1 R hR; have := (hL 2).1 R hR; positivity
  obtain ⟨hs, ht⟩ := h (fun q => if Gd C₀ R q then 0 else TT b V₁ V₂ L w R 2 q)
    (K * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R))) R hR1 (mul_nonneg hK hS) (fun q => by
    split_ifs
    · rw [abs_zero]
      have := qD_nonneg q
      have := Real.exp_nonneg (-(a * qD q))
      positivity
    · exact hT R hR 2 q) (fun q h0 => by
    split_ifs at h0 with hG
    · exact absurd rfl h0
    · exact ⟨not_Gd hG, supp_y hR1 (supp_TT hb hsupp hR 2 q h0).2⟩)
  exact ⟨hs, ht.trans (le_of_eq (by ring))⟩

end YMFlow.M3.Proofs.TwoVertices
