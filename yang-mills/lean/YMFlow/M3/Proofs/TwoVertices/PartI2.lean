module

public import YMFlow.M3.Proofs.TwoVertices.PartI

/-!
# l.twovertices, helper: part (i) on the small configurations, and the conclusion (i)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

variable {N : ℕ} {b : ℕ}

/-- The representations of the three lines with common constants. -/
theorem rep_unif3 (hb : 1 ≤ b) (X : Lie N) {F : Fin 3 → ℝ → TKer N JSite JSite} {S : Fin 3 → ℝ → ℝ}
    (hF : ∀ a, TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) (F a) (S a)) :
    ∃ (Fn : Fin 3 → TwoVertices.STyp → TwoVertices.STyp → LieIdx N → LieIdx N → ℝ → Fin 3 → (Dir → ℝ) → ℝ)
      (M C : ℝ), 0 ≤ M ∧ 0 ≤ C ∧
      (∀ a, ∀ R : ℝ, 2 ≤ R → ∀ (j : Fin 3) s s' α β,
        R / 4 ≤ enorm4 ((jointSiteSites b).pos s - (jointSiteSites b).pos s') →
        enorm4 ((jointSiteSites b).pos s - (jointSiteSites b).pos s') ≤ 4 * R →
        taylorCoeff j (fun t => (F a R).frame X (jointSiteSites b) (jointSiteSites b) t s s' α β) =
          Fn a (sType b s) (sType b s') α β R j ((jointSiteSites b).pos s - (jointSiteSites b).pos s')) ∧
      ∀ a, ∀ R : ℝ, 2 ≤ R → ∀ (s s' : JSite) (α β : LieIdx N) (j : ℕ), j ≤ 2 →
        AnnB (Fn a (sType b s) (sType b s') α β R (f3 j)) R
          (M * S a R * (1 + Real.log R) ^ C * (R ^ 2) ^ j) := by
  choose Fn M C hM hC hrep hann using fun a => rep_unif hb X (hF a)
  refine ⟨Fn, ∑ a, M a, ∑ a, C a, Finset.sum_nonneg fun a _ => hM a, Finset.sum_nonneg fun a _ => hC a, hrep,
    fun a R hR s s' α β j hj => ?_⟩
  refine (hann a R hR s s' α β j hj).mono (by linarith) ?_
  have hMa : M a ≤ ∑ a, M a := Finset.single_le_sum (fun a _ => hM a) (Finset.mem_univ a)
  have hCa : C a ≤ ∑ a, C a := Finset.single_le_sum (fun a _ => hC a) (Finset.mem_univ a)
  have hS := (hF a).1 R hR
  have hl := logpow_mono (R := R) hR hCa
  have hl0 := logpow_nonneg R (C a) hR
  have hp : (0 : ℝ) ≤ (R ^ 2) ^ j := by positivity
  have hMS : 0 ≤ (∑ a, M a) * S a R := mul_nonneg (Finset.sum_nonneg fun a _ => hM a) hS
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hMa hS) hl hl0 hMS) hp

/-- The vertex bound with `R^j ≤ (R²)^j`. -/
theorem vsq {x : Fin 3 → ℝ} {B R : ℝ} (hR : 1 ≤ R) (hB : 0 ≤ B) (h : ∀ j : Fin 3, |x j| ≤ B * R ^ (j : ℕ))
    (j : Fin 3) : |x j| ≤ B * (R ^ 2) ^ (j : ℕ) :=
  (h j).trans (mul_le_mul_of_nonneg_left (pow_le_sq_pow hR j) hB)

/-- **Part (i) on the small configurations.** -/
theorem good_I (hb : 1 ≤ b) (X : Lie N) {k₁ k₂ : ℕ} {V₁ : ℝ → (Fin (k₁ + 3) → JSlot N) → Fin 3 → ℝ}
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
    ∃ K Ĉ : ℝ, 0 ≤ K ∧ 0 ≤ Ĉ ∧ ∀ R : ℝ, 2 ≤ R →
      Summable (fun q : QI N b k₁ k₂ => if Gd C₀ R q then TT b V₁ V₂ L w R 2 q else 0) ∧
      |∑' q : QI N b k₁ k₂, (if Gd C₀ R q then TT b V₁ V₂ L w R 2 q else 0)| ≤
        K * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * R ^ 8 * ((1 + Real.log R) ^ Ĉ) ^ 3 := by
  obtain ⟨-, -, Cv₁, cv₁, hcv₁, hV₁'⟩ := hV₁
  obtain ⟨-, -, Cv₂, cv₂, hcv₂, hV₂'⟩ := hV₂
  obtain ⟨Fn, Mℓ, Cℓ, hMℓ, hCℓ, hrep, hann⟩ := rep_unif3 hb X hL
  set σ : ℝ := 3 * (1 + |C₀|)
  have hσ0 : 0 ≤ σ := by positivity
  set P₀ := ⌈max C₀ 0⌉₊
  set K₁ := KV N X k₁ * max Cv₁ 0 * ((k₁ : ℝ) + 4) ^ 2
  set K₂ := KV N X k₂ * max Cv₂ 0 * (1 + ((k₂ : ℝ) + 3) * (σ + 1)) ^ 2
  have hK₁ : 0 ≤ K₁ := mul_nonneg (mul_nonneg (KV_nonneg X k₁) (le_max_right _ _)) (by positivity)
  have hK₂ : 0 ≤ K₂ := mul_nonneg (mul_nonneg (KV_nonneg X k₂) (le_max_right _ _)) (by positivity)
  set KL := KLm X * 37 ^ 2 * 6 * Mℓ
  have hKL : 0 ≤ KL := by have := KLm_nonneg X; positivity
  obtain ⟨M, hM, hsum⟩ := pieceSum (N := N) hb k₁ k₂ (lt_min hcv₁ hcv₂) hσ0 (P₀ + 2 * 4 + 3 * 0)
  refine ⟨M * (3 ^ 5 * 9 ^ 5 * K₁ * K₂ * KL ^ 3), Cℓ, by positivity, hCℓ, fun R hR => ?_⟩
  have hR1 : (1 : ℝ) ≤ R := by linarith
  set Lg := (1 + Real.log R) ^ Cℓ
  have hLg : 0 ≤ Lg := logpow_nonneg R Cℓ hR
  have hSz : ∀ a, 0 ≤ Sz a R := fun a => (hL a).1 R hR
  have hS0 := hSz 0
  have hS1 := hSz 1
  have hS2 := hSz 2
  have hΨR := hΨ R hR
  have hKq : 0 ≤ (3 ^ 5 * 9 ^ 5 * K₁ * K₂ * (KL * Lg) ^ 3) * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * (R ^ 2) ^ 2 := by
    positivity
  obtain ⟨hs, ht⟩ := hsum (fun q => if Gd C₀ R q then TT b V₁ V₂ L w R 2 q else 0)
    ((3 ^ 5 * 9 ^ 5 * K₁ * K₂ * (KL * Lg) ^ 3) * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * (R ^ 2) ^ 2) R hR1 hKq
    (fun q => by
      have hD := qD_nonneg q
      have hZ : 1 ≤ 1 + qD q := by linarith
      have hE := Real.exp_nonneg (-(min cv₁ cv₂ * qD q))
      have hRHS : 0 ≤ (3 ^ 5 * 9 ^ 5 * K₁ * K₂ * (KL * Lg) ^ 3) * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) *
          (R ^ 2) ^ 2 * ((1 + qD q) ^ (P₀ + 2 * 4 + 3 * 0) * Real.exp (-(min cv₁ cv₂ * qD q))) := by positivity
      split_ifs with hG
      swap
      · rw [abs_zero]; exact hRHS
      by_cases h0 : TT b V₁ V₂ L w R 2 q = 0
      · rw [h0, abs_zero]; exact hRHS
      have hsp := supp_TT hb hsupp hR 2 q h0
      have hY := Gd_Y hG hsp
      obtain ⟨hd₁, hd₂, -⟩ := Gd_d hG
      have hy : enorm4 (ptR q.2.1) ≤ σ * R * (1 + qD q) := Yd_y hR1 hY
      have hv1 := vtx1_q X (hV₁' R hR) hR1 q
      have hv2 := vtx2_q hb X (hV₂' R hR) hR1 hσ0 q hy
      set A0 := K₁ * ((1 + qD q) ^ 4 * Real.exp (-(cv₁ * cfgDist b q.1.1)))
      set A1 := K₂ * ((1 + qD q) ^ 4 * Real.exp (-(cv₂ * cfgDist b q.2.2.1)))
      have hA0 : 0 ≤ A0 := mul_nonneg hK₁ (mul_nonneg (by positivity) (Real.exp_nonneg _))
      have hA1 : 0 ≤ A1 := mul_nonneg hK₂ (mul_nonneg (by positivity) (Real.exp_nonneg _))
      have hl : ∀ (a : Fin 3) (r₁ : Fin (k₁ + 3)) (r₂ : Fin (k₂ + 3)) (j : Fin 3),
          |(L a R).lab j (q.1.1 r₁) (cB q r₂)| ≤ (KL * Lg * Sz a R * (1 + qD q) ^ 0) * (R ^ 2) ^ (j : ℕ) := by
        intro a r₁ r₂ j
        refine (lineI_q hb X hR (hrep a R hR) (hann a R hR) q hd₁ hd₂ hY r₁ r₂ j).trans (le_of_eq ?_)
        ring
      have hcp := coefProd_le (ρ := R ^ 2) (A := ![A0, A1, KL * Lg * Sz 0 R * (1 + qD q) ^ 0,
          KL * Lg * Sz 1 R * (1 + qD q) ^ 0, KL * Lg * Sz 2 R * (1 + qD q) ^ 0]) (f := ![V₁ R q.1.1, V₂ R (cB q),
          fun m => (L 0 R).lab m (q.1.1 0) (cB q 0), fun m => (L 1 R).lab m (q.1.1 1) (cB q 1),
          fun m => (L 2 R).lab m (q.1.1 2) (cB q 2)]) (by positivity) (fun k j => by
        fin_cases k
        · exact vsq hR1 hA0 hv1 j
        · exact vsq hR1 hA1 hv2 j
        · exact hl 0 0 0 j
        · exact hl 1 1 1 j
        · exact hl 2 2 2 j) 2
      rw [prod_five] at hcp
      have hw' := wt_q hb q (hw R q.1.1 (cB q) hR)
      have hEE : Real.exp (-(cv₁ * cfgDist b q.1.1)) * Real.exp (-(cv₂ * cfgDist b q.2.2.1)) ≤
          Real.exp (-(min cv₁ cv₂ * qD q)) := exp_pair_le (cfgDist_nonneg _) (cfgDist_nonneg _)
      have h5 := five_assemble (W := w R q.1.1 (cB q)) (A₀ := A0) (A₁ := A1)
        (A₂ := KL * Lg * Sz 0 R * (1 + qD q) ^ 0) (A₃ := KL * Lg * Sz 1 R * (1 + qD q) ^ 0)
        (A₄ := KL * Lg * Sz 2 R * (1 + qD q) ^ 0) (K₁ := K₁) (K₂ := K₂) (KA := KL * Lg)
        (S₀ := Sz 0 R) (S₁ := Sz 1 R) (S₂ := Sz 2 R) (Ψ := Ψ R) (Z := 1 + qD q) (p₀ := P₀) (p₁ := 4) (p₂ := 0)
        hZ hK₁ hK₂ (by positivity) hS0 hS1 hS2 (Real.exp_nonneg _) (Real.exp_nonneg _) hA0 hA1 (by positivity)
        (by positivity) (by positivity) le_rfl le_rfl le_rfl le_rfl le_rfl hw' hEE
      rw [TT_eq, abs_mul]
      have hP5 : 0 ≤ 3 ^ 5 * (9 ^ 5 * (A0 * A1 * (KL * Lg * Sz 0 R * (1 + qD q) ^ 0) *
          (KL * Lg * Sz 1 R * (1 + qD q) ^ 0) * (KL * Lg * Sz 2 R * (1 + qD q) ^ 0))) := by positivity
      calc |w R q.1.1 (cB q)| * |coefProd _ 2| ≤ |w R q.1.1 (cB q)| * (3 ^ 5 * (9 ^ 5 * (A0 * A1 *
            (KL * Lg * Sz 0 R * (1 + qD q) ^ 0) * (KL * Lg * Sz 1 R * (1 + qD q) ^ 0) *
            (KL * Lg * Sz 2 R * (1 + qD q) ^ 0))) * (R ^ 2) ^ 2) :=
            mul_le_mul_of_nonneg_left hcp (abs_nonneg _)
        _ = |w R q.1.1 (cB q)| * (3 ^ 5 * (9 ^ 5 * (A0 * A1 * (KL * Lg * Sz 0 R * (1 + qD q) ^ 0) *
            (KL * Lg * Sz 1 R * (1 + qD q) ^ 0) * (KL * Lg * Sz 2 R * (1 + qD q) ^ 0)))) * (R ^ 2) ^ 2 := by ring
        _ ≤ (3 ^ 5 * 9 ^ 5 * K₁ * K₂ * (KL * Lg) ^ 3) * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) *
            ((1 + qD q) ^ (P₀ + 2 * 4 + 3 * 0) * Real.exp (-(min cv₁ cv₂ * qD q))) * (R ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = _ := by ring)
    (fun q h0 => by
      split_ifs at h0 with hG
      · exact supp_y hR1 (supp_TT hb hsupp hR 2 q h0).2
      · exact absurd rfl h0)
  exact ⟨hs, ht.trans (le_of_eq (by ring))⟩

end YMFlow.M3.Proofs.TwoVertices
