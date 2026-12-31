module

public import YMFlow.M3.Proofs.TwoVertices.Consts
public import YMFlow.Lib.Misc.Misc06

/-!
# l.twovertices, helper: part (ii), the estimates at a pair
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

variable {N : ℕ} {b : ℕ}

theorem lineFac_gII' {k₁ k₂ : ℕ} (X : Lie N)
    (f : Fin 3 → Option Dir → ℝ → Fin 3 → TwoVertices.STyp → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) (R : ℝ)
    (c₁ : Fin (k₁ + 3) → JSlot N) (c₂ : Fin (k₂ + 3) → JSlot N) (a : Fin 3) (r₁ : Fin (k₁ + 3))
    (r₂ : Fin (k₂ + 3)) (h : sl a = r₂) (j : Fin 3) :
    lineFac b (gII b X f R c₂) c₁ a r₁ j = sLen b (c₁ r₁).1 *
      lineModel X (Lib.Misc.kU 0 ((jointSiteSites b).pos (c₂ r₂).1)) (fun i γ => f a (sDir (c₁ r₁).1) R (f3 i)
        (sType b (c₂ r₂).1) γ (c₂ r₂).2 (-(jointSiteSites b).pos (c₂ r₂).1)) j (c₁ r₁).2 := by
  subst h; rfl

/-- The six-power form of the constant of a line quadruple. -/
theorem lineA_le {K Mu D : ℝ} (hK : 0 ≤ K) (hMu : 0 ≤ Mu) (hD : 0 ≤ D) :
    K * (1 + 36 * (1 + D) ^ 2) ^ 2 * (Mu + 6 * Mu * (1 + D) ^ 2) ≤ K * 37 ^ 2 * 7 * Mu * (1 + D) ^ 6 := by
  have h := sq_six_le (Z := 1 + D) (by linarith)
  calc K * (1 + 36 * (1 + D) ^ 2) ^ 2 * (Mu + 6 * Mu * (1 + D) ^ 2)
      = K * Mu * ((1 + 36 * (1 + D) ^ 2) ^ 2 * (1 + 6 * (1 + D) ^ 2)) := by ring
    _ ≤ K * Mu * (37 ^ 2 * 7 * (1 + D) ^ 6) := by gcongr
    _ = _ := by ring

theorem lead6_le {K Mu D : ℝ} (hK : 0 ≤ K) (hMu : 0 ≤ Mu) (hD : 0 ≤ D) :
    K * 37 ^ 2 * 6 * Mu ≤ K * 37 ^ 2 * 7 * Mu * (1 + D) ^ 6 := by
  have h1 : (1 : ℝ) ≤ (1 + D) ^ 6 := one_le_pow₀ (by linarith)
  have h2 : 0 ≤ K * 37 ^ 2 * Mu := by positivity
  nlinarith

theorem d1_le_qD {k₁ k₂ : ℕ} (q : QI N b k₁ k₂) : cfgDist b q.1.1 ≤ qD q := by
  unfold qD; linarith [cfgDist_nonneg (b := b) q.2.2.1]

theorem d2_le_qD {k₁ k₂ : ℕ} (q : QI N b k₁ k₂) : cfgDist b q.2.2.1 ≤ qD q := by
  unfold qD; linarith [cfgDist_nonneg (b := b) q.1.1]

theorem d2_R16 {C₀ R d : ℝ} (hd : 0 ≤ d) (h : 32 * (1 + |C₀|) * d ≤ R) : d ≤ R / 16 := by
  have hc := abs_nonneg C₀
  nlinarith

theorem crude_alg {c KA Lu S E R : ℝ} :
    c * (KA * Lu) ^ 3 * S * E * (R ^ 2) ^ 2 = c * KA ^ 3 * S * Lu ^ 3 * R ^ 4 * E := by ring

theorem good_alg {c KA Lu S E R : ℝ} :
    c * (KA * Lu) ^ 3 * S * E * R ^ 4 * R⁻¹ = c * KA ^ 3 * S * Lu ^ 3 * R ^ 4 * R⁻¹ * E := by ring

/-- **The estimates of (ii) at a pair.** -/
theorem est_II (hb : 1 ≤ b) (X : Lie N) {k₁ k₂ : ℕ} {V₁ : ℝ → (Fin (k₁ + 3) → JSlot N) → Fin 3 → ℝ}
    {V₂ : ℝ → (Fin (k₂ + 3) → JSlot N) → Fin 3 → ℝ} (hV₁ : IsVertex b X V₁) (hV₂ : IsVertex b X V₂)
    {L : Fin 3 → ℝ → TKer N JSite JSite} {Sz : Fin 3 → ℝ → ℝ} {Ψ : ℝ → ℝ}
    {w : ℝ → (Fin (k₁ + 3) → JSlot N) → (Fin (k₂ + 3) → JSlot N) → ℝ} {C₀ : ℝ}
    (hΨ : ∀ R, 2 ≤ R → 0 ≤ Ψ R)
    (hL : ∀ a, TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) (L a) (Sz a))
    (hw : ∀ R c₁ c₂, 2 ≤ R → |w R c₁ c₂| ≤ Ψ R * (1 + max (cfgDist b c₁) (cfgDist b c₂)) ^ C₀)
    {f : Fin 3 → Option Dir → ℝ → Fin 3 → TwoVertices.STyp → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ}
    (hf : ∀ a o τ α β, HasSizeFun (fun R j => f a o R j τ α β) (Sz a))
    (hL' : ∀ a, TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b)
      (fun R => L a R - TwoVertices.lineLead b X (f a) R) (fun R => Sz a R * R⁻¹ ^ 1)) :
    ∃ (K a Cu : ℝ) (P : ℕ), 0 ≤ K ∧ 0 < a ∧ 0 ≤ Cu ∧ ∀ R : ℝ, 2 ≤ R → ∀ q : QI N b k₁ k₂, Yd R q →
      (Gd C₀ R q → |TT b V₁ V₂ L w R 2 q - S0II b X V₁ V₂ w f R q| ≤
        K * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * ((1 + Real.log R) ^ Cu) ^ 3 * R ^ 4 * R⁻¹ *
          ((1 + qD q) ^ P * Real.exp (-(a * qD q)))) ∧
      (32 * (1 + |C₀|) * cfgDist b q.2.2.1 ≤ R → |S0II b X V₁ V₂ w f R q| ≤
        K * (Ψ R * (Sz 0 R * Sz 1 R * Sz 2 R)) * ((1 + Real.log R) ^ Cu) ^ 3 * R ^ 4 *
          ((1 + qD q) ^ P * Real.exp (-(a * qD q)))) := by
  obtain ⟨-, -, Cv₁, cv₁, hcv₁, hV₁'⟩ := hV₁
  obtain ⟨-, -, Cv₂, cv₂, hcv₂, hV₂'⟩ := hV₂
  have hSz : ∀ a R, 2 ≤ R → 0 ≤ Sz a R := fun a R hR => (hL a).1 R hR
  obtain ⟨Fn, M₁, C₁, hM₁, hC₁, hrep, hann⟩ := repK hb X 1 hL'
  obtain ⟨M₂, C₂, hM₂, hC₂, hfu⟩ := leadII_unif hb hSz hf
  set Mu := M₁ + M₂
  set Cu := C₁ + C₂
  set σ : ℝ := 3 * (1 + |C₀|)
  have hσ0 : 0 ≤ σ := by positivity
  set P₀ := ⌈max C₀ 0⌉₊
  set K₁ := KV N X k₁ * max Cv₁ 0 * ((k₁ : ℝ) + 4) ^ 2
  set K₂ := KV N X k₂ * max Cv₂ 0 * (1 + ((k₂ : ℝ) + 3) * (σ + 1)) ^ 2
  have hK₁ : 0 ≤ K₁ := mul_nonneg (mul_nonneg (KV_nonneg X k₁) (le_max_right _ _)) (by positivity)
  have hK₂ : 0 ≤ K₂ := mul_nonneg (mul_nonneg (KV_nonneg X k₂) (le_max_right _ _)) (by positivity)
  have hMu : 0 ≤ Mu := by positivity
  set KA := KLm X * 37 ^ 2 * 7 * Mu
  have hKA : 0 ≤ KA := by have := KLm_nonneg X; positivity
  refine ⟨3 ^ 5 * 9 ^ 5 * K₁ * K₂ * KA ^ 3, min cv₁ cv₂, Cu, P₀ + 2 * 4 + 3 * 6, by positivity,
    lt_min hcv₁ hcv₂, by positivity, fun R hR q hY => ?_⟩
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hD := qD_nonneg q
  have hZ : 1 ≤ 1 + qD q := by linarith
  set Lu := (1 + Real.log R) ^ Cu
  have hLu : 0 ≤ Lu := logpow_nonneg R Cu hR
  have hS0 := hSz 0 R hR
  have hS1 := hSz 1 R hR
  have hS2 := hSz 2 R hR
  have hΨR := hΨ R hR
  have hMua : ∀ a, 0 ≤ Mu * Sz a R * Lu := fun a => by have := hSz a R hR; positivity
  have hG' : ∀ a s s' α β (j : ℕ), j ≤ 2 →
      AnnB (Fn a (sType b s) (sType b s') α β R (f3 j)) R (Mu * Sz a R * Lu * R⁻¹ * (R ^ 2) ^ j) := by
    intro a s s' α β j hj
    have h := annB_up hR (hann a R hR s s' α β j hj) (le_add_of_nonneg_right hM₂ : M₁ ≤ Mu)
      (le_add_of_nonneg_right hC₂ : C₁ ≤ Cu) (hSz a R hR) (by positivity) hM₁
    exact h.mono (by linarith) (le_of_eq (by ring))
  have hf' : ∀ a o (s' : JSite) γ β (j : ℕ), j ≤ 2 →
      AnnB (f a o R (f3 j) (sType b s') γ β) R (Mu * Sz a R * Lu * (R ^ 2) ^ j) := by
    intro a o s' γ β j hj
    exact annB_up hR (hfu R hR a o s' γ β j hj) (le_add_of_nonneg_left hM₁ : M₂ ≤ Mu)
      (le_add_of_nonneg_left hC₁ : C₂ ≤ Cu) (hSz a R hR) (by positivity) hM₂
  have hy := Yd_y (C₀ := C₀) hR1 hY
  have hv1 := vtx1_q X (hV₁' R hR) hR1 q
  have hv2 := vtx2_q hb X (hV₂' R hR) hR1 hσ0 q hy
  set A0 := K₁ * ((1 + qD q) ^ 4 * Real.exp (-(cv₁ * cfgDist b q.1.1)))
  set A1 := K₂ * ((1 + qD q) ^ 4 * Real.exp (-(cv₂ * cfgDist b q.2.2.1)))
  have hA0 : 0 ≤ A0 := mul_nonneg hK₁ (mul_nonneg (by positivity) (Real.exp_nonneg _))
  have hA1 : 0 ≤ A1 := mul_nonneg hK₂ (mul_nonneg (by positivity) (Real.exp_nonneg _))
  have hAa : ∀ a, KLm X * 37 ^ 2 * 6 * (Mu * Sz a R * Lu) ≤ KA * Lu * Sz a R * (1 + qD q) ^ 6 := fun a =>
    (lead6_le (KLm_nonneg X) (hMua a) hD).trans (le_of_eq (by ring))
  have hAq : ∀ a, KLm X * (1 + 36 * (1 + qD q) ^ 2) ^ 2 * (Mu * Sz a R * Lu + 6 * (Mu * Sz a R * Lu) *
      (1 + qD q) ^ 2) ≤ KA * Lu * Sz a R * (1 + qD q) ^ 6 := fun a =>
    (lineA_le (KLm_nonneg X) (hMua a) hD).trans (le_of_eq (by ring))
  have hw' := wt_q hb q (hw R q.1.1 (cB q) hR)
  have hEE : Real.exp (-(cv₁ * cfgDist b q.1.1)) * Real.exp (-(cv₂ * cfgDist b q.2.2.1)) ≤
      Real.exp (-(min cv₁ cv₂ * qD q)) := exp_pair_le (cfgDist_nonneg _) (cfgDist_nonneg _)
  have hKL : 0 ≤ KA * Lu := mul_nonneg hKA hLu
  have t1 : A0 ≤ K₁ * ((1 + qD q) ^ 4 * Real.exp (-(cv₁ * cfgDist b q.1.1))) := le_rfl
  have t2 : A1 ≤ K₂ * ((1 + qD q) ^ 4 * Real.exp (-(cv₂ * cfgDist b q.2.2.1))) := le_rfl
  have t3 : ∀ a, 0 ≤ KA * Lu * Sz a R * (1 + qD q) ^ 6 := fun a => by have := hSz a R hR; positivity
  have h5 := five_assemble (W := w R q.1.1 (cB q)) (A₀ := A0) (A₁ := A1)
    (A₂ := KA * Lu * Sz 0 R * (1 + qD q) ^ 6) (A₃ := KA * Lu * Sz 1 R * (1 + qD q) ^ 6)
    (A₄ := KA * Lu * Sz 2 R * (1 + qD q) ^ 6) (K₁ := K₁) (K₂ := K₂) (KA := KA * Lu)
    (S₀ := Sz 0 R) (S₁ := Sz 1 R) (S₂ := Sz 2 R) (Ψ := Ψ R) (Z := 1 + qD q) (p₀ := P₀) (p₁ := 4) (p₂ := 6)
    hZ hK₁ hK₂ hKL hS0 hS1 hS2 (Real.exp_nonneg _) (Real.exp_nonneg _) hA0 hA1 (t3 0)
    (t3 1) (t3 2) t1 t2 le_rfl le_rfl le_rfl hw' hEE
  have hm : ∀ r, enorm4 ((jointSiteSites b).pos (q.1.1 r).1) ≤ qD q := fun r =>
    (enorm4_pos_le q.1 r).trans (d1_le_qD q)
  have hm' : ∀ r, enorm4 ((jointSiteSites b).pos (cB q r).1 - ptR q.2.1) ≤ cfgDist b q.2.2.1 := fun r =>
    pos_c₂_le hb q.2.1 q.2.2 r
  have hd2D : cfgDist b q.2.2.1 ≤ qD q := d2_le_qD q
  have hm2 : ∀ r, enorm4 ((jointSiteSites b).pos (cB q r).1 - ptR q.2.1) ≤ qD q := fun r => (hm' r).trans hd2D
  have hε : 0 ≤ R⁻¹ := inv_nonneg.mpr (zero_le_one.trans hR1)
  constructor
  · intro hG
    obtain ⟨hd₁, hd₂, h16⟩ := Gd_d hG
    have hl : ∀ (a : Fin 3) (r₁ : Fin (k₁ + 3)) (r₂ : Fin (k₂ + 3)), sl a = r₂ → ∀ j : Fin 3,
        QB ((KA * Lu * Sz a R * (1 + qD q) ^ 6) * (R ^ 2) ^ (j : ℕ)) R⁻¹
          ((L a R).lab j (q.1.1 r₁) (cB q r₂)) ((L a R).lab j (q.1.1 r₁) (cB q r₂))
          (lineFac b (gII b X f R (cB q)) q.1.1 a r₁ j) (lineFac b (gII b X f R (cB q)) q.1.1 a r₁ j) := by
      intro a r₁ r₂ h j
      rw [lineFac_gII' X f R q.1.1 (cB q) a r₁ r₂ h j]
      refine (lineQII hb X (L := L a) (f := f a) hR (hMua a) hD h16 (hrep a R hR) (hG' a) (hf' a) (q.1.1 r₁)
        (cB q r₂) hY.1 hY.2 (hm r₁) (hm2 r₂) j).mono hε ?_
      exact mul_le_mul_of_nonneg_right (hAq a) (by positivity)
    have hq := five_QB (W := w R q.1.1 (cB q)) (A := ![A0, A1, KA * Lu * Sz 0 R * (1 + qD q) ^ 6,
      KA * Lu * Sz 1 R * (1 + qD q) ^ 6, KA * Lu * Sz 2 R * (1 + qD q) ^ 6])
      (f₁₁ := ![V₁ R q.1.1, V₂ R (cB q), fun m => (L 0 R).lab m (q.1.1 0) (cB q 0),
        fun m => (L 1 R).lab m (q.1.1 1) (cB q 1), fun m => (L 2 R).lab m (q.1.1 2) (cB q 2)])
      (f₁₀ := ![V₁ R q.1.1, V₂ R (cB q), fun m => (L 0 R).lab m (q.1.1 0) (cB q 0),
        fun m => (L 1 R).lab m (q.1.1 1) (cB q 1), fun m => (L 2 R).lab m (q.1.1 2) (cB q 2)])
      (f₀₁ := ![v0 (V₁ R q.1.1), V₂ R (cB q), lineFac b (gII b X f R (cB q)) q.1.1 0 0,
        lineFac b (gII b X f R (cB q)) q.1.1 1 1, lineFac b (gII b X f R (cB q)) q.1.1 2 2])
      (f₀₀ := ![v0 (V₁ R q.1.1), V₂ R (cB q), lineFac b (gII b X f R (cB q)) q.1.1 0 0,
        lineFac b (gII b X f R (cB q)) q.1.1 1 1, lineFac b (gII b X f R (cB q)) q.1.1 2 2]) hR1 (fun k j => by
      fin_cases k
      · exact vq_1 hR1 hv1 j
      · exact vq_self hR1 hv2 j
      · exact hl 0 0 0 sl0 j
      · exact hl 1 1 1 sl1 j
      · exact hl 2 2 2 sl2 j) h5
    refine (le_of_eq_of_le (congrArg abs ?_) hq.1).trans (le_of_eq ?_)
    · rw [TT_eq, mul_sub]; rfl
    · exact good_alg
  · intro hd₂
    have hd₂' : ∀ r, enorm4 ((jointSiteSites b).pos (cB q r).1 - ptR q.2.1) ≤ R / 16 := fun r =>
      (hm' r).trans (d2_R16 (cfgDist_nonneg _) hd₂)
    have hlf : ∀ (a : Fin 3) (r₁ : Fin (k₁ + 3)) (r₂ : Fin (k₂ + 3)), sl a = r₂ → ∀ j : Fin 3,
        |lineFac b (gII b X f R (cB q)) q.1.1 a r₁ j| ≤ (KA * Lu * Sz a R * (1 + qD q) ^ 6) * (R ^ 2) ^ (j : ℕ) := by
      intro a r₁ r₂ h j
      rw [lineFac_gII' X f R q.1.1 (cB q) a r₁ r₂ h j]
      exact (leadII_le X hb hR (hf' a) (q.1.1 r₁) (cB q r₂) hY.1 hY.2 (hd₂' r₂) j).trans
        (mul_le_mul_of_nonneg_right (hAa a) (by positivity))
    have hcp := coefProd_le (ρ := R ^ 2) (A := ![A0, A1, KA * Lu * Sz 0 R * (1 + qD q) ^ 6,
      KA * Lu * Sz 1 R * (1 + qD q) ^ 6, KA * Lu * Sz 2 R * (1 + qD q) ^ 6])
      (f := ![v0 (V₁ R q.1.1), V₂ R (cB q), lineFac b (gII b X f R (cB q)) q.1.1 0 0,
        lineFac b (gII b X f R (cB q)) q.1.1 1 1, lineFac b (gII b X f R (cB q)) q.1.1 2 2]) (by positivity)
      (fun k j => by
        fin_cases k
        · exact vq_v0_le hR1 hv1 j
        · exact vsq hR1 hA1 hv2 j
        · exact hlf 0 0 0 sl0 j
        · exact hlf 1 1 1 sl1 j
        · exact hlf 2 2 2 sl2 j) 2
    rw [prod_five] at hcp
    have habs : |S0II b X V₁ V₂ w f R q| = |w R q.1.1 (cB q)| * |coefProd ![v0 (V₁ R q.1.1), V₂ R (cB q),
        lineFac b (gII b X f R (cB q)) q.1.1 0 0, lineFac b (gII b X f R (cB q)) q.1.1 1 1,
        lineFac b (gII b X f R (cB q)) q.1.1 2 2] 2| := abs_mul _ _
    refine habs.trans_le ?_
    refine ((mul_le_mul_of_nonneg_left hcp (abs_nonneg _)).trans (le_of_eq (mul_assoc _ _ _).symm)).trans ?_
    refine (mul_le_mul_of_nonneg_right h5 (pow_nonneg (sq_nonneg R) 2)).trans (le_of_eq ?_)
    exact crude_alg

end YMFlow.M3.Proofs.TwoVertices
