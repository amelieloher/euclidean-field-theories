module

public import YMFlow.M3.Proofs.TwoVertices.Setup
import YMFlow.Lib.Misc.Misc06

/-!
# l.twovertices, helper: the vertices at a pair, and the crude bound of the summand

At a pair `q`, `|V₁(c₁)_j| ≤ K(1+D)⁴e^{-cd₁}R^j` and, for `|y| ≤ σR(1+D)`, `|V₂(c₂)_j| ≤ K(1+D)⁴e^{-cd₂}R^j`. The
weight is at most `Ψ(1+D)^{P₀}`. The summand is at most `KΨS₁S₂S₃R^P(1+D)^Pe^{-aD}` (`crude_T`; the lines by their
crude bound `C S (R + |x|)^C`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

variable {N : ℕ} {b : ℕ}

theorem onePlus_sq_le {κ Z : ℝ} (hκ : 0 ≤ κ) (hZ : 1 ≤ Z) : (1 + κ * Z ^ 2) ^ 2 ≤ (1 + κ) ^ 2 * Z ^ 4 := by
  have h1 : 1 + κ * Z ^ 2 ≤ (1 + κ) * Z ^ 2 := by nlinarith
  calc (1 + κ * Z ^ 2) ^ 2 ≤ ((1 + κ) * Z ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    _ = _ := by ring

/-- **The first vertex at a pair.** -/
theorem vtx1_q (X : Lie N) {k₁ k₂ : ℕ} {V : (Fin (k₁ + 3) → JSlot N) → Fin 3 → ℝ} {Cv cv : ℝ}
    (hV : ∀ cfg (j : Fin 3), |taylorCoeff j (vertexFrame b X V cfg)| ≤ Cv * Real.exp (-(cv * cfgDist b cfg)))
    {R : ℝ} (hR : 1 ≤ R) (q : QI N b k₁ k₂) (j : Fin 3) :
    |V q.1.1 j| ≤ (KV N X k₁ * max Cv 0 * ((k₁ : ℝ) + 4) ^ 2 *
      ((1 + qD q) ^ 4 * Real.exp (-(cv * cfgDist b q.1.1)))) * R ^ (j : ℕ) := by
  have hD : cfgDist b q.1.1 ≤ qD q := by unfold qD; linarith [cfgDist_nonneg (b := b) q.2.2.1]
  have hl := lam_c₁ q.1 hR hD
  have e : ((k₁ + 2 : ℕ) : ℝ) + 1 = (k₁ : ℝ) + 3 := by push_cast; ring
  rw [e] at hl
  have h := vtx_le X hV hR (by positivity) q.1.1 hl j
  have h2 := onePlus_sq_le (κ := (k₁ : ℝ) + 3) (Z := 1 + qD q) (by positivity) (by linarith [qD_nonneg q])
  have hKV := KV_nonneg X k₁
  refine h.trans (le_of_eq_of_le rfl ?_)
  have hE := Real.exp_nonneg (-(cv * cfgDist b q.1.1))
  have hR0 : 0 ≤ R ^ (j : ℕ) := by positivity
  have hC : 0 ≤ KV N X k₁ * max Cv 0 := mul_nonneg hKV (le_max_right _ _)
  calc KV N X k₁ * max Cv 0 * (1 + ((k₁ : ℝ) + 3) * (1 + qD q) ^ 2) ^ 2 * Real.exp (-(cv * cfgDist b q.1.1)) *
        R ^ (j : ℕ) ≤ KV N X k₁ * max Cv 0 * ((1 + ((k₁ : ℝ) + 3)) ^ 2 * (1 + qD q) ^ 4) *
          Real.exp (-(cv * cfgDist b q.1.1)) * R ^ (j : ℕ) := by gcongr
    _ = _ := by ring

/-- **The second vertex at a pair.** -/
theorem vtx2_q (hb : 1 ≤ b) (X : Lie N) {k₁ k₂ : ℕ} {V : (Fin (k₂ + 3) → JSlot N) → Fin 3 → ℝ} {Cv cv σ : ℝ}
    (hV : ∀ cfg (j : Fin 3), |taylorCoeff j (vertexFrame b X V cfg)| ≤ Cv * Real.exp (-(cv * cfgDist b cfg)))
    {R : ℝ} (hR : 1 ≤ R) (hσ : 0 ≤ σ) (q : QI N b k₁ k₂) (hy : enorm4 (ptR q.2.1) ≤ σ * R * (1 + qD q))
    (j : Fin 3) :
    |V (cB q) j| ≤ (KV N X k₂ * max Cv 0 * (1 + ((k₂ : ℝ) + 3) * (σ + 1)) ^ 2 *
      ((1 + qD q) ^ 4 * Real.exp (-(cv * cfgDist b q.2.2.1)))) * R ^ (j : ℕ) := by
  have hD : cfgDist b q.2.2.1 ≤ qD q := by unfold qD; linarith [cfgDist_nonneg (b := b) q.1.1]
  have hl := lam_c₂ hb q.2.1 q.2.2 hR hσ hD hy
  have e : ((k₂ + 2 : ℕ) : ℝ) + 1 = (k₂ : ℝ) + 3 := by push_cast; ring
  rw [e] at hl
  have h := vtx_le X hV hR (by positivity) (cB q) hl j
  rw [show cB q = shiftCfg b q.2.1 q.2.2.1 from rfl, cfgDist_shift hb] at h
  have h2 := onePlus_sq_le (κ := ((k₂ : ℝ) + 3) * (σ + 1)) (Z := 1 + qD q) (by positivity)
    (by linarith [qD_nonneg q])
  have hKV := KV_nonneg X k₂
  have hE := Real.exp_nonneg (-(cv * cfgDist b q.2.2.1))
  have hR0 : 0 ≤ R ^ (j : ℕ) := by positivity
  have hC : 0 ≤ KV N X k₂ * max Cv 0 := mul_nonneg hKV (le_max_right _ _)
  refine h.trans ?_
  calc KV N X k₂ * max Cv 0 * (1 + ((k₂ : ℝ) + 3) * (σ + 1) * (1 + qD q) ^ 2) ^ 2 *
        Real.exp (-(cv * cfgDist b q.2.2.1)) * R ^ (j : ℕ) ≤ KV N X k₂ * max Cv 0 *
          ((1 + ((k₂ : ℝ) + 3) * (σ + 1)) ^ 2 * (1 + qD q) ^ 4) * Real.exp (-(cv * cfgDist b q.2.2.1)) *
            R ^ (j : ℕ) := by gcongr
    _ = _ := by ring

/-- **The weight at a pair.** -/
theorem wt_q {k₁ k₂ : ℕ} (hb : 1 ≤ b) {W Ψ C₀ : ℝ} (q : QI N b k₁ k₂)
    (h : |W| ≤ Ψ * (1 + max (cfgDist b q.1.1) (cfgDist b (cB q))) ^ C₀) :
    |W| ≤ Ψ * (1 + qD q) ^ ⌈max C₀ 0⌉₊ := by
  rw [show cB q = shiftCfg b q.2.1 q.2.2.1 from rfl, cfgDist_shift hb] at h
  have e1 := cfgDist_nonneg (b := b) q.1.1
  have e2 := cfgDist_nonneg (b := b) q.2.2.1
  set M := max (cfgDist b q.1.1) (cfgDist b q.2.2.1)
  have hM0 : 0 ≤ M := e1.trans (le_max_left _ _)
  have hM : M ≤ qD q := by unfold qD; exact max_le (by linarith) (by linarith)
  have hΨ : 0 ≤ Ψ := by
    by_contra hn
    have := (abs_nonneg W).trans h
    have h2 : 0 < (1 + M) ^ C₀ := Real.rpow_pos_of_pos (by linarith) _
    nlinarith
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hΨ)
  calc (1 + M) ^ C₀ ≤ (1 + M) ^ ⌈max C₀ 0⌉₊ := rpow_le_natpow (by linarith)
    _ ≤ (1 + qD q) ^ ⌈max C₀ 0⌉₊ := pow_le_pow_left₀ (by linarith) (by linarith) _

/-- The crude constants of the three lines. -/
theorem lines_crude (X : Lie N) {L : Fin 3 → ℝ → TKer N JSite JSite} {Sz : Fin 3 → ℝ → ℝ}
    (hL : ∀ a, TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) (L a) (Sz a)) :
    ∃ K : ℝ, ∃ P : ℕ, 0 ≤ K ∧ ∀ R : ℝ, 2 ≤ R → ∀ (a : Fin 3) (n : Fin 3) (s s' : JSite) (α β : LieIdx N),
      |L a R n s s' α β| ≤ K * Sz a R *
        (R + enorm4 ((jointSiteSites b).pos s) + enorm4 ((jointSiteSites b).pos s')) ^ P := by
  choose K P hK h using fun a => line_crude X (hL a)
  refine ⟨∑ a, K a, ∑ a, P a, Finset.sum_nonneg fun a _ => hK a, fun R hR a n s s' α β => ?_⟩
  have hS := (hL a).1 R hR
  have hB : 1 ≤ R + enorm4 ((jointSiteSites b).pos s) + enorm4 ((jointSiteSites b).pos s') := by
    linarith [Lib.Misc.enorm4_nonneg ((jointSiteSites b).pos s), Lib.Misc.enorm4_nonneg ((jointSiteSites b).pos s')]
  refine (h a R hR n s s' α β).trans ?_
  have h1 : K a ≤ ∑ a, K a := Finset.single_le_sum (fun a _ => hK a) (Finset.mem_univ a)
  have h2 : P a ≤ ∑ a, P a := Finset.single_le_sum (f := P) (fun a _ => Nat.zero_le _) (Finset.mem_univ a)
  have h3 := pow_le_pow_right₀ hB h2
  have hKS : 0 ≤ (∑ a, K a) * Sz a R := mul_nonneg (Finset.sum_nonneg fun a _ => hK a) hS
  exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hS) h3 (by positivity) hKS

theorem prod_five (A : Fin 5 → ℝ) : ∏ k, A k = A 0 * A 1 * A 2 * A 3 * A 4 := Fin.prod_univ_five A

end YMFlow.M3.Proofs.TwoVertices
