module

public import YMFlow.M3.Proofs.TwoVertices.Slot
public import YMFlow.M3.Proofs.TwoVertices.Dom
public import YMFlow.M3.Proofs.TwoVertices.Cancel
import YMFlow.Lib.Misc.Misc06

/-!
# l.twovertices, helper: bounds of the factors at one pair of configurations

The vertices: `|V_j| ≤ K(1+Λ)²e^{-cd}R^j` when `λ ≤ ΛR` (`vtx_le`), with `Λ` for the first configuration (cell point
`0`) and for the second (cell point `y`, `|y| ≤ σR(1+D)`). A lead at two points `P`, `Q` with `P - Q` in the annulus
(`lead_val_le`). The product of a weight and five factors (`five_assemble`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

variable {N : ℕ} {b : ℕ}

theorem KV_nonneg (X : Lie N) (k : ℕ) : 0 ≤ KV N X k := by
  unfold KV; have := BX_pos X; positivity

/-- **A vertex at one configuration.** -/
theorem vtx_le (X : Lie N) {k : ℕ} {V : (Fin (k + 3) → JSlot N) → Fin 3 → ℝ} {Cv cv : ℝ}
    (hV : ∀ cfg (j : Fin 3), |taylorCoeff j (vertexFrame b X V cfg)| ≤ Cv * Real.exp (-(cv * cfgDist b cfg)))
    {R Λ : ℝ} (hR : 1 ≤ R) (hΛ : 0 ≤ Λ) (cfg : Fin (k + 3) → JSlot N)
    (hl : lamCfg b cfg (ptR (sCellPt b (cfg 0).1)) ≤ Λ * R) (j : Fin 3) :
    |V cfg j| ≤ (KV N X k * max Cv 0 * (1 + Λ) ^ 2 * Real.exp (-(cv * cfgDist b cfg))) * R ^ (j : ℕ) := by
  have hV' : ∀ cfg (j : Fin 3), |taylorCoeff j (vertexFrame b X V cfg)| ≤ max Cv 0 * Real.exp (-(cv * cfgDist b cfg)) :=
    fun cfg j => (hV cfg j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  have h := vertex_raw_le X V hV' cfg j
  have hKV := KV_nonneg X k
  set l := lamCfg b cfg (ptR (sCellPt b (cfg 0).1))
  have hl0 : 0 ≤ l := lamCfg_nonneg _ _
  have hj : (j : ℕ) ≤ 2 := by omega
  have h1 : (1 + l) ^ (j : ℕ) ≤ (1 + Λ) ^ 2 * R ^ (j : ℕ) := by
    calc (1 + l) ^ (j : ℕ) ≤ ((1 + Λ) * R) ^ (j : ℕ) := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = (1 + Λ) ^ (j : ℕ) * R ^ (j : ℕ) := mul_pow _ _ _
      _ ≤ (1 + Λ) ^ 2 * R ^ (j : ℕ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hj) (by positivity)
  calc |V cfg j| ≤ KV N X k * max Cv 0 * (1 + l) ^ (j : ℕ) * Real.exp (-(cv * cfgDist b cfg)) := h
    _ ≤ KV N X k * max Cv 0 * ((1 + Λ) ^ 2 * R ^ (j : ℕ)) * Real.exp (-(cv * cfgDist b cfg)) := by gcongr
    _ = _ := by ring

theorem lam_c₁ {k : ℕ} (c : Cfg0 N b k) {R D : ℝ} (hR : 1 ≤ R) (hD : cfgDist b c.1 ≤ D) :
    lamCfg b c.1 (ptR (sCellPt b (c.1 0).1)) ≤ ((k + 1) * (1 + D) ^ 2) * R := by
  have h := lamCfg_le (b := b) c.1
  have h0 := cfgDist_nonneg (b := b) c.1
  rw [c.2, Lib.Misc.ptR_zero, Lib.Misc.enorm4_zero, zero_add] at h
  rw [c.2, Lib.Misc.ptR_zero]
  have h1 : cfgDist b c.1 * cfgDist b c.1 ≤ (1 + D) ^ 2 := by nlinarith
  have h2 : (1 + D) ^ 2 ≤ (1 + D) ^ 2 * R := le_mul_of_one_le_right (by positivity) hR
  calc _ ≤ ((k : ℝ) + 1) * (cfgDist b c.1 * cfgDist b c.1) := h
    _ ≤ ((k : ℝ) + 1) * ((1 + D) ^ 2 * R) := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = _ := by ring

theorem lam_c₂ (hb : 1 ≤ b) {k : ℕ} (y : Pt ℤ) (c : Cfg0 N b k) {R D σ : ℝ} (hR : 1 ≤ R) (hσ : 0 ≤ σ)
    (hD : cfgDist b c.1 ≤ D) (hy : enorm4 (ptR y) ≤ σ * R * (1 + D)) :
    lamCfg b (shiftCfg b y c.1) (ptR (sCellPt b ((shiftCfg b y c.1) 0).1)) ≤ ((k + 1) * (σ + 1) * (1 + D) ^ 2) * R := by
  have h := lamCfg_le (b := b) (shiftCfg b y c.1)
  rw [cellPt_shiftCfg hb y c, cfgDist_shift hb] at h
  rw [cellPt_shiftCfg hb y c]
  have h0 := cfgDist_nonneg (b := b) c.1
  have hD0 : 0 ≤ D := h0.trans hD
  set d := cfgDist b c.1
  have h1 : (enorm4 (ptR y) + d) * d ≤ (σ + 1) * (1 + D) ^ 2 * R := by
    have e1 : (enorm4 (ptR y) + d) * d ≤ (σ * R * (1 + D) + D) * D := by
      have := Lib.Misc.enorm4_nonneg (ptR y)
      exact mul_le_mul (by linarith) hD h0 (by positivity)
    have e2 : (σ * R * (1 + D) + D) * D ≤ (σ + 1) * (1 + D) ^ 2 * R := by
      have : σ * R * (1 + D) * D ≤ σ * R * (1 + D) * (1 + D) := by
        apply mul_le_mul_of_nonneg_left (by linarith); positivity
      have : D * D ≤ (1 + D) ^ 2 * R := by nlinarith
      nlinarith
    linarith
  calc _ ≤ ((k : ℝ) + 1) * ((enorm4 (ptR y) + d) * d) := h
    _ ≤ ((k : ℝ) + 1) * ((σ + 1) * (1 + D) ^ 2 * R) := by gcongr
    _ = _ := by ring

/-! ## Lines -/

theorem lineModel_congr (X : Lie N) (κ : ℝ) {F G : ℕ → LieIdx N → ℝ} (n : ℕ) (α : LieIdx N)
    (h : ∀ j, j ≤ n → ∀ γ, F j γ = G j γ) : lineModel X κ F n α = lineModel X κ G n α := by
  unfold lineModel
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  congr 1
  exact Finset.sum_congr rfl fun γ _ => by rw [h (n - i) (by omega) γ]

theorem KLm_nonneg (X : Lie N) : 0 ≤ KLm X := by
  unfold KLm; have := BX_pos X; positivity

/-- **A lead at two points.** -/
theorem lead_val_le (X : Lie N) {R Mf c : ℝ} {P Q : Dir → ℝ} (hR : 2 ≤ R) (hx1 : 3 * R / 8 ≤ enorm4 (P - Q))
    (hx2 : enorm4 (P - Q) ≤ 7 * R / 2) (hpp : enorm4 P + enorm4 Q ≤ 4 * R) (hc : |c| ≤ 1)
    {f : ℕ → LieIdx N → (Dir → ℝ) → ℝ} (hf : ∀ j : ℕ, j ≤ 2 → ∀ γ, AnnB (f j γ) R (Mf * (R ^ 2) ^ j))
    (n : ℕ) (hn : n ≤ 2) (α : LieIdx N) :
    |lineModel X (Lib.Misc.kU P Q) (fun j γ => c * f j γ (P - Q)) n α| ≤ (KLm X * 37 ^ 2 * 6 * Mf) * (R ^ 2) ^ n := by
  have hS : ∀ j : ℕ, j ≤ 2 → ∀ γ : LieIdx N, QB (0 * (R ^ 2) ^ j) R⁻¹ ((fun _ _ => (0 : ℝ)) j γ)
      ((fun _ _ => (0 : ℝ)) j γ) ((fun _ _ => (0 : ℝ)) j γ) ((fun _ _ => (0 : ℝ)) j γ) := by
    intro j _ γ
    simpa using QB.zero (ε := R⁻¹) (inv_nonneg.mpr (by linarith))
  have h := slot_quad X (D := 0) (u := 0) (u' := 0) (c := c) hR le_rfl (by linarith) hx1 hx2
    (by simpa using hpp) (by rw [Lib.Misc.enorm4_zero]) (by rw [Lib.Misc.enorm4_zero]) hc hS hf n hn α
  have h1 := h.1
  simp only [add_zero, zero_add] at h1
  calc _ ≤ _ := h1
    _ = _ := by ring

/-! ## The product of a weight and five factors -/

theorem five_assemble {W A₀ A₁ A₂ A₃ A₄ K₁ K₂ KA S₀ S₁ S₂ Ψ Z E₁ E₂ E : ℝ} {p₀ p₁ p₂ : ℕ}
    (hZ : 1 ≤ Z) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hKA : 0 ≤ KA) (hS₀ : 0 ≤ S₀) (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂)
    (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (h0 : 0 ≤ A₀) (h1 : 0 ≤ A₁) (h2 : 0 ≤ A₂) (h3 : 0 ≤ A₃) (h4 : 0 ≤ A₄)
    (hA₀ : A₀ ≤ K₁ * (Z ^ p₁ * E₁)) (hA₁ : A₁ ≤ K₂ * (Z ^ p₁ * E₂)) (hA₂ : A₂ ≤ KA * S₀ * Z ^ p₂)
    (hA₃ : A₃ ≤ KA * S₁ * Z ^ p₂) (hA₄ : A₄ ≤ KA * S₂ * Z ^ p₂) (hW : |W| ≤ Ψ * Z ^ p₀) (hE : E₁ * E₂ ≤ E) :
    |W| * (3 ^ 5 * (9 ^ 5 * (A₀ * A₁ * A₂ * A₃ * A₄))) ≤
      (3 ^ 5 * 9 ^ 5 * K₁ * K₂ * KA ^ 3) * (Ψ * (S₀ * S₁ * S₂)) * (Z ^ (p₀ + 2 * p₁ + 3 * p₂) * E) := by
  have hZ0 : 0 ≤ Z := by linarith
  have hΨ : 0 ≤ Ψ * Z ^ p₀ := (abs_nonneg _).trans hW
  have hP : A₀ * A₁ * A₂ * A₃ * A₄ ≤ (K₁ * (Z ^ p₁ * E₁)) * (K₂ * (Z ^ p₁ * E₂)) * (KA * S₀ * Z ^ p₂) *
      (KA * S₁ * Z ^ p₂) * (KA * S₂ * Z ^ p₂) := by gcongr
  have hEE : (K₁ * (Z ^ p₁ * E₁)) * (K₂ * (Z ^ p₁ * E₂)) * (KA * S₀ * Z ^ p₂) * (KA * S₁ * Z ^ p₂) *
      (KA * S₂ * Z ^ p₂) ≤ K₁ * K₂ * KA ^ 3 * (S₀ * S₁ * S₂) * (Z ^ (2 * p₁ + 3 * p₂) * E) := by
    have e : (K₁ * (Z ^ p₁ * E₁)) * (K₂ * (Z ^ p₁ * E₂)) * (KA * S₀ * Z ^ p₂) * (KA * S₁ * Z ^ p₂) *
        (KA * S₂ * Z ^ p₂) = K₁ * K₂ * KA ^ 3 * (S₀ * S₁ * S₂) * (Z ^ (2 * p₁ + 3 * p₂) * (E₁ * E₂)) := by ring
    rw [e]; gcongr
  calc |W| * (3 ^ 5 * (9 ^ 5 * (A₀ * A₁ * A₂ * A₃ * A₄)))
      ≤ (Ψ * Z ^ p₀) * (3 ^ 5 * (9 ^ 5 * (K₁ * K₂ * KA ^ 3 * (S₀ * S₁ * S₂) * (Z ^ (2 * p₁ + 3 * p₂) * E)))) := by
        refine mul_le_mul hW ?_ (by positivity) hΨ
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hP.trans hEE) (by norm_num)) (by norm_num)
    _ = _ := by ring

theorem exp_pair_le {c₁ c₂ d₁ d₂ : ℝ} (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) :
    Real.exp (-(c₁ * d₁)) * Real.exp (-(c₂ * d₂)) ≤ Real.exp (-(min c₁ c₂ * (d₁ + d₂))) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) h₁
  have := mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) h₂
  nlinarith

end YMFlow.M3.Proofs.TwoVertices
