module

public import YMFlow.M3.Proofs.Reduction.Lf
public import YMFlow.M3.Proofs.Reduction.Lin

/-!
# l.reduction, helper: sums of sizes of lines, and lines supported far from the diagonal

`Σ_b |f(a,b)||g(b,c)|` is bounded by powers of the weights when one line decays and the other grows polynomially
(`sum_dec_gg`, `sum_gg_dec`, through the line of the sizes `ab`); a line which vanishes for `|x_a - x_b| ≤ ρ` gains
`ρ^{-k}` against `k` more powers of the weights (`lb_far`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {α β γ : Type} {pa : α → Dir → ℝ} {pb : β → Dir → ℝ} {pc : γ → Dir → ℝ}

/-- The line of the sizes. -/
def ab (L : α → β → Lib.Ward.T3) : α → β → Lib.Ward.T3 := fun a b => Lib.Ward.n3 (L a b) • (1 : Lib.Ward.T3)

theorem n3_ab (L : α → β → Lib.Ward.T3) (a : α) (b : β) : Lib.Ward.n3 (ab L a b) = Lib.Ward.n3 (L a b) := by
  rw [ab, Lib.Ward.n3_smul, n3_one, mul_one, abs_of_nonneg (Lib.Ward.n3_nonneg _)]

theorem DecL.ab {L : α → β → Lib.Ward.T3} (h : Lib.Ward.DecL pa pb L) : Lib.Ward.DecL pa pb (ab L) := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, fun K => let ⟨C, hC, hk⟩ := hm K; ⟨C, hC, fun a b => by rw [n3_ab]; exact hk a b⟩⟩

theorem GG.ab {w : α → ℝ} {u : β → ℝ} {L : α → β → Lib.Ward.T3} (h : Lib.Ward.GG w u L) : Lib.Ward.GG w u (ab L) :=
  let ⟨K, C, hC, hk⟩ := h; ⟨K, C, hC, fun a b => by rw [n3_ab]; exact hk a b⟩

theorem mm_ab {f : α → β → Lib.Ward.T3} {g : β → γ → Lib.Ward.T3} {a : α} {c : γ} (hs : Summable fun b => Lib.Ward.n3 (f a b) * Lib.Ward.n3 (g b c)) :
    Lib.Ward.n3 (Lib.Ward.mm (ab f) (ab g) a c) = ∑' b, Lib.Ward.n3 (f a b) * Lib.Ward.n3 (g b c) := by
  have e1 : ∀ b, ab f a b * ab g b c = (Lib.Ward.n3 (f a b) * Lib.Ward.n3 (g b c)) • (1 : Lib.Ward.T3) := fun b => by
    simp only [ab]
    rw [smul_mul_smul_comm, one_mul]
  have hsm : Lib.Ward.Sm fun b => ab f a b * ab g b c := Lib.Ward.Sm.of_le hs fun b => by
    rw [e1, Lib.Ward.n3_smul, n3_one, mul_one, abs_of_nonneg (mul_nonneg (Lib.Ward.n3_nonneg _) (Lib.Ward.n3_nonneg _))]
  have e : Lib.Ward.mm (ab f) (ab g) a c = (∑' b, Lib.Ward.n3 (f a b) * Lib.Ward.n3 (g b c)) • (1 : Lib.Ward.T3) := Lib.Ward.T3.ext fun n => by
    rw [Lib.Ward.mm, ← hsm.coef n, Lib.Ward.T3.smul_apply, ← tsum_mul_right]
    refine tsum_congr fun b => ?_
    rw [e1, Lib.Ward.T3.smul_apply]
  rw [e, Lib.Ward.n3_smul, n3_one, mul_one, abs_of_nonneg (tsum_nonneg fun b => mul_nonneg (Lib.Ward.n3_nonneg _) (Lib.Ward.n3_nonneg _))]

/-- **A decaying line against a line of polynomial growth.** -/
theorem sum_dec_gg (hb : Lib.Ward.IsWt fun b => 1 + enorm4 (pb b)) {f : α → β → Lib.Ward.T3} {g : β → γ → Lib.Ward.T3} (hf : Lib.Ward.DecL pa pb f)
    (hg : Lib.Ward.GG (fun b => 1 + enorm4 (pb b)) (fun c => 1 + enorm4 (pc c)) g) :
    ∃ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a c, Summable (fun b => Lib.Ward.n3 (f a b) * Lib.Ward.n3 (g b c)) ∧
      ∑' b, Lib.Ward.n3 (f a b) * Lib.Ward.n3 (g b c) ≤ C * ((1 + enorm4 (pa a)) ^ K * (1 + enorm4 (pc c)) ^ K) := by
  obtain ⟨hs, K, C, hC, hk⟩ := mm_dec_gg hb (DecL.ab hf) (GG.ab hg)
  refine ⟨K, C, hC, fun a c => ?_⟩
  have hs' : Summable fun b => Lib.Ward.n3 (f a b) * Lib.Ward.n3 (g b c) := (hs a c).congr fun b => by rw [n3_ab, n3_ab]
  exact ⟨hs', by rw [← mm_ab hs']; exact hk a c⟩

/-- **A line of polynomial growth against a decaying line.** -/
theorem sum_gg_dec (hb : Lib.Ward.IsWt fun b => 1 + enorm4 (pb b)) {f : α → β → Lib.Ward.T3} {g : β → γ → Lib.Ward.T3}
    (hf : Lib.Ward.GG (fun a => 1 + enorm4 (pa a)) (fun b => 1 + enorm4 (pb b)) f) (hg : Lib.Ward.DecL pc pb fun c b => g b c) :
    ∃ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a c, Summable (fun b => Lib.Ward.n3 (f a b) * Lib.Ward.n3 (g b c)) ∧
      ∑' b, Lib.Ward.n3 (f a b) * Lib.Ward.n3 (g b c) ≤ C * ((1 + enorm4 (pa a)) ^ K * (1 + enorm4 (pc c)) ^ K) := by
  obtain ⟨hs, K, C, hC, hk⟩ := Lib.Ward.mm_gg_dec (g := ab g) hb (GG.ab hf) (DecL.ab hg)
  refine ⟨K, C, hC, fun a c => ?_⟩
  have hs' : Summable fun b => Lib.Ward.n3 (f a b) * Lib.Ward.n3 (g b c) := (hs a c).congr fun b => by rw [n3_ab, n3_ab]
  exact ⟨hs', by rw [← mm_ab hs']; exact hk a c⟩

/-- Away from the diagonal the weights beat the distance. -/
theorem far_le {x y : Dir → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (h : ρ < enorm4 (x - y)) (k : ℕ) :
    1 ≤ ρ⁻¹ ^ k * ((1 + enorm4 x) * (1 + enorm4 y)) ^ k := by
  have h1 : enorm4 (x - y) ≤ (1 + enorm4 x) * (1 + enorm4 y) := by
    have := Lib.Taylor.enorm4_add_le x (-y)
    rw [Lib.Taylor.enorm4_neg, ← sub_eq_add_neg] at this
    nlinarith [Lib.Misc.enorm4_nonneg x, Lib.Misc.enorm4_nonneg y]
  rw [← mul_pow]
  refine one_le_pow₀ ?_
  rw [inv_mul_eq_div, le_div_iff₀ hρ, one_mul]
  linarith

/-- **A line which vanishes near the diagonal.** -/
theorem lb_far {L : α → β → Lib.Ward.T3} {B ρ : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B) {K : ℕ}
    (hL : ∀ a b, Lib.Ward.n3 (L a b) ≤ B * ((1 + enorm4 (pa a)) ^ K * (1 + enorm4 (pb b)) ^ K))
    (hz : ∀ a b, enorm4 (pa a - pb b) ≤ ρ → L a b = 0) (k : ℕ) :
    LB (fun a => 1 + enorm4 (pa a)) (fun b => 1 + enorm4 (pb b)) (K + k) (B * ρ⁻¹ ^ k) L := by
  intro a b
  by_cases h : enorm4 (pa a - pb b) ≤ ρ
  · rw [hz a b h, Lib.Ward.n3_zero]
    have := Lib.Ward.wt_nn (pa a); have := Lib.Ward.wt_nn (pb b)
    positivity
  · have hf := far_le hρ (not_le.1 h) k
    have := Lib.Ward.wt_nn (pa a); have := Lib.Ward.wt_nn (pb b)
    calc Lib.Ward.n3 (L a b) ≤ B * ((1 + enorm4 (pa a)) ^ K * (1 + enorm4 (pb b)) ^ K) := hL a b
      _ ≤ B * ((1 + enorm4 (pa a)) ^ K * (1 + enorm4 (pb b)) ^ K) *
          (ρ⁻¹ ^ k * ((1 + enorm4 (pa a)) * (1 + enorm4 (pb b))) ^ k) :=
        le_mul_of_one_le_right (by positivity) hf
      _ = _ := by rw [mul_pow]; ring

theorem LB.up {w : α → ℝ} {u : β → ℝ} {K K' : ℕ} {ε : ℝ} {L : α → β → Lib.Ward.T3} (h : LB w u K ε L) (hw : ∀ a, 1 ≤ w a)
    (hu : ∀ b, 1 ≤ u b) (hε : 0 ≤ ε) (hK : K ≤ K') : LB w u K' ε L := fun a b =>
  (h a b).trans (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ (hw a) hK) (pow_le_pow_right₀ (hu b) hK)
    (pow_nonneg (zero_le_one.trans (hu b)) _) (pow_nonneg (zero_le_one.trans (hw a)) _)) hε)

theorem LB.add {w : α → ℝ} {u : β → ℝ} {K : ℕ} {ε ε' : ℝ} {L L' : α → β → Lib.Ward.T3} (h : LB w u K ε L)
    (h' : LB w u K ε' L') : LB w u K (ε + ε') fun a b => L a b + L' a b := fun a b =>
  (Lib.Ward.n3_add_le _ _).trans (by have := h a b; have := h' a b; linarith)

end YMFlow.M3.Proofs.Reduction
