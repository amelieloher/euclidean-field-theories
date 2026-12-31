module

public import SigmaModel.Statements.Cal.ProductSteps
public import SigmaModel.Proofs.Cal.ProductLag.Sequence

/-!
# `CalProductLag`, P2:L5104–5108

The comparison level is i = j - ⌈Λ log(2+b_j)⌉, truncated at zero, for every j. If it is not
zero, its depth is at least the lag, which dominates B log(2+b_i). Between i and j each factor
of the product is 1 + O(1/b_j) by the calibration (P2:L5011–5021), and the strengths differ by
O(j-i) by the one-step clock estimate (P2:L2959–2970). The total relative error is
O(log(2+b_j)/b_j) = O(b_j^(-1/2)). The argument for a sequence is in `Sequence`.
-/

public section

namespace SigmaModel

open Compact Stiff Cal

namespace CalProductLag

/-- The one-step clock estimate bounds the change of the strength by a constant. -/
private theorem abs_step_le {b b' γ C ρ c m : ℝ} {k : ℕ}
    (h : |b' - b + γ + γ / (2 * Real.pi * b)| ≤
      C * (ρ ^ k + b ^ (-(3 / 2 : ℝ)) + Real.exp (-c * m)))
    (hb : 1 ≤ b) (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hc : 0 ≤ c) (hm : 0 ≤ m) :
    |b' - b| ≤ 3 * C + 2 * |γ| := by
  have h1 : ρ ^ k ≤ 1 := pow_le_one₀ hρ0 hρ1
  have h2 : b ^ (-(3 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb (by norm_num)
  have h3 : Real.exp (-c * m) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h4 : |γ / (2 * Real.pi * b)| ≤ |γ| := by
    have hd : 1 ≤ 2 * Real.pi * b := by nlinarith [Real.pi_gt_three]
    rw [abs_div, abs_of_pos (lt_of_lt_of_le one_pos hd)]
    exact div_le_self (abs_nonneg _) hd
  have h5 : |b' - b + γ + γ / (2 * Real.pi * b)| ≤ 3 * C :=
    h.trans (by nlinarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) hC])
  have h6 := abs_le.mp h4
  have h7 := abs_le.mp h5
  rw [abs_le]
  constructor <;> linarith [le_abs_self γ, neg_le_abs γ]

/-- The bounded increments of the strengths of a chain. P2:L2959–2970. -/
private theorem chain_steps {s : Schedule} {hs : s.Valid} (D : Chain s hs) {C C₁ c ρ : ℝ}
    (hD : D.ClockBounds C C₁ c ρ) (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hc : 0 ≤ c)
    (hH : 1 ≤ s.H) :
    ∀ m < s.J, |D.b (m + 1 : ℕ) - D.b m| ≤ 3 * C + 2 * |stiffGamma s.n s.L| := by
  obtain ⟨-, -, hHb, hstep, -, -⟩ := hD
  intro m hm
  exact abs_step_le (hstep ⟨m, hm⟩) (hH.trans (hHb m hm.le)) hC hρ0 hρ1 hc (Nat.cast_nonneg _)

/-- A strength is at most a multiple of the strengths at earlier levels. -/
private theorem chain_compare {s : Schedule} {hs : s.Valid} (D : Chain s hs) {C C₁ c ρ : ℝ}
    (hD : D.ClockBounds C C₁ c ρ) (hC : 0 < C) (hH : 1 ≤ s.H) :
    ∀ j ≤ s.J, ∀ m ≤ j, D.b j ≤ (1 + C ^ 2) * D.b m := by
  obtain ⟨-, -, hHb, -, hgrowth, -⟩ := hD
  intro j hj m hm
  have hmJ : m ≤ s.J := hm.trans hj
  have hupper := (hgrowth j hj).2.2
  have hlower := (hgrowth m hmJ).2.1
  rw [div_le_iff₀ hC] at hlower
  have hdepth : ((s.J - j : ℕ) : ℝ) ≤ ((s.J - m : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_left hm s.J
  have h1 : D.b j ≤ C * (D.b m * C) :=
    hupper.trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
  nlinarith [hH.trans (hHb m hmJ)]

/-- The signs and sizes of the clock constants of valid rules. -/
private theorem rules_signs {r : Cal.Rules} (hr : r.Valid) :
    3 ≤ r.n ∧ 0 < r.CL ∧ 0 < r.cρ ∧ 0 < r.ρ ∧ r.ρ < 1 := by
  have hn := hr.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hCL, -, -, -, -, -, -, -, -, -, -, -, -,
    -, h1, h2, h3, -⟩ := hr
  exact ⟨hn, hCL, h1, h2, h3⟩

private theorem spinNu_one_nonneg {n : ℕ} (hn : 3 ≤ n) : 0 ≤ spinNu n 1 := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [spinNu, harmonicExponent]
  push_cast
  exact div_nonneg (div_nonneg (by linarith) (by linarith)) zero_le_two

/-- The statement for one choice of valid rules; the threshold for H is one. -/
private theorem of_valid {r : Cal.Rules} (hr : r.Valid) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ b₀ Cz : ℝ, 1 ≤ b₀ → 0 < Cz →
    ∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧
    ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), H₀ ≤ s.H →
    ∀ E : Reference D true, E.Valid r → ∀ z, ZSpec E b₀ Cz z →
    ∀ j : Fin (s.J+1), 0 < calProduct s z j ∧
      ∃ i : Fin (s.J+1), i ≤ j ∧ 0 < calProduct s z i ∧
        (i = 0 ∨ B*logScale (D.b i.val) ≤ depth i) ∧
        spinNoise (D.b i.val) ≤ C*spinNoise (D.b j.val) ∧
        |(calProduct s z j/(D.b j.val)^spinNu s.n 1) /
          (calProduct s z i/(D.b i.val)^spinNu s.n 1) - 1| ≤ C*spinNoise (D.b j.val) := by
  obtain ⟨hn3, hCL, hcρ, hρ0, hρ1⟩ := rules_signs hr
  refine ⟨1, le_rfl, fun b₀ Cz _ hCz B hB => ?_⟩
  obtain ⟨C, hC, hlevel⟩ := exists_level (B := B) (K := 3 * r.CL + 2 * |stiffGamma r.n r.L|)
    (Θ := 1 + r.CL ^ 2) (a := Cz) (ν := spinNu r.n 1) hB (by positivity)
    (le_add_of_nonneg_right (sq_nonneg _)) hCz.le (spinNu_one_nonneg hn3)
  refine ⟨C, hC, fun s hs D hH E hE z hz j => ?_⟩
  have hn : s.n = r.n := hE.1.1
  have hL : s.L = r.L := hE.1.2.1
  have hclock : D.ClockBounds r.CL r.C₁ r.cρ r.ρ := hE.1.2.2.2.2.2.2.2.2.2.1
  have hβ : 0 < s.β := by
    obtain ⟨-, -, -, -, h1, h2, -⟩ := hs
    linarith
  have hP : 0 < s.β ^ spinNu s.n 1 := Real.rpow_pos_of_pos hβ _
  have hpos : ∀ l : Fin (s.J + 1), 0 < calProduct s z l := fun l =>
    mul_pos hP (Finset.prod_pos fun k _ => (hz k).1)
  have hsteps := chain_steps D hclock hCL.le hρ0.le hρ1.le hcρ.le hH
  rw [hn, hL] at hsteps
  have hb1 : ∀ m ≤ s.J, 1 ≤ D.b m := fun m hm => hH.trans (hclock.2.2.1 m hm)
  have hfac : ∀ q : Fin s.J, 0 < z q ∧ |1 - z q| ≤ 1 / 2 ∧
      |1 - z q| ≤ Cz / D.b (q.val + 1 : ℕ) := fun q =>
    ⟨(hz q).1, (hz q).2.1.trans (min_le_left _ _), (hz q).2.1.trans (min_le_right _ _)⟩
  obtain ⟨i, hij, hdeep, hnoise, herr⟩ := hlevel s.J (fun m => D.b m) z _ hP hb1 hsteps
    (chain_compare D hclock hCL hH) hfac j.val (Nat.lt_succ_iff.mp j.isLt)
  refine ⟨hpos j, ⟨i, lt_of_le_of_lt hij j.isLt⟩, hij, hpos _, ?_, hnoise, ?_⟩
  · exact hdeep.imp_left fun h => Fin.ext h
  · rw [← hn] at herr
    exact herr

end CalProductLag

/-- Logarithmically many steps change the calibrated product by a relative error of the order of
the noise. P2:L5104–5108. -/
theorem CalProductLag.proof : CalProductLag.Stmt := by
  unfold CalProductLag.Stmt ForLargeRules
  intro k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨2, le_rfl, fun L _ _ core _ _ hNoise kpen ζ _ _ _ _ => ⟨1, one_pos, fun τ _ _ =>
    ⟨1, one_pos, fun r _ hr _ _ _ _ _ _ _ => CalProductLag.of_valid hr⟩⟩⟩

end SigmaModel
