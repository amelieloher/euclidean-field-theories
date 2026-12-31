module

public import Phi44Eps.Statements.S6.BubbleStatements
import Phi44Eps.Proofs.Foundations.Pressure.Cubes
import Phi44Eps.Proofs.S6.Bubble.Proof
import Phi44Eps.Proofs.S6.Cube.Tails
import Phi44Eps.Proofs.S6.Cube.Test
import Phi44Eps.Proofs.S6.Growth.Average
import Phi44Eps.Proofs.S6.Monotone.Axes
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Proposition 6.2: the bubble grows

Paper `paper/phi44eps.tex`, lines 1640–1673. Suppose that `y_R ≥ y₀` and `∑ₓ G_R(x)² < 1/θ`. By the average of the test in a cube (`Growth.average_le`) the sum of `G_R` over the box of side `l ≤ R`
is at least of order `l^{3/2}`, and by the Cauchy–Schwarz inequality at most of this order. So each of the shells `l < |x|_∞ ≤ 2rl`, `l = (2r)^i l₀`, contributes `(5r)^{-3}` to the bubble. The length
`R₀ = max(1, (2r)^m l₀)` with `m > (5r)³/θ` gives a contradiction; no logarithm is needed.

* `Growth.exists_length`: this argument for a function `G` on `ℤ³`.
* `bubbleGrowth`: the target.
-/

public section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace Growth

private theorem sq_mul_sqrt {t : ℝ} (ht : 0 ≤ t) : (t * √t) ^ 2 = t ^ 3 := by
  rw [mul_pow, Real.sq_sqrt ht]; ring

private theorem mul_sqrt_mono {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : s * √s ≤ t * √t :=
  mul_le_mul h (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _) (hs.trans h)

/-- Steps 1 and 2 of the proof (lines 1645–1666): `l^{3/2} ≤ 2K ∑_{|x| ≤ 2l} G(x)` for `2C ≤ l ≤ R`. -/
private theorem lower_box {G : Site → ℝ} (h0 : ∀ x, 0 ≤ G x) (hm : ∀ x y : Site, (∀ i, |x i| ≤ |y i|) → G y ≤ G x) {C X y₀ R : ℝ} (hC : 0 < C) (hy : 0 < y₀) (hR : 0 < R)
    (hX : y₀ * (R * √R) ≤ X)
    (htest : ∀ n : ℕ, 1 ≤ n → 1 - C / (n : ℝ) ^ (3 / 2 : ℝ) ≤ X⁻¹ * ∑ x ∈ cube n, G x +
      C * ∑ x ∈ cube n, (G x - G ![2 * (n : ℤ) - x 0, x 1, x 2]) / ((n : ℝ) - x 0) ^ (3 / 2 : ℝ))
    {l : ℕ} (hl : 1 ≤ l) (hlC : 2 * C ≤ l) (hlR : (l : ℝ) ≤ R) :
    (l : ℝ) * √(l : ℝ) ≤ 2 * (y₀⁻¹ + 12 * C) * ∑ x ∈ box (2 * l), G x := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := zero_lt_one.trans_le hl1
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  have h := average_le h0 hm hC hX0 htest hl
  have hS0 : 0 ≤ ∑ x ∈ box (2 * l), G x := sum_nonneg fun x _ => h0 x
  have hw : 0 < (l : ℝ) * √(l : ℝ) := by positivity
  have hwl : (l : ℝ) ≤ l * √(l : ℝ) := le_mul_of_one_le_right hl0.le (Real.one_le_sqrt.2 hl1)
  have hwX : y₀ * (l * √(l : ℝ)) ≤ X := (mul_le_mul_of_nonneg_left (mul_sqrt_mono hl0.le hlR) hy.le).trans hX
  generalize (l : ℝ) * √(l : ℝ) = w at *
  generalize ∑ x ∈ box (2 * l), G x = S at *
  have h1 : X⁻¹ ≤ y₀⁻¹ / w := by
    rw [div_eq_mul_inv, ← mul_inv]
    exact inv_anti₀ (by positivity) hwX
  have h2 := h.trans (mul_le_mul_of_nonneg_right (add_le_add_left h1 _) hS0)
  have h3 := mul_le_mul_of_nonneg_left h2 hw.le
  have e1 : w * (1 - C / w) = w - C := by field_simp
  have e2 : w * ((y₀⁻¹ / w + 12 * C / w) * S) = (y₀⁻¹ + 12 * C) * S := by field_simp
  rw [e1, e2] at h3
  linarith

/-- The upper bound of line 1663, by the Cauchy–Schwarz inequality. -/
private theorem upper_box {G : Site → ℝ} {B : ℝ} (hB : 0 ≤ B) (hs : ∀ F : Finset Site, ∑ x ∈ F, G x ^ 2 ≤ B) {l : ℕ} (hl : 1 ≤ l) :
    ∑ x ∈ box l, G x ≤ √(27 * B) * (l * √(l : ℝ)) := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (by positivity), sq_mul_sqrt (by positivity)]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [Pressure.card_box]
  push_cast
  have h1 : (2 * (l : ℝ) + 1) ^ 3 ≤ (3 * l) ^ 3 := by gcongr; linarith
  calc (2 * (l : ℝ) + 1) ^ 3 * ∑ x ∈ box l, G x ^ 2 ≤ (3 * l) ^ 3 * B := mul_le_mul h1 (hs _) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by ring

/-- The contribution of one shell (line 1668). -/
private theorem shell_le {G : Site → ℝ} {l r : ℕ} (hl : 1 ≤ l) (hr : 1 ≤ r) (h : (l : ℝ) * √(l : ℝ) ≤ ∑ x ∈ box (2 * (r * l)), G x - ∑ x ∈ box l, G x) :
    1 / (5 * (r : ℝ)) ^ 3 ≤ ∑ x ∈ box (2 * (r * l)), G x ^ 2 - ∑ x ∈ box l, G x ^ 2 := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrl : l ≤ 2 * (r * l) := by nlinarith
  have hsub : box l ⊆ box (2 * (r * l)) := fun x hx => mem_box.2 fun i => (mem_box.1 hx i).trans (by exact_mod_cast hrl)
  rw [← sum_sdiff_eq_sub hsub] at h ⊢
  set D := box (2 * (r * l)) \ box l
  have hD : ((#D : ℕ) : ℝ) ≤ (5 * r * l) ^ 3 := by
    have h1 : ((#D : ℕ) : ℝ) ≤ ((2 * (2 * (r * l)) + 1) ^ 3 : ℕ) := by
      rw [← Pressure.card_box]
      exact_mod_cast card_le_card sdiff_subset
    refine h1.trans ?_
    push_cast
    have : (1 : ℝ) ≤ r * l := one_le_mul_of_one_le_of_one_le hr1 hl1
    gcongr
    linarith
  have h2 : ((l : ℝ) * √(l : ℝ)) ^ 2 ≤ (∑ x ∈ D, G x) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  rw [sq_mul_sqrt (by positivity)] at h2
  have h3 : (l : ℝ) ^ 3 ≤ (5 * r * l) ^ 3 * ∑ x ∈ D, G x ^ 2 :=
    (h2.trans sq_sum_le_card_mul_sum_sq).trans (mul_le_mul_of_nonneg_right hD (sum_nonneg fun _ _ => sq_nonneg _))
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left (a := (l : ℝ) ^ 3) ?_ (by positivity)
  calc (l : ℝ) ^ 3 * 1 ≤ (5 * r * l) ^ 3 * ∑ x ∈ D, G x ^ 2 := by rw [mul_one]; exact h3
    _ = _ := by ring

/-- The proof of Proposition 6.2 for a function `G` on `ℤ³`. The length depends only on `y₀`, `B = 1/θ` and the constant `C` of Lemma 6.9; `X` stands for `χ_R`. -/
private theorem exists_length {y₀ B C : ℝ} (hy : 0 < y₀) (hB : 0 ≤ B) (hC : 0 < C) : ∃ R₀ : ℝ, 1 ≤ R₀ ∧
    ∀ (G : Site → ℝ) (X R : ℝ), (∀ x, 0 ≤ G x) → (∀ x y : Site, (∀ i, |x i| ≤ |y i|) → G y ≤ G x) → R₀ ≤ R → y₀ * (R * √R) ≤ X →
      (∀ n : ℕ, 1 ≤ n → 1 - C / (n : ℝ) ^ (3 / 2 : ℝ) ≤ X⁻¹ * ∑ x ∈ cube n, G x +
        C * ∑ x ∈ cube n, (G x - G ![2 * (n : ℤ) - x 0, x 1, x 2]) / ((n : ℝ) - x 0) ^ (3 / 2 : ℝ)) →
      ¬ ∀ F : Finset Site, ∑ x ∈ F, G x ^ 2 ≤ B := by
  set K := y₀⁻¹ + 12 * C with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨a, ha⟩ := exists_nat_ge (2 * C)
  obtain ⟨b, hb⟩ := exists_nat_ge (2 * K * (√(27 * B) + 1))
  set l₀ := a + 1 with hl₀
  set r := b + 1 with hr
  have hr1 : 1 ≤ r := by omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  have hrb : 2 * K * (√(27 * B) + 1) ≤ r := hb.trans (by rw [hr]; push_cast; linarith)
  obtain ⟨m, hm⟩ := exists_nat_gt (B * (5 * (r : ℝ)) ^ 3)
  refine ⟨max 1 (((2 * r) ^ m * l₀ : ℕ) : ℝ), le_max_left _ _, fun G X R h0 hmono hR hX htest hs => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hRm : (((2 * r) ^ m * l₀ : ℕ) : ℝ) ≤ R := (le_max_right _ _).trans hR
  have key : ∀ i ≤ m, (i : ℝ) * (1 / (5 * (r : ℝ)) ^ 3) ≤ ∑ x ∈ box ((2 * r) ^ i * l₀), G x ^ 2 := by
    intro i
    induction i with
    | zero => exact fun _ => by simpa using sum_nonneg fun x _ => sq_nonneg (G x)
    | succ i ih =>
      intro hi
      have ih := ih (by omega)
      have hl : l₀ ≤ (2 * r) ^ i * l₀ := Nat.le_mul_of_pos_left _ (by positivity)
      have hnext : (2 * r) ^ (i + 1) * l₀ = 2 * (r * ((2 * r) ^ i * l₀)) := by ring
      have hle : (2 * r) ^ (i + 1) * l₀ ≤ (2 * r) ^ m * l₀ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hi)
      rw [hnext] at hle ⊢
      set l := (2 * r) ^ i * l₀
      have hl1 : 1 ≤ l := by omega
      have hrl : l ≤ r * l := Nat.le_mul_of_pos_left _ hr1
      have hlc : (l : ℝ) ≤ ((r * l : ℕ) : ℝ) := by exact_mod_cast hrl
      have hlow := lower_box h0 hmono hC hy (zero_lt_one.trans_le hR1) hX htest (l := r * l) (hl1.trans hrl)
        (ha.trans (by exact_mod_cast (by omega : a ≤ r * l))) (le_trans (by exact_mod_cast (by omega : r * l ≤ (2 * r) ^ m * l₀)) hRm)
      have hup := upper_box hB hs hl1
      have hw : 0 ≤ (l : ℝ) * √(l : ℝ) := by positivity
      have h1 : (r : ℝ) * (l * √(l : ℝ)) ≤ ((r * l : ℕ) : ℝ) * √((r * l : ℕ) : ℝ) := by
        rw [← mul_assoc, ← Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlc) (Nat.cast_nonneg _)
      have h2 : 2 * K * ((√(27 * B) + 1) * (l * √(l : ℝ))) ≤ 2 * K * ∑ x ∈ box (2 * (r * l)), G x := by
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_right hrb hw).trans (h1.trans hlow)
      have h3 := le_of_mul_le_mul_left h2 (by positivity)
      have h4 := shell_le (G := G) hl1 hr1 (by linarith)
      push_cast
      linarith
  have h := (key m le_rfl).trans (hs _)
  rw [mul_one_div, div_le_iff₀ (by positivity)] at h
  linarith

/-- Line 1660: `χ_R ≥ y₀ R^{3/2}` for `R ≥ 1`, since `Γ(1 - α/2) ≥ 1` and `α ≥ 3/2`. -/
private theorem le_cutChi {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 5) {g : ℝ≥0∞} {lam R y₀ : ℝ} (hR : 1 ≤ R) (hy : 0 < y₀) (h : y₀ ≤ runningMass ε g lam R) :
    y₀ * (R * √R) ≤ cutChi ε g lam R := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hΓ : 1 ≤ Real.Gamma (1 - alphaExp ε / 2) := by
    have h2 : 0 < 1 - alphaExp ε / 2 := by unfold alphaExp; linarith
    have h3 : 1 - alphaExp ε / 2 ≤ 1 := by unfold alphaExp; linarith
    exact Real.Gamma_one.symm.le.trans (Real.Gamma_strictAntiOn_Ioc.antitoneOn ⟨h2, h3⟩ ⟨one_pos, le_rfl⟩ h3)
  have hp : 0 < R ^ alphaExp ε := Real.rpow_pos_of_pos hR0 _
  have hpow : R * √R ≤ R ^ alphaExp ε := by
    rw [← rpow_three_halves hR0.le]
    exact Real.rpow_le_rpow_of_exponent_le hR (by unfold alphaExp; linarith)
  have e : runningMass ε g lam R = cutChi ε g lam R / (R ^ alphaExp ε * Real.Gamma (1 - alphaExp ε / 2)) := by
    rw [runningMass, cutMass, Real.rpow_neg hR0.le]
    field_simp
  rw [e, le_div_iff₀ (by positivity)] at h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hy.le) h
  exact hpow.trans (le_mul_of_one_le_right hp.le hΓ)

end Growth

/-- **Proposition 6.2, Growth of the bubble** (`p.bubblegrowth`, line 1151). -/
theorem bubbleGrowth : Phi44Eps.BubbleGrowth.Stmt := by
  intro y₀ hy θ hθ
  obtain ⟨C, hC, htest⟩ := cubeTest θ hθ
  obtain ⟨_, hmono⟩ := twoPointMonotone
  obtain ⟨R₀, hR₀, hgrow⟩ := Growth.exists_length hy (one_div_pos.2 hθ).le hC
  refine ⟨R₀, by linarith, fun ε h0 h1 g hg lam hlam R hR hχ hmass => ?_⟩
  have hR1 : 1 ≤ R := hR₀.trans hR
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hgb : IsFerroParam g (-lam) := ⟨hg, fun h => neg_pos.2 (hlam h)⟩
  obtain ⟨hex, hsum, -, -, hu⟩ := couplingBubble ε h0 h1 g hg lam hlam R hR0 hχ
  have hB : 1 / θ ≤ bubbleSum ε g lam R := by
    by_contra hlt
    have hlt := (not_le.1 hlt).le
    refine hgrow (twoPoint (cutLaw ε g lam R 0)) (cutChi ε g lam R) R (CubeSet.twoPoint_cutLaw_nonneg ⟨h0, h1⟩ hgb hR0)
      (hmono ε h0 h1 g hg lam hlam (cutKernel ε R) (Or.inr ⟨R, hR0, rfl⟩)).2.1 hR (Growth.le_cutChi h0 h1 hR1 hy hmass)
      (htest ε h0 h1 g hg lam hlam R hR0 hχ hlt).2 fun F => ?_
    exact (hsum.sum_le_tsum F fun x _ => sq_nonneg _).trans hlt
  refine ⟨hex, hsum, hB, ?_⟩
  -- line 1641: the second bound follows from the first one and (e.bubble)
  have hp : 0 < R ^ ε := Real.rpow_pos_of_pos hR0 ε
  rw [Real.rpow_neg hR0.le, mul_assoc, inv_mul_eq_div, div_le_iff₀ hp] at hu
  rcases le_total (runningCoupling ε g lam R) 0 with hc | hc
  · exact hc.trans (by positivity)
  have hB' : 1 / θ ≤ bubble ε g lam R := hB.trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)
  have h := (mul_le_mul_of_nonneg_left hB' hc).trans hu
  rw [mul_one_div, div_le_iff₀ hθ] at h
  linarith

end Phi44Eps.Proofs
