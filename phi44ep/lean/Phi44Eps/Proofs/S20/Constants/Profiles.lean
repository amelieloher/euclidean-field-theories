module

public import Phi44Eps.Proofs.S20.Constants.Compare
public import Phi44Eps.Proofs.S20.Constants.Scaled
public import Phi44Eps.Proofs.S20.Constants.Symbols
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.S20.Kernels.Levels

/-!
# The multipliers as functions of the scaled momentum (Lemma 20.12)

Paper `paper/phi44eps.tex`, lines 9148–9153, 9160 and 9169–9175. With `M = Ξ r_t` and the momentum `p = q/M` the multipliers of `Ψ_{t,t}`, `𝒞ᵘ_{t,t'}` and `k_t k_{t'}` are close to `M^α e^{-|q|^α}/|q|^α`,
`M^α e^{-(1+v)|q|^α}/|q|^α` and `e^{-(1+v)|q|^α}`, `v = e^{-α(t'-t)}`, in the sense of `CloseTo`: the relative error is small if `|q|` lies between `3 Ξ^{-1/2} e^{t'-t}` and `Ξ^{1/2}`, and bounded otherwise.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.LowerConst

open LowerKernel

private theorem combine {c δ β T b κ G : ℝ} {q : Space} (hc : 1 ≤ c) (hδ : 0 ≤ δ) (hb : 0 ≤ b) (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (g0 : 0 ≤ G) (g1 : G ≤ c) (g2 : |G - 1| ≤ δ)
    (hbad : κ = 1 ∨ ‖q‖ ≤ β ∨ T ≤ ‖q‖) : 0 ≤ κ * G * b ∧ κ * G * b ≤ c * b ∧ |κ * G * b - b| ≤ relErr c δ β T q * b := by
  have h2 : κ * G ≤ c := (mul_le_of_le_one_left g0 h1).trans g1
  have h3 : 0 ≤ κ * G := mul_nonneg h0 g0
  refine ⟨by positivity, mul_le_mul_of_nonneg_right h2 hb, ?_⟩
  rw [show κ * G * b - b = (κ * G - 1) * b by ring, abs_mul, abs_of_nonneg hb]
  refine mul_le_mul_of_nonneg_right ?_ hb
  have h4 : |κ * G - 1| ≤ c := by rw [abs_le]; constructor <;> linarith
  unfold relErr
  rcases hbad with h | h | h
  · rw [h, one_mul]
    refine g2.trans ?_
    split_ifs <;> linarith
  · rw [ite_eq_left h]; split_ifs <;> linarith
  · rw [ite_eq_left h]; split_ifs <;> linarith

private theorem near_mul {k W V L θ R η : ℝ} (hk : 1 ≤ k) (hL : 0 ≤ L) (hηL : η ≤ L) (hV : 0 ≤ V) (hθ : 0 ≤ θ ∧ θ ≤ k ∧ |θ - 1| ≤ k * L) (h1 : 1 ≤ R) (h2 : R ≤ W)
    (h3 : R - 1 ≤ V * η) : 0 ≤ θ * R ∧ θ * R ≤ k * W + V ∧ |θ * R - 1| ≤ (k * W + V) * L := by
  obtain ⟨a, b, c⟩ := hθ
  have hW : 1 ≤ W := h1.trans h2
  refine ⟨by positivity, ?_, ?_⟩
  · have := mul_le_mul b h2 (by linarith) (by linarith)
    linarith
  · calc |θ * R - 1| = |(θ - 1) * R + (R - 1)| := by congr 1; ring
      _ ≤ |θ - 1| * R + (R - 1) := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_of_nonneg (show 0 ≤ R by linarith), abs_of_nonneg (show 0 ≤ R - 1 by linarith)]
      _ ≤ k * L * W + V * L := by
        have := mul_le_mul_of_nonneg_left hηL hV
        have := mul_le_mul c h2 (by linarith) (by positivity)
        linarith
      _ = _ := by ring

/-- The three multipliers at the scale `M = Ξ r_t`. -/
theorem exists_closeTo : ∃ c : ℝ, 1 ≤ c ∧ ∀ B : LowerBlock, Valid B → ∀ t t' : ℝ, 0 ≤ t → t ≤ t' → B.Ξ ≤ B.len t →
    ContinuousOn (B.symPsi t t) (Ici 0) → ContinuousOn (B.symCovU t t') (Ici 0) → ContinuousOn (B.symk t * B.symk t') (Ici 0) →
    CloseTo c (c * levelErr B t) (3 * B.Ξ ^ (-(1 / 2) : ℝ)) (B.Ξ ^ (1 / 2 : ℝ)) (lift (B.Ξ * B.len t) ((B.Ξ * B.len t) ^ B.α)⁻¹ (B.symPsi t t)) (profOne B.α 1) ∧
    CloseTo c (c * levelErr B t) (3 * B.Ξ ^ (-(1 / 2) : ℝ) * Real.exp (t' - t)) (B.Ξ ^ (1 / 2 : ℝ))
      (lift (B.Ξ * B.len t) ((B.Ξ * B.len t) ^ B.α)⁻¹ (B.symCovU t t')) (profOne B.α (1 + Real.exp (-(B.α * (t' - t))))) ∧
    CloseTo c (c * levelErr B t) (3 * B.Ξ ^ (-(1 / 2) : ℝ) * Real.exp (t' - t)) (B.Ξ ^ (1 / 2 : ℝ))
      (lift (B.Ξ * B.len t) 1 (B.symk t * B.symk t')) (profZero B.α (1 + Real.exp (-(B.α * (t' - t))))) := by
  obtain ⟨k, hk, hmult⟩ := exists_multipliers
  set W := 4 * Real.exp 144 with hW
  set V := 1000 * Real.exp 144 with hV
  have hV1 : 1 ≤ V := by
    have := Real.one_le_exp (show (0 : ℝ) ≤ 144 by norm_num)
    linarith
  have hW0 : 0 < W := by positivity
  have hc : 1 ≤ k * W + V := by nlinarith
  refine ⟨k * W + V, hc, fun B hB t t' ht htt hr c1 c2 c3 => ?_⟩
  have hΞ : 0 < B.Ξ := by linarith [hB.two_le]
  have hΞ1 : 1 ≤ B.Ξ := by linarith [hB.two_le]
  obtain ⟨a1, a2⟩ := alpha_bounds hB.ε_pos hB.ε_le
  have hL := levelErr_nonneg hB t
  have hηL : B.Ξ ^ (-(1 / 2) : ℝ) ≤ levelErr B t := by
    have : 0 ≤ B.Ξ ^ 3 * Real.exp (-t) := by positivity
    unfold levelErr; linarith
  have hδ : 0 ≤ (k * W + V) * levelErr B t := by positivity
  set v := Real.exp (-(B.α * (t' - t))) with hv
  have hv0 : 0 < v := Real.exp_pos _
  have hv1 : v ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hTM : B.Ξ ^ (1 / 2 : ℝ) ≤ B.Ξ * B.len t := by
    have h1 : B.Ξ ^ (1 / 2 : ℝ) ≤ B.Ξ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hΞ1 (by norm_num)
    rw [Real.rpow_one] at h1
    exact h1.trans (le_mul_of_one_le_right hΞ.le (hΞ1.trans hr))
  -- the pointwise statement for one multiplier
  have main (β m : ℝ) (S : ℝ → ℝ) (b : Space → ℝ) (hb : ∀ q, 0 ≤ b q)
      (h : ∀ q : Space, 0 < ‖q‖ → ‖q‖ ≤ B.Ξ * B.len t → ∃ κ G : ℝ, 0 ≤ κ ∧ κ ≤ 1 ∧ 0 ≤ G ∧ G ≤ k * W + V ∧ |G - 1| ≤ (k * W + V) * levelErr B t ∧
        (κ = 1 ∨ ‖q‖ ≤ β ∨ B.Ξ ^ (1 / 2 : ℝ) ≤ ‖q‖) ∧ m * S (lapSymbol ((B.Ξ * B.len t)⁻¹ • q)) = κ * G * b q) (q : Space) (hq : 0 < ‖q‖) :
      0 ≤ lift (B.Ξ * B.len t) m S q ∧ lift (B.Ξ * B.len t) m S q ≤ (k * W + V) * b q ∧
        |lift (B.Ξ * B.len t) m S q - b q| ≤ relErr (k * W + V) ((k * W + V) * levelErr B t) β (B.Ξ ^ (1 / 2 : ℝ)) q * b q := by
    by_cases hqM : ‖q‖ ≤ B.Ξ * B.len t
    · obtain ⟨κ, G, h1, h2, h3, h4, h5, h6, h7⟩ := h q hq hqM
      rw [lift, ite_eq_left hqM, h7]
      exact combine hc hδ (hb q) h1 h2 h3 h4 h5 h6
    · have h1 := combine (q := q) (β := β) (T := B.Ξ ^ (1 / 2 : ℝ)) (G := 1) (κ := 0) hc hδ (hb q) le_rfl zero_le_one zero_le_one hc (by simpa using hδ) (Or.inr (Or.inr (hTM.trans (not_le.1 hqM).le)))
      rw [lift, ite_eq_right hqM]
      simpa using h1
  have hX0 (q : Space) : 0 ≤ lapSymbol ((B.Ξ * B.len t)⁻¹ • q) := Fourier.lapSymbol_nonneg _
  have ff (E Y Y' : ℝ) : Real.exp (-E) * cutPart B.Ξ Y * (Real.exp (-(v * E)) * cutPart B.Ξ Y') = cutPart B.Ξ Y * cutPart B.Ξ Y' * Real.exp (-((1 + v) * E)) := by
    rw [show -((1 + v) * E) = -E + -(v * E) by ring, Real.exp_add]; ring
  refine ⟨?_, ?_, ?_⟩
  · have P := main (3 * B.Ξ ^ (-(1 / 2) : ℝ)) ((B.Ξ * B.len t) ^ B.α)⁻¹ (B.symPsi t t) (profOne B.α 1) (profOne_nonneg _ _) fun q hq hqM => by
      obtain ⟨E, Y, Y', e0, e1, -, e3, e4, -, e6⟩ := scaled_facts hB htt hr hq hqM
      obtain ⟨⟨θ, hθ, hθe⟩, -, -⟩ := hmult B hB t t' _ ht htt (hX0 q)
      by_cases hcut : cutPart B.Ξ Y = 0
      · refine ⟨0, 1, le_rfl, zero_le_one, zero_le_one, hc, by simpa using hδ, ?_, ?_⟩
        · exact Or.inr (e4.resolve_left (by rw [hcut]; exact zero_ne_one))
        · rw [hθe, e1, hcut]; ring
      · obtain ⟨⟨R, r1, r2, r3, r4⟩, -⟩ := e6 hcut 1 zero_le_one one_le_two
        obtain ⟨n1, n2, n3⟩ := near_mul hk hL hηL (by linarith) hθ r1 r2 r3
        refine ⟨cutPart B.Ξ Y, θ * R, cutPart_nonneg _ _, cutPart_le_one _ _, n1, n2, n3, e4, ?_⟩
        rw [hθe, e1]
        rw [one_mul] at r4
        linear_combination (Real.exp (-E) * cutPart B.Ξ Y * θ) * e3 + cutPart B.Ξ Y * θ * r4
    exact ⟨measurable_lift _ _ c1, measurable_profOne _ _, fun q hq => (P q hq).1, fun q hq => (P q hq).2.1, fun q hq => (P q hq).2.2⟩
  · have P := main (3 * B.Ξ ^ (-(1 / 2) : ℝ) * Real.exp (t' - t)) ((B.Ξ * B.len t) ^ B.α)⁻¹ (B.symCovU t t') (profOne B.α (1 + v)) (profOne_nonneg _ _) fun q hq hqM => by
      obtain ⟨E, Y, Y', e0, e1, e2, e3, -, e5, e6⟩ := scaled_facts hB htt hr hq hqM
      obtain ⟨-, ⟨θ, hθ, hθe⟩, -⟩ := hmult B hB t t' _ ht htt (hX0 q)
      by_cases hcut : cutPart B.Ξ Y = 0
      · refine ⟨0, 1, le_rfl, zero_le_one, zero_le_one, hc, by simpa using hδ, ?_, ?_⟩
        · exact Or.inr (e5.resolve_left (by rw [hcut, zero_mul]; exact zero_ne_one))
        · rw [hθe, e1, hcut]; ring
      · obtain ⟨⟨R, r1, r2, r3, r4⟩, -⟩ := e6 hcut (1 + v) (by linarith) (by linarith)
        obtain ⟨n1, n2, n3⟩ := near_mul hk hL hηL (by linarith) hθ r1 r2 r3
        refine ⟨cutPart B.Ξ Y * cutPart B.Ξ Y', θ * R, mul_nonneg (cutPart_nonneg _ _) (cutPart_nonneg _ _),
          (mul_le_mul (cutPart_le_one _ _) (cutPart_le_one _ _) (cutPart_nonneg _ _) zero_le_one).trans_eq (one_mul 1), n1, n2, n3, e5, ?_⟩
        rw [hθe, e1, e2, ff]
        linear_combination (cutPart B.Ξ Y * cutPart B.Ξ Y' * Real.exp (-((1 + v) * E)) * θ) * e3 + cutPart B.Ξ Y * cutPart B.Ξ Y' * θ * r4
    exact ⟨measurable_lift _ _ c2, measurable_profOne _ _, fun q hq => (P q hq).1, fun q hq => (P q hq).2.1, fun q hq => (P q hq).2.2⟩
  · have P := main (3 * B.Ξ ^ (-(1 / 2) : ℝ) * Real.exp (t' - t)) 1 (B.symk t * B.symk t') (profZero B.α (1 + v)) (profZero_nonneg _ _) fun q hq hqM => by
      obtain ⟨E, Y, Y', e0, e1, e2, -, -, e5, e6⟩ := scaled_facts hB htt hr hq hqM
      obtain ⟨-, -, θ, hθ, hθe⟩ := hmult B hB t t' _ ht htt (hX0 q)
      by_cases hcut : cutPart B.Ξ Y = 0
      · refine ⟨0, 1, le_rfl, zero_le_one, zero_le_one, hc, by simpa using hδ, ?_, ?_⟩
        · exact Or.inr (e5.resolve_left (by rw [hcut, zero_mul]; exact zero_ne_one))
        · rw [Pi.mul_apply, hθe, e1, hcut]; ring
      · obtain ⟨-, R, r1, r2, r3, r4⟩ := e6 hcut (1 + v) (by linarith) (by linarith)
        obtain ⟨n1, n2, n3⟩ := near_mul hk hL hηL (by linarith) hθ r1 r2 r3
        refine ⟨cutPart B.Ξ Y * cutPart B.Ξ Y', θ * R, mul_nonneg (cutPart_nonneg _ _) (cutPart_nonneg _ _),
          (mul_le_mul (cutPart_le_one _ _) (cutPart_le_one _ _) (cutPart_nonneg _ _) zero_le_one).trans_eq (one_mul 1), n1, n2, n3, e5, ?_⟩
        rw [Pi.mul_apply, hθe, e1, e2, ff]
        linear_combination cutPart B.Ξ Y * cutPart B.Ξ Y' * θ * r4
    exact ⟨measurable_lift _ _ c3, measurable_profZero _ _, fun q hq => (P q hq).1, fun q hq => (P q hq).2.1, fun q hq => (P q hq).2.2⟩

end Phi44Eps.Proofs.LowerConst
