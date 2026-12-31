module

public import Phi44.Defs.S7.Reference

/-!
# Scalar bounds for the carry of a wave

The signal term and the noise terms in `e.Ysym` give two complementary
bounds on the coefficient in `e.carry`, paper lines 3332–3336.
-/

namespace Phi44.Proofs

private theorem smoothing_bounds (p : Fin 4 → ℝ) :
    3 / 4 ≤ 1 - omegaSymbol p / 64 ∧ 1 - omegaSymbol p / 64 ≤ 1 := by
  have hlo : 0 ≤ omegaSymbol p :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))
  have hhi : omegaSymbol p ≤ 16 := by
    unfold omegaSymbol
    calc
      _ ≤ ∑ _ : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun i _ => by
        linarith only [Real.neg_one_le_cos (p i)]
      _ = 16 := by norm_num
  constructor <;> linarith only [hlo, hhi]

private theorem accumulated_noise_nonneg (b m : ℕ) : 0 ≤ tau b m := by
  unfold tau
  positivity

private theorem accumulated_noise_ge_one (b : ℕ) {m : ℕ} (hm : 0 < m) : 1 ≤ tau b m := by
  unfold tau
  have h := Finset.single_le_sum (f := fun h : ℕ => (((b : ℝ) ^ 2)⁻¹) ^ h)
    (fun h _ => by positivity) (Finset.mem_range.mpr hm)
  simpa only [pow_zero] using h

private theorem unit_alias_factor (p : ℝ) : aliasFactor 1 p = 1 := by
  simp only [aliasFactor, Nat.cast_one, one_mul]
  split_ifs with h
  · have hc : Real.cos (p / 2) ≠ 0 := by
      intro hz
      have hh := Real.sin_sq_add_cos_sq (p / 2)
      rw [h, hz] at hh
      norm_num at hh
    exact div_self hc
  · exact div_self h

/-- Keeping one signal term of the alias sum, or only its noise terms,
bounds the carry on either side of the distinguished momentum scale. -/
public theorem coupling_alias_carry_bounds {b m : ℕ} [NeZero b] {N : ℕ}
    (j : TorusSite N) (k : Fin 4 → Fin (b ^ m)) (G : (Fin 4 → Fin (b ^ m)) → ℝ)
    (hG : ∀ a, 0 ≤ G a) (hmass : ∑ a, aliasF (b ^ m) (torusMomentum j) a ^ 2 ≤ 1) :
    let s : ℝ := (b ^ m : ℕ)
    let f := aliasF (b ^ m) (torusMomentum j)
    let B := fun a => 1 - omegaSymbol (aliasMomentum (b ^ m) (torusMomentum j) a) / 64
    let V := tau b m + s⁻¹ ^ 2 * ∑ a, f a ^ 2 * (B a ^ 2 * G a + B a / 64)
    let carry := B k * G k * |f k| / (s * V)
    3 / 256 ≤ V ∧
      (∀ δ > 0, δ ≤ |f k| → carry ≤ 4 * s / (3 * δ)) ∧
      (∀ ω > 0, G k ≤ ω⁻¹ → carry ≤ (256 / 3) / (s * ω)) := by
  intro s f B V carry
  have hs : 0 < s := by
    change (0 : ℝ) < ((b ^ m : ℕ) : ℝ)
    exact Nat.cast_pos.mpr (NeZero.pos _)
  have hB (a) : 3 / 4 ≤ B a ∧ B a ≤ 1 := smoothing_bounds _
  have hB₀ (a) : 0 < B a := (by norm_num : (0 : ℝ) < 3 / 4).trans_le (hB a).1
  have hterm (a) : 0 ≤ f a ^ 2 * (B a ^ 2 * G a + B a / 64) := by
    have := hG a
    have := hB₀ a
    positivity
  have hV : 3 / 256 ≤ V := by
    by_cases hm : m = 0
    · have hs₁ : s = 1 := by simp [s, hm]
      have hmass' : ∑ a, f a ^ 2 = 1 := by
        dsimp only [f]
        subst m
        simp only [pow_zero, aliasF, unit_alias_factor, Finset.prod_const_one, one_pow, Finset.sum_const,
          Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const_one, one_nsmul]
      have hsum : (∑ a, f a ^ 2 * (3 / 256 : ℝ)) ≤
          ∑ a, f a ^ 2 * (B a ^ 2 * G a + B a / 64) := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        nlinarith only [(hB a).1, mul_nonneg (sq_nonneg (B a)) (hG a)]
      rw [← Finset.sum_mul, hmass', one_mul] at hsum
      dsimp only [V]
      rw [hs₁, inv_one, one_pow, one_mul]
      exact hsum.trans (le_add_of_nonneg_left (accumulated_noise_nonneg b m))
    · have ht := accumulated_noise_ge_one b (Nat.pos_of_ne_zero hm)
      exact (by norm_num : (3 / 256 : ℝ) ≤ 1).trans
        (ht.trans (le_add_of_nonneg_right
          (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ => hterm a))))
  have hV₀ : 0 < V := (by norm_num : (0 : ℝ) < 3 / 256).trans_le hV
  have hf : |f k| ≤ 1 := by
    have h := Finset.single_le_sum (f := fun a => f a ^ 2)
      (fun a _ => sq_nonneg (f a)) (Finset.mem_univ k)
    change ∑ a, f a ^ 2 ≤ 1 at hmass
    have h := h.trans hmass
    rw [← sq_abs (f k)] at h
    nlinarith only [h, abs_nonneg (f k)]
  refine ⟨hV, ?_, ?_⟩
  · intro δ hδ hδf
    have hf₀ : 0 < |f k| := hδ.trans_le hδf
    have hsingle := Finset.single_le_sum (f := fun a => f a ^ 2 * (B a ^ 2 * G a + B a / 64))
      (fun a _ => hterm a) (Finset.mem_univ k)
    have hsignal : s⁻¹ ^ 2 * (|f k| ^ 2 * (B k ^ 2 * G k)) ≤ V := by
      rw [sq_abs]
      refine (mul_le_mul_of_nonneg_left ?_ (sq_nonneg s⁻¹)).trans
        (le_add_of_nonneg_left (accumulated_noise_nonneg b m))
      exact (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (div_nonneg (hB₀ k).le (by norm_num))) (sq_nonneg _)).trans hsingle
    have hcoeff : 3 * δ ≤ 4 * (B k * |f k|) := by
      calc
        _ ≤ 3 * |f k| := by linarith only [hδf]
        _ ≤ _ := by nlinarith only [(hB k).1, mul_nonneg (sub_nonneg.mpr (hB k).1) (abs_nonneg (f k))]
    dsimp only [carry]
    apply (div_le_div_iff₀ (mul_pos hs hV₀) (by positivity)).2
    have hscaled := mul_le_mul_of_nonneg_left hsignal (show 0 ≤ 4 * s ^ 2 by positivity)
    have he : 4 * s ^ 2 * (s⁻¹ ^ 2 * (|f k| ^ 2 * (B k ^ 2 * G k))) =
        4 * (B k * |f k|) * (B k * G k * |f k|) := by
      field_simp [hs.ne']
    rw [he] at hscaled
    have hn : 0 ≤ B k * G k * |f k| := by
      have := hB₀ k
      have := hG k
      positivity
    have hh := (mul_le_mul_of_nonneg_right hcoeff hn).trans hscaled
    calc
      _ = 3 * δ * (B k * G k * |f k|) := by ring
      _ ≤ 4 * s ^ 2 * V := hh
      _ = _ := by ring
  · intro ω hω hGω
    dsimp only [carry]
    have hn : B k * G k * |f k| ≤ ω⁻¹ := by
      calc
        _ ≤ B k * G k * 1 := mul_le_mul_of_nonneg_left hf (mul_nonneg (hB₀ k).le (hG k))
        _ ≤ G k := by simpa only [mul_one, one_mul] using mul_le_mul_of_nonneg_right (hB k).2 (hG k)
        _ ≤ _ := hGω
    refine (div_le_div_of_nonneg_right hn (mul_nonneg hs.le hV₀.le)).trans ?_
    have hden : 0 < s * (3 / 256 : ℝ) := by positivity
    calc
      _ ≤ ω⁻¹ / (s * (3 / 256)) :=
        div_le_div_of_nonneg_left (inv_nonneg.mpr hω.le) hden
          (mul_le_mul_of_nonneg_left hV hs.le)
      _ = _ := by ring

end Phi44.Proofs
