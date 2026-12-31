module

public import Phi44Eps.Proofs.S20.Constants.MainValue
public import Phi44Eps.Proofs.S20.Kernels.Key
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.S1314.ResponseCoefficient.Symbol
import Phi44Eps.Proofs.S20.Kernels.Levels
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The functions `f_t` at the scaled momentum (Lemma 20.12)

Paper `paper/phi44eps.tex`, lines 9148–9153. With `M = Ξ r_t` and the momentum `p = q/M`, `0 < |q| ≤ M`, the lattice symbol is `|p|² (1 + O(|p|²))`. So with `E = (M² ω₀(p))^{α/2}`, which is close to `|q|^α`, we have
`f_t = e^{-E}` and `f_{t'} = e^{-vE}`, `v = e^{-α(t'-t)}`, up to the cutoffs; these are one if `|q|` lies between `3 Ξ^{-1/2} e^{t'-t}` and `Ξ^{1/2}` (`scaled_facts`).
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.LowerConst

open LowerKernel

/-- `c S(-Δ)` at the momentum `q/M`, restricted to `|q| ≤ M`. -/
@[expose] noncomputable def lift (M c : ℝ) (S : ℝ → ℝ) (q : Space) : ℝ := if ‖q‖ ≤ M then c * S (lapSymbol (M⁻¹ • q)) else 0

theorem measurable_lift (M c : ℝ) {S : ℝ → ℝ} (hS : ContinuousOn S (Ici 0)) : Measurable (lift M c S) := by
  have h : Continuous fun p => S (lapSymbol p) := Fourier.continuous_comp_lapSymbol hS
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const) ((h.comp (continuous_const_smul _)).measurable.const_mul c) measurable_const

/-! ### The lattice symbol at a small momentum -/

private theorem sq_sub_le (t : ℝ) : t ^ 2 - t ^ 4 ≤ 2 * (1 - Real.cos t) := by
  rcases le_total |t| 1 with h | h
  · have h2 := (abs_le.1 (Real.cos_bound h)).2
    have h3 : |t| ^ 4 = t ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
    rw [h3] at h2
    nlinarith [sq_nonneg (t ^ 2)]
  · have h2 : 1 ≤ t ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ h
    nlinarith [Real.cos_le_one t]

private theorem le_lapSymbol (p : Space) : ‖p‖ ^ 2 * (1 - ‖p‖ ^ 2) ≤ lapSymbol p := by
  have h1 : ‖p‖ ^ 2 = ∑ k, p k ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
  have h2 : ∑ k, p k ^ 4 ≤ (‖p‖ ^ 2) ^ 2 := by
    rw [h1]
    refine (Finset.sum_congr rfl fun k _ => by ring : ∑ k, p k ^ 4 = ∑ k, (p k ^ 2) ^ 2).trans_le ?_
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => sq_nonneg _
  have h3 : ∑ k, (p k ^ 2 - p k ^ 4) ≤ lapSymbol p := by
    rw [lapSymbol, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => sq_sub_le (p k)
  rw [Finset.sum_sub_distrib, ← h1] at h3
  linarith

private theorem lapSymbol_le (p : Space) : lapSymbol p ≤ ‖p‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, lapSymbol, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  linarith [Real.one_sub_sq_div_two_le_cos (x := p i)]

theorem mem_zone_of_norm_le {p : Space} (h : ‖p‖ ≤ 1) : p ∈ brillouinZone := fun k => by
  have h1 : |p k| ≤ 1 := (EuclideanSpace.norm_eq p ▸ Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => ‖p i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k) |>.trans_eq' (by
    rw [Real.norm_eq_abs, sq_abs]))).trans h
  have := abs_le.1 h1
  constructor <;> linarith [Real.two_le_pi]

private theorem momentum_bounds {M : ℝ} (hM : 0 < M) {q : Space} (hq : ‖q‖ ≤ M) : M ^ 2 * lapSymbol (M⁻¹ • q) ≤ ‖q‖ ^ 2 ∧
    ‖q‖ ^ 2 ≤ 4 * (M ^ 2 * lapSymbol (M⁻¹ • q)) ∧ ‖q‖ ^ 2 * (1 - ‖q‖ ^ 2 / M ^ 2) ≤ M ^ 2 * lapSymbol (M⁻¹ • q) := by
  have hn : ‖M⁻¹ • q‖ = M⁻¹ * ‖q‖ := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hM.le)]
  have h1 : ‖M⁻¹ • q‖ ≤ 1 := by rw [hn, inv_mul_le_iff₀ hM]; linarith
  have hsq : M ^ 2 * ‖M⁻¹ • q‖ ^ 2 = ‖q‖ ^ 2 := by rw [hn]; field_simp
  have hM2 : 0 < M ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [← hsq]; exact mul_le_mul_of_nonneg_left (lapSymbol_le _) hM2.le
  · have := mul_le_mul_of_nonneg_left (ResponseWave.norm_sq_le (mem_zone_of_norm_le h1)) hM2.le
    linarith
  · have h2 := mul_le_mul_of_nonneg_left (le_lapSymbol (M⁻¹ • q)) hM2.le
    have h3 : ‖q‖ ^ 2 / M ^ 2 = ‖M⁻¹ • q‖ ^ 2 := by rw [← hsq]; field_simp
    rw [h3, ← hsq]
    linarith

private theorem power_bounds {α x Y e : ℝ} (hα : 0 ≤ α) (hα2 : α ≤ 2) (hx : 0 < x) (h1 : Y ≤ x ^ 2) (h2 : x ^ 2 ≤ 4 * Y) (h3 : x ^ 2 * (1 - e) ≤ Y) :
    Y ^ (α / 2) ≤ x ^ α ∧ x ^ α ≤ 4 * Y ^ (α / 2) ∧ x ^ α - Y ^ (α / 2) ≤ x ^ α * e := by
  have hx2 : 0 < x ^ 2 := by positivity
  have hY : 0 < Y := by linarith
  have hp : 0 < x ^ α := Real.rpow_pos_of_pos hx _
  set y := Y / x ^ 2 with hy
  have hy0 : 0 < y := div_pos hY hx2
  have hy1 : y ≤ 1 := by rw [hy, div_le_one hx2]; exact h1
  have hy2 : 1 / 4 ≤ y := by rw [hy, le_div_iff₀ hx2]; linarith
  have hy3 : 1 - e ≤ y := by rw [hy, le_div_iff₀ hx2]; linarith
  have he : Y ^ (α / 2) = x ^ α * y ^ (α / 2) := by
    have h4 : Y = x ^ 2 * y := by rw [hy]; field_simp
    rw [h4, Real.mul_rpow hx2.le hy0.le, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    congr 2
    push_cast; ring
  have h5 : y ≤ y ^ (α / 2) := by
    have := Real.rpow_le_rpow_of_exponent_ge hy0 hy1 (show α / 2 ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  have h6 : y ^ (α / 2) ≤ 1 := Real.rpow_le_one hy0.le hy1 (by linarith)
  rw [he]
  refine ⟨mul_le_of_le_one_right hp.le h6, ?_, ?_⟩ <;> nlinarith

/-! ### The profiles -/

/-- The two cutoffs in `f̂`. -/
noncomputable def cutPart (Ξ Y : ℝ) : ℝ := (1 - bump (Ξ * Y)) * bump (Y / Ξ)

private theorem bump_nonneg (x : ℝ) : 0 ≤ bump x := Real.smoothTransition.nonneg _
private theorem bump_le_one (x : ℝ) : bump x ≤ 1 := Real.smoothTransition.le_one _

theorem cutPart_nonneg (Ξ Y : ℝ) : 0 ≤ cutPart Ξ Y := mul_nonneg (by linarith [bump_le_one (Ξ * Y)]) (bump_nonneg _)
theorem cutPart_le_one (Ξ Y : ℝ) : cutPart Ξ Y ≤ 1 :=
  (mul_le_mul (by linarith [bump_nonneg (Ξ * Y)]) (bump_le_one _) (bump_nonneg _) zero_le_one).trans_eq (one_mul 1)

private theorem cutPart_eq_one {Ξ Y : ℝ} (hΞ : 0 < Ξ) (h1 : 2 ≤ Ξ * Y) (h2 : Y ≤ Ξ) : cutPart Ξ Y = 1 := by
  rw [cutPart, bump_of_two_le h1, bump_of_le_one ((div_le_one hΞ).2 h2), sub_zero, one_mul]

private theorem exp_ratio {s E Q η : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 2) (h1 : E ≤ Q) (h2 : Q - E ≤ 72 * η) (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    ∃ R, 1 ≤ R ∧ R ≤ Real.exp 144 ∧ R - 1 ≤ 144 * Real.exp 144 * η ∧ Real.exp (-(s * E)) = R * Real.exp (-(s * Q)) := by
  have h3 : s * (Q - E) ≤ 144 * η := by nlinarith
  have h4 : 0 ≤ s * (Q - E) := mul_nonneg hs0 (by linarith)
  have h5 : Real.exp (s * (Q - E)) ≤ Real.exp 144 := Real.exp_le_exp.2 (by linarith)
  refine ⟨Real.exp (s * (Q - E)), Real.one_le_exp h4, h5, ?_, ?_⟩
  · have h6 := Real.one_sub_le_exp_neg (s * (Q - E))
    have h7 : Real.exp (s * (Q - E)) * Real.exp (-(s * (Q - E))) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h8 := Real.exp_pos (s * (Q - E))
    calc Real.exp (s * (Q - E)) - 1 ≤ s * (Q - E) * Real.exp (s * (Q - E)) := by nlinarith
      _ ≤ 144 * η * Real.exp 144 := by gcongr
      _ = _ := by ring
  · rw [← Real.exp_add]; congr 1; ring

private theorem inv_ratio {E Q e η : ℝ} (hE : 0 < E) (h1 : E ≤ Q) (h2 : Q ≤ 4 * E) (h3 : Q - E ≤ Q * e) (h4 : e ≤ 8 * η) (hη : 0 ≤ η) :
    ∃ R, 1 ≤ R ∧ R ≤ 4 ∧ R - 1 ≤ 32 * η ∧ E⁻¹ = R * Q⁻¹ := by
  have hQ : 0 < Q := by linarith
  refine ⟨Q / E, (one_le_div hE).2 h1, (div_le_iff₀ hE).2 h2, ?_, by field_simp⟩
  rw [div_sub_one hE.ne', div_le_iff₀ hE]
  calc Q - E ≤ Q * (8 * η) := h3.trans (mul_le_mul_of_nonneg_left h4 hQ.le)
    _ ≤ 4 * E * (8 * η) := by gcongr
    _ = _ := by ring

/-- The exponentials and the powers of `|q|` and of `(M² ω₀)^{1/2}` on the support of `f_t`. -/
private theorem ratio_facts {α Ξ M x Y s : ℝ} (a1 : 3 / 2 ≤ α) (a2 : α ≤ 8 / 5) (hΞ2 : 2 ≤ Ξ) (hM : Ξ ^ 2 ≤ M) (hx : 0 < x) (m1 : Y ≤ x ^ 2) (m2 : x ^ 2 ≤ 4 * Y)
    (m3 : x ^ 2 * (1 - x ^ 2 / M ^ 2) ≤ Y) (hY2 : Y ≤ 2 * Ξ) (hs0 : 0 ≤ s) (hs2 : s ≤ 2) :
    (∃ R, 1 ≤ R ∧ R ≤ 4 * Real.exp 144 ∧ R - 1 ≤ 1000 * Real.exp 144 * Ξ ^ (-(1 / 2) : ℝ) ∧
      Real.exp (-(s * Y ^ (α / 2))) * (Y ^ (α / 2))⁻¹ = R * (Real.exp (-(s * x ^ α)) * (x ^ α)⁻¹)) ∧
    ∃ R, 1 ≤ R ∧ R ≤ 4 * Real.exp 144 ∧ R - 1 ≤ 1000 * Real.exp 144 * Ξ ^ (-(1 / 2) : ℝ) ∧ Real.exp (-(s * Y ^ (α / 2))) = R * Real.exp (-(s * x ^ α)) := by
  have hΞ : 0 < Ξ := by linarith
  have hY0 : 0 < Y := by nlinarith [pow_pos hx 2]
  have hη1 : Ξ ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hη0 : 0 < Ξ ^ (-(1 / 2) : ℝ) := by positivity
  have hinv : Ξ⁻¹ ≤ Ξ ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  obtain ⟨u1, u2, u3⟩ := power_bounds (α := α) (by linarith) (by linarith) hx m1 m2 m3
  have hE0 : 0 < Y ^ (α / 2) := Real.rpow_pos_of_pos hY0 _
  have he0 : 1 ≤ Real.exp 144 := Real.one_le_exp (by norm_num)
  have hq2 : x ^ 2 ≤ 8 * Ξ := by linarith
  have hQ9 : x ^ α ≤ 9 * Ξ := by
    rcases le_total x 1 with h1 | h1
    · have := Real.rpow_le_one hx.le h1 (show 0 ≤ α by linarith)
      linarith
    · have : x ^ α ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      rw [Real.rpow_two] at this
      linarith
  have hi1 : Ξ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hi0 : 0 < Ξ⁻¹ := inv_pos.2 hΞ
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have he1 : x ^ 2 / M ^ 2 ≤ 8 * (Ξ⁻¹ * Ξ⁻¹) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 8 * (Ξ⁻¹ * Ξ⁻¹) * (Ξ ^ 2) ^ 2 = 8 * Ξ * Ξ := by field_simp
    have h2 : 8 * (Ξ⁻¹ * Ξ⁻¹) * (Ξ ^ 2) ^ 2 ≤ 8 * (Ξ⁻¹ * Ξ⁻¹) * M ^ 2 := by gcongr
    have h3 : 8 * Ξ ≤ 8 * Ξ * Ξ := le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  generalize Ξ ^ (-(1 / 2) : ℝ) = η at *
  generalize Y ^ (α / 2) = E at *
  generalize x ^ 2 / M ^ 2 = e at *
  have hQ0 : 0 < x ^ α := Real.rpow_pos_of_pos hx _
  generalize x ^ α = Q at *
  have he2 : e ≤ 8 * η := by
    have := mul_le_of_le_one_left hi0.le hi1
    linarith
  have u4 : Q - E ≤ 72 * η := by
    calc _ ≤ Q * e := u3
      _ ≤ Q * (8 * (Ξ⁻¹ * Ξ⁻¹)) := by gcongr
      _ ≤ 9 * Ξ * (8 * (Ξ⁻¹ * Ξ⁻¹)) := by gcongr
      _ = 72 * Ξ⁻¹ := by field_simp; norm_num
      _ ≤ _ := by linarith
  obtain ⟨R, r1, r2, r3, r4⟩ := exp_ratio hs0 hs2 u1 u4 hη0.le hη1
  obtain ⟨R', r1', r2', r3', r4'⟩ := inv_ratio hE0 u1 u2 u3 he2 hη0.le
  generalize Real.exp 144 = W at *
  have h4 : 0 ≤ W * η := by positivity
  refine ⟨⟨R * R', one_le_mul_of_one_le_of_one_le r1 r1', ?_, ?_, ?_⟩, R, r1, by linarith, by linarith, r4⟩
  · have := mul_le_mul r2 r2' (by linarith) (by linarith)
    linarith
  · have h2 : (R - 1) * R' ≤ 144 * W * η * 4 := mul_le_mul r3 r2' (by linarith) (by positivity)
    have h3 : η ≤ W * η := le_mul_of_one_le_left hη0.le he0
    linarith
  · rw [r4, r4']; ring

/-- The data of a momentum `q` with `0 < |q| ≤ M`, `M = Ξ r_t`. -/
theorem scaled_facts {B : LowerBlock} (hB : Valid B) {t t' : ℝ} (htt : t ≤ t') (hr : B.Ξ ≤ B.len t) {q : Space} (hq0 : 0 < ‖q‖)
    (hq : ‖q‖ ≤ B.Ξ * B.len t) :
    ∃ E Y Y' : ℝ, 0 < E ∧ B.symF t (lapSymbol ((B.Ξ * B.len t)⁻¹ • q)) = Real.exp (-E) * cutPart B.Ξ Y ∧
      B.symF t' (lapSymbol ((B.Ξ * B.len t)⁻¹ • q)) = Real.exp (-(Real.exp (-(B.α * (t' - t))) * E)) * cutPart B.Ξ Y' ∧
      ((B.Ξ * B.len t) ^ B.α)⁻¹ * (B.symA (lapSymbol ((B.Ξ * B.len t)⁻¹ • q)))⁻¹ = E⁻¹ ∧
      (cutPart B.Ξ Y = 1 ∨ ‖q‖ ≤ 3 * B.Ξ ^ (-(1 / 2) : ℝ) ∨ B.Ξ ^ (1 / 2 : ℝ) ≤ ‖q‖) ∧
      (cutPart B.Ξ Y * cutPart B.Ξ Y' = 1 ∨ ‖q‖ ≤ 3 * B.Ξ ^ (-(1 / 2) : ℝ) * Real.exp (t' - t) ∨ B.Ξ ^ (1 / 2 : ℝ) ≤ ‖q‖) ∧
      (cutPart B.Ξ Y ≠ 0 → ∀ s, 0 ≤ s → s ≤ 2 →
        (∃ R, 1 ≤ R ∧ R ≤ 4 * Real.exp 144 ∧ R - 1 ≤ 1000 * Real.exp 144 * B.Ξ ^ (-(1 / 2) : ℝ) ∧ Real.exp (-(s * E)) * E⁻¹ = R * profOne B.α s q) ∧
        ∃ R, 1 ≤ R ∧ R ≤ 4 * Real.exp 144 ∧ R - 1 ≤ 1000 * Real.exp 144 * B.Ξ ^ (-(1 / 2) : ℝ) ∧ Real.exp (-(s * E)) = R * profZero B.α s q) := by
  have hΞ2 := hB.two_le
  have hΞ : 0 < B.Ξ := by linarith
  have hl := B.len_pos hB.r_pos t
  obtain ⟨a1, a2⟩ := alpha_bounds hB.ε_pos hB.ε_le
  set M := B.Ξ * B.len t with hM
  have hM0 : 0 < M := by positivity
  have hM2 : B.Ξ ^ 2 ≤ M := by rw [hM, sq]; exact mul_le_mul_of_nonneg_left hr hΞ.le
  set X := lapSymbol (M⁻¹ • q) with hX
  have hX0 : 0 ≤ X := Fourier.lapSymbol_nonneg _
  obtain ⟨m1, m2, m3⟩ := momentum_bounds hM0 hq
  rw [← hX] at m1 m2 m3
  have hM' : B.Ξ * B.len t' = M * Real.exp (-(t' - t)) := by rw [hM, len_eq_mul B t' t, mul_assoc, neg_sub]
  set Y := M ^ 2 * X with hY
  have hY0 : 0 < Y := by nlinarith [pow_pos hq0 2]
  have hE' : ((B.Ξ * B.len t') ^ 2 * X) ^ (B.α / 2) = Real.exp (-(B.α * (t' - t))) * Y ^ (B.α / 2) := by
    rw [hM', mul_pow, show M ^ 2 * Real.exp (-(t' - t)) ^ 2 * X = Real.exp (-(t' - t)) ^ 2 * Y by rw [hY]; ring, Real.mul_rpow (by positivity) hY0.le,
      ← Real.exp_nat_mul, ← Real.exp_mul]
    congr 2
    push_cast; ring
  have hs2 : (B.Ξ ^ (-(1 / 2) : ℝ)) ^ 2 = B.Ξ⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hΞ.le, ← Real.rpow_neg_one]; norm_num
  have hs3 : (B.Ξ ^ (1 / 2 : ℝ)) ^ 2 = B.Ξ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hΞ.le]; norm_num
  have p1 : 0 < B.Ξ ^ (-(1 / 2) : ℝ) := by positivity
  have p2 : 0 < B.Ξ ^ (1 / 2 : ℝ) := by positivity
  have low (y a : ℝ) (ha : 0 < a) (hy : Y = a ^ 2 * y) (h : 3 * B.Ξ ^ (-(1 / 2) : ℝ) * a < ‖q‖) : 2 ≤ B.Ξ * y := by
    have h1 : (3 * B.Ξ ^ (-(1 / 2) : ℝ) * a) ^ 2 < ‖q‖ ^ 2 := by gcongr
    rw [mul_pow, mul_pow, hs2] at h1
    have h2 : 3 ^ 2 * B.Ξ⁻¹ * a ^ 2 < 4 * (a ^ 2 * y) := h1.trans_le (hy ▸ m2)
    have h3 : a ^ 2 * (9 * B.Ξ⁻¹) < a ^ 2 * (4 * y) := by linarith
    have h4 := lt_of_mul_lt_mul_left h3 (by positivity)
    have h5 := mul_lt_mul_of_pos_left h4 hΞ
    rw [mul_left_comm, mul_inv_cancel₀ hΞ.ne'] at h5
    linarith
  have high (h : ‖q‖ < B.Ξ ^ (1 / 2 : ℝ)) : Y ≤ B.Ξ := by
    have h1 : ‖q‖ ^ 2 < (B.Ξ ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    linarith
  have hu : 1 ≤ Real.exp (t' - t) := Real.one_le_exp (by linarith)
  have hY' : Y = Real.exp (t' - t) ^ 2 * ((B.Ξ * B.len t') ^ 2 * X) := by
    rw [hM', hY]
    have : Real.exp (t' - t) * Real.exp (-(t' - t)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination -(M ^ 2 * X * (Real.exp (t' - t) * Real.exp (-(t' - t)) + 1)) * this
  have hc1 (h1 : 3 * B.Ξ ^ (-(1 / 2) : ℝ) < ‖q‖) (h2 : ‖q‖ < B.Ξ ^ (1 / 2 : ℝ)) : cutPart B.Ξ Y = 1 :=
    cutPart_eq_one hΞ (low Y 1 one_pos (by ring) (by rwa [mul_one])) (high h2)
  refine ⟨Y ^ (B.α / 2), Y, (B.Ξ * B.len t') ^ 2 * X, Real.rpow_pos_of_pos hY0 _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LowerBlock.symF, cubicProfile, ← hM, mul_assoc]; rfl
  · rw [LowerBlock.symF, cubicProfile, mul_assoc, ← hE']; rfl
  · rw [LowerBlock.symA, ← mul_inv, hY, Real.mul_rpow (by positivity) hX0, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
    congr 3
    push_cast; ring
  · by_cases h1 : ‖q‖ ≤ 3 * B.Ξ ^ (-(1 / 2) : ℝ)
    · exact Or.inr (Or.inl h1)
    by_cases h2 : B.Ξ ^ (1 / 2 : ℝ) ≤ ‖q‖
    · exact Or.inr (Or.inr h2)
    exact Or.inl (hc1 (not_le.1 h1) (not_le.1 h2))
  · by_cases h1 : ‖q‖ ≤ 3 * B.Ξ ^ (-(1 / 2) : ℝ) * Real.exp (t' - t)
    · exact Or.inr (Or.inl h1)
    by_cases h2 : B.Ξ ^ (1 / 2 : ℝ) ≤ ‖q‖
    · exact Or.inr (Or.inr h2)
    refine Or.inl ?_
    rw [not_le] at h1 h2
    have h3 : 3 * B.Ξ ^ (-(1 / 2) : ℝ) ≤ 3 * B.Ξ ^ (-(1 / 2) : ℝ) * Real.exp (t' - t) := le_mul_of_one_le_right (by positivity) hu
    have h4 : (B.Ξ * B.len t') ^ 2 * X ≤ Y := by
      conv_rhs => rw [hY']
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hu)
    rw [hc1 (h3.trans_lt h1) h2, cutPart_eq_one hΞ (low _ _ (Real.exp_pos _) hY' h1) (h4.trans (high h2)), one_mul]
  · intro hcut s hs0 hs2'
    refine ratio_facts a1 a2 hΞ2 hM2 hq0 m1 m2 m3 ?_ hs0 hs2'
    by_contra h
    exact hcut (by rw [cutPart, bump_of_two_le ((le_div_iff₀ hΞ).2 (not_le.1 h).le), mul_zero])

end Phi44Eps.Proofs.LowerConst
