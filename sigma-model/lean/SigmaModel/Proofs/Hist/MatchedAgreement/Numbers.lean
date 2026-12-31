module

public import SigmaModel.Proofs.Hist.Log.Tools
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Normalized densities and the rates of P2:L2176–2180

A multiplicative bound for two weights bounds the difference of the normalized expectations.
The energy bound is interpolated with the coverage bound, and the logarithmic margin is
absorbed into the large strength.
-/

public section

open MeasureTheory Filter

namespace SigmaModel.HistoryMatchedAgreement

theorem norm_normalized_sub_le {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {w w' : S → ℝ} {f : S → ℂ} {ε : ℝ} (hw : Integrable w μ) (hw' : Integrable w' μ)
    (h0 : ∀ x, 0 ≤ w x) (h0' : ∀ x, 0 ≤ w' x) (hlo : ∀ x, w' x ≤ Real.exp ε * w x)
    (hhi : ∀ x, w x ≤ Real.exp ε * w' x) (hZ : 0 < ∫ x, w x ∂μ) (hZ' : 0 < ∫ x, w' x ∂μ)
    (hf : AEStronglyMeasurable f μ) (hf1 : ∀ x, ‖f x‖ ≤ 1) :
    ‖(∫ x, ((w x / ∫ y, w y ∂μ : ℝ) : ℂ) * f x ∂μ) -
        ∫ x, ((w' x / ∫ y, w' y ∂μ : ℝ) : ℂ) * f x ∂μ‖ ≤ Real.exp (2 * ε) - 1 := by
  set Z := ∫ y, w y ∂μ with hZdef
  set Z' := ∫ y, w' y ∂μ with hZ'def
  have hZ1 : Z' ≤ Real.exp ε * Z := by
    rw [hZ'def, hZdef, ← integral_const_mul]
    exact integral_mono hw' (hw.const_mul _) hlo
  have hZ2 : Z ≤ Real.exp ε * Z' := by
    rw [hZ'def, hZdef, ← integral_const_mul]
    exact integral_mono hw (hw'.const_mul _) hhi
  have h2 : Real.exp (2 * ε) = Real.exp ε * Real.exp ε := by rw [two_mul, Real.exp_add]
  have hsum : 2 ≤ Real.exp (2 * ε) + Real.exp (-(2 * ε)) := by
    have h1 := Real.add_one_le_exp (2 * ε)
    have h3 := Real.add_one_le_exp (-(2 * ε))
    linarith
  have hinv : Real.exp (-(2 * ε)) * Real.exp (2 * ε) = 1 := by
    rw [← Real.exp_add]; simp
  have hpt : ∀ x, |w x / Z - w' x / Z'| ≤ (Real.exp (2 * ε) - 1) * (w x / Z) := by
    intro x
    have ha : w' x / Z' ≤ Real.exp (2 * ε) * (w x / Z) := by
      rw [h2, ← mul_div_assoc, div_le_div_iff₀ hZ' hZ]
      calc w' x * Z ≤ (Real.exp ε * w x) * (Real.exp ε * Z') :=
            mul_le_mul (hlo x) hZ2 hZ.le (mul_nonneg (Real.exp_pos _).le (h0 x))
        _ = _ := by ring
    have hb : w x / Z ≤ Real.exp (2 * ε) * (w' x / Z') := by
      rw [h2, ← mul_div_assoc, div_le_div_iff₀ hZ hZ']
      calc w x * Z' ≤ (Real.exp ε * w' x) * (Real.exp ε * Z) :=
            mul_le_mul (hhi x) hZ1 hZ'.le (mul_nonneg (Real.exp_pos _).le (h0' x))
        _ = _ := by ring
    have hb' : Real.exp (-(2 * ε)) * (w x / Z) ≤ w' x / Z' := by
      have := mul_le_mul_of_nonneg_left hb (Real.exp_pos (-(2 * ε))).le
      rwa [← mul_assoc, hinv, one_mul] at this
    have hq : 0 ≤ w x / Z := div_nonneg (h0 x) hZ.le
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_right hsum hq]
  have hint : ∀ {u : S → ℝ} {c : ℝ}, Integrable u μ →
      Integrable (fun x => ((u x / c : ℝ) : ℂ) * f x) μ := by
    intro u c hu
    refine (hu.div_const c).ofReal.mul_bdd (c := 1) hf (ae_of_all _ hf1)
  rw [← integral_sub (hint hw) (hint hw')]
  refine (norm_integral_le_of_norm_le ((hw.div_const Z).const_mul (Real.exp (2 * ε) - 1))
    (ae_of_all _ fun x => ?_)).trans (le_of_eq ?_)
  · rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf1 x)).trans (hpt x)
  · rw [integral_const_mul, integral_div, ← hZdef, div_self hZ.ne', mul_one]

/-- The exponential bound and the trivial bound give a linear bound in the energy error. -/
theorem linear_of_exp {T ε : ℝ} (hε : 0 ≤ ε) (h : T ≤ Real.exp (2 * ε) - 1) (h2 : T ≤ 2) :
    T ≤ 2 * Real.exp 2 * ε := by
  have he : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  rcases le_total ε 1 with h1 | h1
  · have hx : Real.exp (2 * ε) - 1 ≤ 2 * ε * Real.exp (2 * ε) := by
      have h3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(2 * ε)))
        (Real.exp_pos (2 * ε)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
      linarith
    have h4 : Real.exp (2 * ε) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
    have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ 2 * ε)
    linarith
  · nlinarith

/-- The geometric mean of the energy bound and the coverage bound. -/
theorem long_rate {α cR BR C : ℝ} (P : ℕ) (hα : 0 < α) (hcR : 0 < cR) (hBR : 0 < BR)
    (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (b a : ℝ) (l : ℕ) (v T : ℝ), 1 ≤ b → 0 ≤ a → v ≤ α / 8 → 0 ≤ T →
      T ≤ 2 * Real.exp 2 * (C * b ^ (P + 1) * a * (2 * ((l / 4 : ℕ) : ℝ) + 1) ^ 2 *
        Real.exp (-α * ((l / 2 : ℕ) : ℝ))) →
      T ≤ 2 * BR * a * Real.exp (-cR * b) →
      T ≤ K * a * Real.exp (-(cR / 4) * b - v * l) := by
  obtain ⟨K3, hK3, hpoly⟩ := HistLog.poly_exp (P + 1) (half_pos hcR)
  let M : ℝ := (4 / α + 1) ^ 2 * Real.exp (α / 2)
  have hM : 0 < M := by positivity
  let K : ℝ := 1 + 4 * Real.exp 2 * C * BR * K3 * M
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨K, zero_lt_one.trans_le hK1, fun b a l v T hb ha hv hT h1 h2 => ?_⟩
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  set S : ℝ := 2 * ((l / 4 : ℕ) : ℝ) + 1 with hSdef
  set E : ℝ := Real.exp (-α * ((l / 2 : ℕ) : ℝ)) with hEdef
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hgeom : S ^ 2 * E ≤ M * Real.exp (-(α * l / 4)) := by
    have hS0 : 0 ≤ S := by positivity
    have hS1 : S ≤ (l : ℝ) / 2 + 1 := by
      have : ((l / 4 : ℕ) : ℝ) ≤ (l : ℝ) / 4 := by exact_mod_cast Nat.cast_div_le
      linarith
    have hS2 : S ≤ (4 / α + 1) * Real.exp (α * l / 8) := by
      refine hS1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
        (Real.add_one_le_exp (α * l / 8)) (by positivity)))
      have h3 : 4 / α * (α * l / 8) = l / 2 := by field_simp; ring
      have h4 : 0 ≤ 4 / α := by positivity
      have h5 : 0 ≤ α * l / 8 := by positivity
      linear_combination h4 + h5 - h3
    have hE : E ≤ Real.exp (α / 2) * Real.exp (-(α * l / 2)) := by
      rw [hEdef, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h3 : (l : ℝ) ≤ 2 * ((l / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : l ≤ 2 * (l / 2) + 1)
      nlinarith
    calc S ^ 2 * E ≤ ((4 / α + 1) * Real.exp (α * l / 8)) ^ 2 *
          (Real.exp (α / 2) * Real.exp (-(α * l / 2))) :=
          mul_le_mul (pow_le_pow_left₀ hS0 hS2 2) hE (Real.exp_pos _).le (sq_nonneg _)
      _ = M * Real.exp (-(α * l / 4)) := by
          have : Real.exp (α * l / 8) ^ 2 * Real.exp (-(α * l / 2)) =
              Real.exp (-(α * l / 4)) := by
            rw [sq, ← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          rw [← this]
          ring
  have hstrength : b ^ (P + 1) * Real.exp (-cR * b) ≤ K3 * Real.exp (-(cR / 2) * b) := by
    have : Real.exp (-cR * b) = Real.exp (-(cR / 2) * b) * Real.exp (-(cR / 2) * b) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hpoly b hb) (Real.exp_pos _).le
  refine le_of_sq_le_sq ?_ (by positivity)
  have hsq : T ^ 2 ≤ (4 * Real.exp 2 * C * BR) * a ^ 2 *
      (b ^ (P + 1) * Real.exp (-cR * b)) * (S ^ 2 * E) := by
    calc T ^ 2 = T * T := sq T
      _ ≤ (2 * Real.exp 2 * (C * b ^ (P + 1) * a * S ^ 2 * E)) *
          (2 * BR * a * Real.exp (-cR * b)) := mul_le_mul h1 h2 hT (hT.trans h1)
      _ = _ := by ring
  have hE0 : 0 < E := Real.exp_pos _
  calc T ^ 2 ≤ (4 * Real.exp 2 * C * BR) * a ^ 2 * (K3 * Real.exp (-(cR / 2) * b)) *
        (M * Real.exp (-(α * l / 4))) :=
        hsq.trans (mul_le_mul (mul_le_mul_of_nonneg_left hstrength (by positivity)) hgeom
          (mul_nonneg (sq_nonneg _) hE0.le) (by positivity))
    _ = (4 * Real.exp 2 * C * BR * K3 * M) * a ^ 2 *
          (Real.exp (-(cR / 2) * b) * Real.exp (-(α * l / 4))) := by ring
    _ ≤ K ^ 2 * a ^ 2 * Real.exp (-(cR / 4) * b - v * l) ^ 2 := by
        have hK2 : 4 * Real.exp 2 * C * BR * K3 * M ≤ K ^ 2 :=
          (le_add_of_nonneg_left zero_le_one : _ ≤ K).trans (le_self_pow₀ hK1 two_ne_zero)
        refine mul_le_mul (mul_le_mul_of_nonneg_right hK2 (sq_nonneg _)) ?_
          (by positivity) (by positivity)
        rw [← Real.exp_add, sq (Real.exp _), ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_right hv hl
        nlinarith
    _ = (K * a * Real.exp (-(cR / 4) * b - v * l)) ^ 2 := by ring

/-- The restriction bound at the radius `l / 4`. -/
theorem restriction_rate {cR vR BR b a v T : ℝ} (l : ℕ) (hcR : 0 < cR) (hvR : 0 < vR)
    (hBR : 0 < BR) (hb : 0 ≤ b) (ha : 0 ≤ a) (hv : v ≤ vR / 4)
    (h : T ≤ BR * a * Real.exp (-cR * b - vR * ((l / 4 : ℕ) : ℝ))) :
    T ≤ BR * Real.exp vR * a * Real.exp (-(cR / 4) * b - v * l) := by
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have h4 : (l : ℝ) ≤ 4 * ((l / 4 : ℕ) : ℝ) + 4 := by
    exact_mod_cast (by omega : l ≤ 4 * (l / 4) + 4)
  refine h.trans ?_
  have : BR * Real.exp vR * a * Real.exp (-(cR / 4) * b - v * l) =
      BR * a * Real.exp (vR + (-(cR / 4) * b - v * l)) := by
    rw [Real.exp_add vR]; ring
  rw [this]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hBR.le ha)
  have h1 := mul_le_mul_of_nonneg_right hv hl
  have h2 := mul_le_mul_of_nonneg_left h4 hvR.le
  have h3 := mul_nonneg hcR.le hb
  linarith

/-- A polylogarithmic margin is eventually below any multiple of the strength. -/
theorem margin_eventually (Q : ℕ) {s B v δ : ℝ} (hB : 0 < B) (hv : 0 < v) (hδ : 0 < δ) :
    ∃ b₁ : ℝ, ∀ b : ℝ, b₁ ≤ b → v * (s + B * (1 + Real.log b) ^ Q) ≤ δ * b := by
  have hlim := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 Q one_ne_zero).comp
    (tendsto_id.const_mul_atTop (Real.exp_pos 1))
  have hsmall : 0 < δ / (2 * v * B * Real.exp 1) := by positivity
  have h := hlim.eventually (gt_mem_nhds hsmall)
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.mp
    (h.and ((eventually_gt_atTop (0 : ℝ)).and (eventually_ge_atTop (2 * v * s / δ))))
  refine ⟨b₁, fun b hb => ?_⟩
  obtain ⟨h1, hb0, hs⟩ := hb₁ b hb
  simp only [Function.comp_apply, id_eq, one_mul, add_zero] at h1
  rw [Real.log_mul (Real.exp_pos 1).ne' hb0.ne', Real.log_exp,
    div_lt_iff₀ (mul_pos (Real.exp_pos 1) hb0)] at h1
  have h2 : δ / (2 * v * B * Real.exp 1) * (Real.exp 1 * b) = δ * b / (2 * v * B) := by
    field_simp
  rw [h2, lt_div_iff₀ (by positivity)] at h1
  rw [div_le_iff₀ hδ] at hs
  nlinarith

/-- Below the margin the coverage bound alone suffices. -/
theorem short_rate {cR BR B b a v T L : ℝ} (l : ℕ) (ha : 0 ≤ a) (hv : 0 < v)
    (hB : 2 * BR ≤ B) (hBR : 0 < BR) (hl : (l : ℝ) ≤ L) (hL : v * L ≤ 3 / 4 * cR * b)
    (h : T ≤ 2 * BR * a * Real.exp (-cR * b)) :
    T ≤ B * a * Real.exp (-(cR / 4) * b - v * l) := by
  refine h.trans (mul_le_mul (mul_le_mul_of_nonneg_right hB ha) (Real.exp_le_exp.mpr ?_)
    (Real.exp_pos _).le (mul_nonneg (by linarith) ha))
  have h1 := mul_le_mul_of_nonneg_left hl hv.le
  linarith

end SigmaModel.HistoryMatchedAgreement
