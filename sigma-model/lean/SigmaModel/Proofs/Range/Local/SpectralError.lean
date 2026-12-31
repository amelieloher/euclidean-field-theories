module

public import SigmaModel.Proofs.Range.Local.Average

/-!
# Step 1: the spectral error (P2:L6501–L6521)

If `(r + v) m(r) = 1 - q(r)` with `|q| ≤ ε` on the spectral support `[g, ∞)` of `x`, then the sine
average with multiplier `m` approximates `D(ℒ+v)⁻¹x` up to `ε`, also for the divergence.
-/

public section

open MeasureTheory Set
open scoped NNReal InnerProductSpace

namespace SigmaModel.RangeLocal

open Bg Spectrum HeatCalculus

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

local notation "pair" => WithLp.toLp 2

variable {G : Submodule ℂ (WithLp 2 (E × F))} {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}

/-- The gradient norm of a multiplier whose first moment is bounded. -/
theorem gradient_norm_le (hP : IsFormCalculus G P) {m : ℝ≥0 → ℂ} (hm : IsSymbol m)
    (hrm : IsSymbol fun r => (r : ℂ) * m r) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hmA : ∀ r, ‖m r‖ ≤ A) (hmB : ∀ r : ℝ≥0, ‖(r : ℂ) * m r‖ ≤ B) (x : E) {d : F}
    (hd : pair (P m x, d) ∈ G) : ‖d‖ ≤ √(A * B) * ‖x‖ := by
  obtain ⟨d', hd', hadj⟩ := generator_of_bounded_symbol hP hm hrm x
  have he : d' = d := by
    have h := G.sub_mem hd' hd
    rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self] at h
    exact sub_eq_zero.1 (hP.graph.single_valued _ h)
  rw [he] at hadj
  have h := hadj _ hd
  have h1 : ‖d‖ ^ 2 ≤ (B * ‖x‖) * (A * ‖x‖) := by
    have h2 : ‖⟪d, d⟫_ℂ‖ = ‖d‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [← h2]
    change ‖⟪d, (pair (P m x, d)).snd⟫_ℂ‖ ≤ _
    rw [← h]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
    · exact (P _).le_of_opNorm_le (hP.calculus.norm_le _ hrm B hB hmB) x
    · exact (P m).le_of_opNorm_le (hP.calculus.norm_le _ hm A hA hmA) x
  have h3 : ‖d‖ ^ 2 ≤ (√(A * B) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hA hB)]
    linarith
  exact le_of_sq_le_sq h3 (by positivity)

/-- The high part acts as one on the spectral support. -/
theorem calculus_high (hP : IsCalculus P) {g : ℝ} {x : E}
    (hx : P (fun r => if (r : ℝ) < g then 1 else 0) x = 0) {m : ℝ≥0 → ℂ} (hm : IsSymbol m) :
    IsSymbol (fun r => if g ≤ (r : ℝ) then m r else 0) ∧
      P (fun r => if g ≤ (r : ℝ) then m r else 0) x = P m x := by
  have hlow : IsSymbol (fun r : ℝ≥0 => if (r : ℝ) < g then (1 : ℂ) else 0) := by
    refine ⟨Measurable.ite (measurableSet_lt NNReal.continuous_coe.measurable
      measurable_const) measurable_const measurable_const, 1, ?_⟩
    intro r
    dsimp only
    split_ifs <;> simp
  have he : (fun r : ℝ≥0 => if g ≤ (r : ℝ) then m r else 0) =
      fun r => m r - m r * if (r : ℝ) < g then 1 else 0 := by
    funext r
    by_cases h : g ≤ (r : ℝ)
    · simp [h, not_lt.2 h]
    · simp [h, not_le.1 h]
  have hs := symbolMul hm hlow
  rw [he]
  refine ⟨symbolSub hm hs, ?_⟩
  rw [calculusSub hP hm hs, hP.mul _ _ hm hlow]
  change P m x - P m (P _ x) = _
  rw [hx]
  simp

/-- Step 1 of the proof of p.range.local. -/
theorem spectral_error (hP : IsFormCalculus G P) {g v ε : ℝ} (hv : 0 ≤ v)
    (hgv : 0 < g + v) (hε : 0 ≤ ε) {x : E}
    (hx : P (fun r => if (r : ℝ) < g then 1 else 0) x = 0) {m q : ℝ≥0 → ℝ}
    (hm : IsSymbol fun r => (m r : ℂ)) (hrm : IsSymbol fun r => (r : ℂ) * (m r : ℂ))
    (hmq : ∀ r : ℝ≥0, ((r : ℝ) + v) * m r = 1 - q r) (hq : ∀ r : ℝ≥0, g ≤ r → |q r| ≤ ε)
    {X Y : F} (hX : pair (P (fun r => if g ≤ (r : ℝ) then ((r : ℝ) + v)⁻¹ else 0) x, X) ∈ G)
    (hY : pair (P (fun r => (m r : ℂ)) x, Y) ∈ G) :
    √(g + v) * ‖X - Y‖ ≤ ε * ‖x‖ ∧
      ‖(x - (v : ℂ) • P (fun r => if g ≤ (r : ℝ) then ((r : ℝ) + v)⁻¹ else 0) x) -
        P (fun r => (r : ℂ) * (m r : ℂ)) x‖ ≤ ε * ‖x‖ := by
  let R : ℝ≥0 → ℂ := fun r => if g ≤ (r : ℝ) then ((r : ℝ) + v)⁻¹ else 0
  let m' : ℝ≥0 → ℂ := fun r => if g ≤ (r : ℝ) then R r - (m r : ℂ) else 0
  have hmeas : MeasurableSet {r : ℝ≥0 | g ≤ (r : ℝ)} :=
    measurableSet_le measurable_const NNReal.continuous_coe.measurable
  have hR : IsSymbol R := by
    refine ⟨Measurable.ite hmeas (by fun_prop) measurable_const, (g + v)⁻¹, ?_⟩
    intro r
    by_cases hr : g ≤ (r : ℝ)
    · have hrv : 0 < (r : ℝ) + v := by linarith
      simp only [R, hr, ↓reduceIte]
      rw [← Complex.ofReal_add, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hrv.le)]
      exact (inv_le_inv₀ hrv hgv).2 (by linarith)
    · simpa [R, hr] using (inv_nonneg.mpr hgv.le)
  have hRm := symbolSub hR hm
  obtain ⟨hm', he'⟩ := calculus_high hP.calculus hx hRm
  have hval (r : ℝ≥0) (hr : g ≤ (r : ℝ)) : m' r = ((q r / ((r : ℝ) + v) : ℝ) : ℂ) := by
    have hrv : (r : ℝ) + v ≠ 0 := by linarith
    have h : ((r : ℝ) + v)⁻¹ - m r = q r / ((r : ℝ) + v) := by
      field_simp
      linarith [hmq r]
    simp only [m', R, hr, ↓reduceIte]
    rw [← h]
    push_cast
    rfl
  have hA (r) : ‖m' r‖ ≤ ε / (g + v) := by
    by_cases hr : g ≤ (r : ℝ)
    · rw [hval r hr, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (by linarith : 0 < (r : ℝ) + v)]
      exact div_le_div₀ hε (hq r hr) hgv (by linarith)
    · simp only [m', hr, ↓reduceIte, norm_zero]
      positivity
  have hB (r : ℝ≥0) : ‖(r : ℂ) * m' r‖ ≤ ε := by
    by_cases hr : g ≤ (r : ℝ)
    · have hrv : 0 < (r : ℝ) + v := by linarith
      have h1 : ‖(r : ℂ)‖ = (r : ℝ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ r from r.2)]
      rw [hval r hr, norm_mul, h1, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hrv,
        mul_div_assoc', div_le_iff₀ hrv]
      have := mul_le_mul_of_nonneg_left (hq r hr) r.2
      change (r : ℝ) * |q r| ≤ r * ε at this
      nlinarith
    · simp only [m', hr, ↓reduceIte, mul_zero, norm_zero]
      exact hε
  have hrm' : IsSymbol fun r => (r : ℂ) * m' r :=
    ⟨(Complex.continuous_ofReal.comp NNReal.continuous_coe).measurable.mul hm'.1, ε, hB⟩
  have hd : pair (P m' x, X - Y) ∈ G := by
    have h := G.sub_mem hX hY
    rw [← WithLp.toLp_sub, Prod.mk_sub_mk] at h
    rwa [he', calculusSub hP.calculus hR hm]
  constructor
  · have h := gradient_norm_le hP hm' hrm' (by positivity) hε hA hB x hd
    have h1 : √(ε / (g + v) * ε) = ε / √(g + v) := by
      rw [show ε / (g + v) * ε = ε ^ 2 / (g + v) by ring, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hε]
    rw [h1] at h
    have h2 : 0 < √(g + v) := Real.sqrt_pos.2 hgv
    calc √(g + v) * ‖X - Y‖ ≤ √(g + v) * (ε / √(g + v) * ‖x‖) := mul_le_mul_of_nonneg_left h h2.le
      _ = ε * ‖x‖ := by field_simp
  · have hvR := symbolMul (symbolConst (v : ℂ)) hR
    have h1v := symbolSub (symbolConst 1) hvR
    have hall := symbolSub h1v hrm
    obtain ⟨-, heq⟩ := calculus_high hP.calculus hx hall
    have hfun : (fun r : ℝ≥0 => if g ≤ (r : ℝ) then 1 - (v : ℂ) * R r - (r : ℂ) * (m r : ℂ) else 0) =
        fun r : ℝ≥0 => (r : ℂ) * m' r := by
      funext r
      by_cases hr : g ≤ (r : ℝ)
      · have hrv : (r : ℂ) + (v : ℂ) ≠ 0 := by
          exact_mod_cast (show (r : ℝ) + v ≠ 0 by linarith)
        simp only [m', R, hr, ↓reduceIte]
        field_simp
        ring
      · simp [m', hr]
    rw [hfun, calculusSub hP.calculus h1v hrm, calculusSub hP.calculus (symbolConst 1) hvR,
      hP.calculus.one, hP.calculus.smul _ _ hR] at heq
    change P (fun r : ℝ≥0 => (r : ℂ) * m' r) x = x - (v : ℂ) • P R x - P _ x at heq
    rw [← heq]
    exact (P _).le_of_opNorm_le (hP.calculus.norm_le _ hrm' ε hε hB) x

end SigmaModel.RangeLocal
