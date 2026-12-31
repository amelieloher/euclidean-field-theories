module

public import SigmaModel.Statements.Bg.Oper.WaveCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# WaveCalculus

The bounded cosine and sine multipliers solve the weak wave equation (L5975).
The cosine multiplier is used in the wave average at L6051–L6072.

-/

public section

open scoped InnerProductSpace Topology NNReal
open MeasureTheory Set Filter RCLike

namespace SigmaModel.Bg
namespace WaveCalculus

open Spectrum

private theorem sine_mul (r t : ℝ) (hr : 0 ≤ r) :
    Real.sqrt r * waveSine r t = Real.sin (t * Real.sqrt r) := by
  unfold waveSine
  split_ifs with h
  · simp [h]
  · have : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne hr (Ne.symm h))).ne'
    field_simp

private theorem sine_deriv (r t : ℝ) (hr : 0 ≤ r) :
    HasDerivAt (waveSine r) (Real.cos (t * Real.sqrt r)) t := by
  by_cases h : r = 0
  · have : waveSine r = fun t => t := by
      funext t
      simp [waveSine, h]
    rw [this, h]
    exact (hasDerivAt_id' t).congr_deriv (by simp)
  · have h0 : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne hr (Ne.symm h))).ne'
    have : waveSine r = fun t => Real.sin (t * Real.sqrt r) / Real.sqrt r := by
      funext t
      simp [waveSine, h]
    rw [this]
    refine (((hasDerivAt_id t).mul_const (Real.sqrt r)).sin.div_const _).congr_deriv ?_
    simp only [id]
    field_simp

private theorem abs_sub_le {f f' : ℝ → ℝ} (h : ∀ t, HasDerivAt f (f' t) t)
    (hb : ∀ t, |f' t| ≤ 1) (s t : ℝ) : |f s - f t| ≤ |s - t| := by
  simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
    (fun x _ => (h x).hasDerivWithinAt) (fun x _ => hb x)
    convex_univ (mem_univ t) (mem_univ s)

private theorem symbol_add {m n : ℝ≥0 → ℂ} (hm : IsSymbol m) (hn : IsSymbol n) :
    IsSymbol (fun r => m r + n r) := by
  obtain ⟨hm, A, hA⟩ := hm
  obtain ⟨hn, B, hB⟩ := hn
  exact ⟨hm.add hn, A + B, fun r => (norm_add_le _ _).trans (add_le_add (hA r) (hB r))⟩

private theorem symbol_smul (c : ℂ) {m : ℝ≥0 → ℂ} (hm : IsSymbol m) :
    IsSymbol (fun r => c * m r) := by
  obtain ⟨hm, A, hA⟩ := hm
  exact ⟨hm.const_mul _, ‖c‖ * A, fun r => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hA r) (norm_nonneg _)⟩

variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {P : (ℝ≥0 → ℂ) → E →L[ℂ] E} {G : Submodule ℂ (WithLp 2 (E × K))}

/-- Differentiate an orbit whose real symbols have derivatives bounded by one. -/
private theorem deriv_symbol (hP : IsCalculus P) {m m' : ℝ → ℝ≥0 → ℝ}
    (h : ∀ r t, HasDerivAt (fun s => m s r) (m' t r) t)
    (hb : ∀ t r, |m' t r| ≤ 1) (hm : ∀ t, IsSymbol fun r => (m t r : ℂ))
    (hm' : ∀ t, IsSymbol fun r => (m' t r : ℂ)) (x : E) (t : ℝ) :
    HasDerivAt (fun s => P (fun r => (m s r : ℂ)) x) (P (fun r => (m' t r : ℂ)) x) t := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_seq_tendsto]
  intro u hu
  let difference (j : ℕ) (r : ℝ≥0) := (m (u j) r : ℂ) + (-1) * (m t r : ℂ)
  let quotient (j : ℕ) (r : ℝ≥0) := (((u j - t)⁻¹ : ℝ) : ℂ) * difference j r
  have hneg := symbol_smul (-1) (hm t)
  have hdif (j : ℕ) : IsSymbol (difference j) := symbol_add (hm (u j)) hneg
  have hquo (j : ℕ) : IsSymbol (quotient j) := symbol_smul _ (hdif j)
  have hcast (j : ℕ) (r : ℝ≥0) :
      quotient j r = (((u j - t)⁻¹ * (m (u j) r - m t r) : ℝ) : ℂ) := by
    dsimp [quotient, difference]
    push_cast
    ring
  have hbound (j : ℕ) (r : ℝ≥0) : ‖quotient j r‖ ≤ 1 := by
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv]
    exact inv_mul_le_one_of_le₀ (abs_sub_le (h r) (fun s => hb s r) (u j) t) (abs_nonneg _)
  have hpoint (r : ℝ≥0) : Tendsto (fun j => quotient j r) atTop (𝓝 (m' t r : ℂ)) := by
    have hlim := (hasDerivAt_iff_tendsto_slope.mp (h r t)).comp hu
    refine ((Complex.continuous_ofReal.tendsto _).comp hlim).congr fun j => ?_
    rw [hcast]
    rfl
  refine (hP.strong_limit quotient _ 1 hquo (hm' t) hbound hpoint x).congr fun j => ?_
  dsimp only [quotient, difference]
  rw [hP.smul _ _ (hdif j), hP.add _ _ (hm _) hneg, hP.smul _ _ (hm t)]
  simp only [Function.comp, slope, vsub_eq_sub, neg_smul, one_smul, ← sub_eq_add_neg,
    Complex.coe_smul]
  rfl

private theorem measurable_sine (t : ℝ) : Measurable fun r : ℝ≥0 => waveSine r t := by
  unfold waveSine
  refine Measurable.ite ?_ measurable_const (by fun_prop)
  exact measurable_coe_nnreal_real (measurableSet_singleton 0)

private theorem symbol_real {m : ℝ≥0 → ℝ} (C : ℝ) (h : Measurable m)
    (hb : ∀ r, |m r| ≤ C) : IsSymbol fun r => (m r : ℂ) :=
  ⟨Complex.measurable_ofReal.comp h, C, fun r => by rw [Complex.norm_real]; exact hb r⟩

private theorem abs_sine_le (t : ℝ) (r : ℝ≥0) : |waveSine r t| ≤ |t| := by
  have := abs_sub_le (fun t => sine_deriv r t r.2) (fun t => Real.abs_cos_le_one _) t 0
  simpa [waveSine] using this

private theorem one_le_denominator (r : ℝ≥0) : (1 : ℝ) ≤ 1 + r :=
  le_add_of_nonneg_right r.2

private theorem sqrt_div_le (r : ℝ≥0) : Real.sqrt r / (1 + r) ≤ 1 := by
  rw [div_le_one (by positivity)]
  change Real.sqrt (r : ℝ) ≤ 1 + (r : ℝ)
  nlinarith [sq_nonneg (Real.sqrt (r : ℝ) - 1),
    show Real.sqrt (r : ℝ) ^ 2 = (r : ℝ) from Real.sq_sqrt r.2]

private theorem resolvent_symbol : IsSymbol (resolventSymbol 1) := by
  have h : resolventSymbol 1 = fun r : ℝ≥0 => (((1 + (r : ℝ))⁻¹ : ℝ) : ℂ) := by
    funext r
    simp [resolventSymbol]
  rw [h]
  exact symbol_real 1 (by fun_prop) fun r => by
    rw [abs_inv, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_denominator r)

omit [CompleteSpace K] in
private theorem resolvent_test (hG : IsFormCalculus G P) {f h : E} {d : K}
    (hd : WithLp.toLp 2 (f, d) ∈ G) (hh : GraphAdjoint G d h) :
    P (resolventSymbol 1) (f + h) = f := by
  obtain ⟨u, ⟨hu, huP⟩, -⟩ := hG.resolvent 1 one_pos (f + h)
  have hz : u - WithLp.toLp 2 (f, d) ∈ G := G.sub_mem hu.1 hd
  have e₁ := hu.2 _ hz
  have e₂ := hh _ hz
  have e₃ : ⟪u - WithLp.toLp 2 (f, d), u - WithLp.toLp 2 (f, d)⟫_ℂ = 0 := by
    rw [WithLp.prod_inner_apply]
    change ⟪u.fst - f, u.fst - f⟫_ℂ + ⟪u.snd - d, u.snd - d⟫_ℂ = 0
    change ⟪u.fst, u.fst - f⟫_ℂ + ((1 : ℝ) : ℂ) * ⟪u.snd, u.snd - d⟫_ℂ =
      ⟪f + h, u.fst - f⟫_ℂ at e₁
    change ⟪h, u.fst - f⟫_ℂ = ⟪d, u.snd - d⟫_ℂ at e₂
    rw [inner_add_left, e₂] at e₁
    rw [inner_sub_left u.fst, inner_sub_left u.snd]
    push_cast at e₁
    linear_combination e₁
  rw [← huP, sub_eq_zero.mp (inner_self_eq_zero.mp e₃)]
  rfl

private theorem inner_resolved (hP : IsCalculus P) {f h : E}
    (hfR : P (resolventSymbol 1) (f + h) = f) (m : ℝ≥0 → ℝ)
    (hm : IsSymbol fun r => (m r : ℂ)) (y : E) :
    ⟪f, P (fun r => (m r : ℂ)) y⟫_ℂ =
      ⟪f + h, P (fun r => ((m r / (1 + r) : ℝ) : ℂ)) y⟫_ℂ := by
  have hadj : (P (resolventSymbol 1)).adjoint = P (resolventSymbol 1) := by
    rw [← hP.star _ resolvent_symbol]
    congr 1
    funext r
    simp only [resolventSymbol, Complex.star_def, map_inv₀, map_add, map_one, map_mul,
      Complex.conj_ofReal]
  conv_lhs => rw [← hfR]
  have hsym (a b : E) : ⟪P (resolventSymbol 1) a, b⟫_ℂ =
      ⟪a, P (resolventSymbol 1) b⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
  have hmul : (fun r => resolventSymbol 1 r * (m r : ℂ)) =
      fun r => ((m r / (1 + r) : ℝ) : ℂ) := by
    funext r
    simp only [resolventSymbol]
    push_cast
    ring
  rw [hsym]
  change ⟪f + h, (P (resolventSymbol 1) * P (fun r => (m r : ℂ))) y⟫_ℂ = _
  rw [← hP.mul _ _ resolvent_symbol hm, hmul]

private theorem inner_generator (hP : IsCalculus P) {f h : E}
    (hfR : P (resolventSymbol 1) (f + h) = f) (m : ℝ≥0 → ℝ)
    (hm : IsSymbol fun r => (m r : ℂ))
    (hm₁ : IsSymbol fun r => ((m r / (1 + r) : ℝ) : ℂ)) (y : E) :
    ⟪h, P (fun r => (m r : ℂ)) y⟫_ℂ =
      ⟪f + h, P (fun r => ((r * m r / (1 + r) : ℝ) : ℂ)) y⟫_ℂ := by
  have he : (fun r : ℝ≥0 => ((r * m r / (1 + r) : ℝ) : ℂ)) =
      fun r => (m r : ℂ) + (-1) * ((m r / (1 + r) : ℝ) : ℂ) := by
    funext r
    have : (1 : ℂ) + (r : ℝ) ≠ 0 := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_one (one_le_denominator r)).ne'
    push_cast at this ⊢
    field_simp
    ring
  rw [he, hP.add _ _ hm (symbol_smul (-1) hm₁), hP.smul _ _ hm₁]
  have hsub : (P (fun r => (m r : ℂ)) + (-1 : ℂ) •
      P (fun r => ((m r / (1 + r) : ℝ) : ℂ))) y =
      P (fun r => (m r : ℂ)) y - P (fun r => ((m r / (1 + r) : ℝ) : ℂ)) y := by
    rw [neg_smul, one_smul, ← sub_eq_add_neg]
    rfl
  rw [hsub, inner_sub_right, ← inner_resolved hP hfR m hm, inner_add_left]
  ring

omit [CompleteSpace E] in
private theorem inner_hasDerivAt (a : E) {Y : ℝ → E} {y : E} {u : ℝ}
    (H : HasDerivAt Y y u) : HasDerivAt (fun r => ⟪a, Y r⟫_ℂ) ⟪a, y⟫_ℂ u :=
  ((innerSL ℂ a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u H

private theorem wave_calculus : WaveCalculus.Stmt := by
  intro E _ _ _ K _ _ _ G P hG cosine sine
  have hP := hG.calculus
  have hc (t : ℝ) : IsSymbol (cosine t) :=
    symbol_real 1 (by fun_prop) fun r => Real.abs_cos_le_one _
  have hs (t : ℝ) : IsSymbol (sine t) := symbol_real |t| (measurable_sine t) (abs_sine_le t)
  have hnormc (t : ℝ) (r : ℝ≥0) : ‖cosine t r‖ ≤ 1 := by
    simp only [cosine, Complex.norm_real]
    exact Real.abs_cos_le_one _
  have hnorms (t : ℝ) (r : ℝ≥0) : ‖sine t r‖ ≤ |t| := by
    simp only [sine, Complex.norm_real]
    exact abs_sine_le t r
  refine ⟨fun t => ⟨hc t, hs t, hP.norm_le _ (hc t) 1 zero_le_one (hnormc t),
    hP.norm_le _ (hs t) |t| (abs_nonneg _) (hnorms t)⟩, ?_⟩
  -- The resolvent supplies enough decay to differentiate twice against the test vector.
  let q : ℝ → ℝ≥0 → ℝ := fun t r => Real.sqrt r * Real.sin (t * Real.sqrt r) / (1 + r)
  let c : ℝ → ℝ≥0 → ℝ := fun t r => Real.cos (t * Real.sqrt r) / (1 + r)
  let k : ℝ → ℝ≥0 → ℝ := fun t r => r * Real.cos (t * Real.sqrt r) / (1 + r)
  have hpos (r : ℝ≥0) : 0 < 1 + (r : ℝ) := by positivity
  have hqb (t r) : |q t r| ≤ 1 := by
    simp only [q]
    rw [abs_div, abs_mul, abs_of_pos (hpos r), abs_of_nonneg (Real.sqrt_nonneg _),
      mul_div_right_comm]
    calc
      _ ≤ 1 * |Real.sin (t * Real.sqrt r)| :=
        mul_le_mul_of_nonneg_right (sqrt_div_le r) (abs_nonneg _)
      _ ≤ 1 := by simpa using Real.abs_sin_le_one (t * Real.sqrt r)
  have hcb (t r) : |c t r| ≤ 1 := by
    simp only [c]
    rw [abs_div, abs_of_pos (hpos r), div_le_one (hpos r)]
    exact (Real.abs_cos_le_one _).trans (one_le_denominator r)
  have hkb (t r) : |k t r| ≤ 1 := by
    simp only [k]
    rw [abs_div, abs_mul, abs_of_pos (hpos r), abs_of_nonneg (NNReal.coe_nonneg r),
      mul_div_right_comm]
    have : (r : ℝ) / (1 + r) ≤ 1 := by
      rw [div_le_one (hpos r)]
      linarith
    calc
      _ ≤ 1 * |Real.cos (t * Real.sqrt r)| :=
        mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ ≤ 1 := by simpa using Real.abs_cos_le_one (t * Real.sqrt r)
  have hqs (t) : IsSymbol fun r => (q t r : ℂ) := symbol_real 1 (by fun_prop) (hqb t)
  have hcs (t) : IsSymbol fun r => (c t r : ℂ) := symbol_real 1 (by fun_prop) (hcb t)
  have hks (t) : IsSymbol fun r => (k t r : ℂ) := symbol_real 1 (by fun_prop) (hkb t)
  have dc (r : ℝ≥0) (t : ℝ) : HasDerivAt (fun s => c s r) (-q t r) t := by
    refine ((((hasDerivAt_id t).mul_const (Real.sqrt r)).cos).div_const _).congr_deriv ?_
    simp only [q, id]
    ring
  have dq (r : ℝ≥0) (t : ℝ) : HasDerivAt (fun s => q s r) (k t r) t := by
    refine ((((hasDerivAt_id t).mul_const (Real.sqrt r)).sin.const_mul
      (Real.sqrt r)).div_const _).congr_deriv ?_
    simp only [k, id]
    rw [show Real.sqrt r * (Real.cos (t * Real.sqrt r) * (1 * Real.sqrt r)) =
      (Real.sqrt r * Real.sqrt r) * Real.cos (t * Real.sqrt r) by ring,
      Real.mul_self_sqrt (NNReal.coe_nonneg r)]
  have hnqb (t r) : |-q t r| ≤ 1 := by rw [abs_neg]; exact hqb t r
  have hqn (t) : IsSymbol fun r => ((-q t r : ℝ) : ℂ) :=
    symbol_real 1 (by fun_prop) (hnqb t)
  have hneg (t) (y : E) : P (fun r => ((-q t r : ℝ) : ℂ)) y = -P (fun r => (q t r : ℂ)) y := by
    have he : (fun r => ((-q t r : ℝ) : ℂ)) = fun r => (-1 : ℂ) * (q t r : ℂ) := by
      funext r
      push_cast
      ring
    rw [he, hP.smul _ _ (hqs t)]
    simp
  have Dc := fun (y : E) t => deriv_symbol hP dc hnqb hcs hqn y t
  have Dq := fun (y : E) t => deriv_symbol hP dq hkb hqs hks y t
  have Ds := fun (y : E) t => deriv_symbol hP (fun r t => sine_deriv r t r.2)
    (fun t r => Real.abs_cos_le_one (t * Real.sqrt r)) hs hc y t
  have Cc (y : E) : Continuous fun t => P (cosine t) y := by
    refine continuous_iff_seqContinuous.mpr fun u t hu => ?_
    have hcont (r : ℝ≥0) : Continuous fun s => cosine s r := by fun_prop
    exact hP.strong_limit (fun j => cosine (u j)) (cosine t) 1 (fun j => hc _) (hc t)
      (fun j r => hnormc (u j) r) (fun r => ((hcont r).tendsto t).comp hu) y
  intro x v
  refine ⟨(Cc x).add (continuous_iff_continuousAt.mpr fun t => (Ds v t).continuousAt), ?_⟩
  intro f h d hd hh
  have hfR := resolvent_test hG hd hh
  have hres (y : E) : (fun s => ⟪f, P (cosine s) y⟫_ℂ) =
      fun s => ⟪f + h, P (fun r => (c s r : ℂ)) y⟫_ℂ :=
    funext fun s => inner_resolved hP hfR _ (hc s) y
  have hsq (t : ℝ) (r : ℝ≥0) : (r : ℝ) * waveSine r t / (1 + r) = q t r := by
    simp only [q]
    rw [← sine_mul r t r.2, ← mul_assoc, Real.mul_self_sqrt (NNReal.coe_nonneg r)]
  have hs₁ (t : ℝ) : IsSymbol fun r : ℝ≥0 => ((waveSine r t / (1 + r) : ℝ) : ℂ) :=
    symbol_real |t| ((measurable_sine t).div (by fun_prop)) fun r => by
      rw [abs_div, abs_of_pos (hpos r)]
      exact (div_le_self (abs_nonneg _) (one_le_denominator r)).trans (abs_sine_le t r)
  have hc₀ : cosine 0 = fun _ => 1 := by funext r; simp [cosine]
  have hs₀ : sine 0 = fun r => (0 : ℂ) * 1 := by funext r; simp [sine, waveSine]
  have hq₀ : (fun r => (q 0 r : ℂ)) = fun r => (0 : ℂ) * 1 := by
    funext r
    simp [q]
  have hzero := hP.smul 0 (fun _ => 1) ⟨measurable_const, 1, fun _ => by simp⟩
  refine ⟨fun t => ⟪f + h, -P (fun r => (q t r : ℂ)) x⟫_ℂ + ⟪f, P (cosine t) v⟫_ℂ,
    fun t => ?_, fun t => ?_, ?_, ?_⟩
  · simp only [inner_add_right]
    refine HasDerivAt.add ?_ (inner_hasDerivAt f (Ds v t))
    rw [hres x, ← hneg]
    exact inner_hasDerivAt _ (Dc x t)
  · have hdv : HasDerivAt (fun s => ⟪f, P (cosine s) v⟫_ℂ)
        ⟪f + h, P (fun r => ((-q t r : ℝ) : ℂ)) v⟫_ℂ t := by
      rw [hres v]
      exact inner_hasDerivAt _ (Dc v t)
    refine ((inner_hasDerivAt (f + h) (Dq x t).neg).add hdv).congr_deriv ?_
    have hx : ⟪h, P (cosine t) x⟫_ℂ = ⟪f + h, P (fun r => (k t r : ℂ)) x⟫_ℂ :=
      inner_generator hP hfR _ (hc t) (hcs t) x
    have hy : ⟪h, P (sine t) v⟫_ℂ = ⟪f + h, P (fun r => (q t r : ℂ)) v⟫_ℂ := by
      have he : (fun r => (q t r : ℂ)) =
          fun r : ℝ≥0 => ((r * waveSine r t / (1 + r) : ℝ) : ℂ) :=
        funext fun r => by rw [hsq]
      rw [he]
      exact inner_generator hP hfR _ (hs t) (hs₁ t) v
    rw [hneg, inner_add_right h, hx, hy]
    simp only [Pi.zero_apply, inner_zero_right, inner_neg_right]
    ring
  · rw [hc₀, hs₀, hP.one, hzero]
    simp
  · simp only [hc₀, hq₀]
    rw [hP.one, hzero]
    simp

end WaveCalculus

/-- The cosine and sine propagators are the free waves of the form. -/
theorem WaveCalculus.proof : WaveCalculus.Stmt := WaveCalculus.wave_calculus
end SigmaModel.Bg
