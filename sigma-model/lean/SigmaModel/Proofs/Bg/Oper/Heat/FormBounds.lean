module

public import SigmaModel.Proofs.Bg.Oper.Heat.FormCalculus

/-!
# SpectrumDualNorm and SpectrumBessel

The unit-energy dual norm (L7503–L7512) and the form bound on multipliers (L7709–L7722).
-/

public section

open Filter RCLike
open scoped InnerProductSpace NNReal Topology

namespace SigmaModel.Bg

open Spectrum HeatCalculus

private noncomputable def weightedPair {E F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (s : ℝ) (u : WithLp 2 (E × F)) : WithLp 2 (E × F) :=
  WithLp.toLp 2 (u.fst, (Real.sqrt s : ℂ) • u.snd)

section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {G : Submodule ℂ (WithLp 2 (E × F))} {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}

omit [CompleteSpace E] [InnerProductSpace ℂ E] in
private theorem weightedPair_norm_sq {s : ℝ} (hs : 0 ≤ s) (u : WithLp 2 (E × F)) :
    ‖weightedPair s u‖ ^ 2 = ‖u.fst‖ ^ 2 + s * ‖u.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [weightedPair, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg s), mul_pow, Real.sq_sqrt hs]

omit [CompleteSpace E] in
private theorem weightedPair_inner {s : ℝ} (hs : 0 ≤ s) {f : E}
    {u : WithLp 2 (E × F)} (hu : SolvesGraphForm G s f u)
    {v : WithLp 2 (E × F)} (hv : v ∈ G) :
    ⟪weightedPair s u, weightedPair s v⟫_ℂ = ⟪f, v.fst⟫_ℂ := by
  rw [← hu.2 v hv, WithLp.prod_inner_apply]
  simp only [weightedPair, WithLp.ofLp_toLp, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt hs]
  rfl

omit [CompleteSpace E] in
private theorem weightedPair_smul (s : ℝ) (c : ℂ) (u : WithLp 2 (E × F)) :
    weightedPair s (c • u) = c • weightedPair s u := by
  change WithLp.toLp 2 (c • u.fst, (Real.sqrt s : ℂ) • c • u.snd) =
    WithLp.toLp 2 (c • u.fst, c • (Real.sqrt s : ℂ) • u.snd)
  rw [smul_comm (Real.sqrt s : ℂ) c]

private theorem norm_multiplier_sq (hP : IsCalculus P) {m : ℝ≥0 → ℂ} (hm : IsSymbol m)
    (f : E) : ‖P m f‖ ^ 2 = re ⟪f, P (fun r => ((‖m r‖ ^ 2 : ℝ) : ℂ)) f⟫_ℂ := by
  have hstar : IsSymbol (fun r => star (m r)) := by
    obtain ⟨hmmeas, C, hC⟩ := hm
    exact ⟨by fun_prop, C, fun r => by simpa using hC r⟩
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
    ← mul_apply_eq_comp, ← hP.star m hm, ← hP.mul _ _ hstar hm]
  simp only [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private noncomputable def inverseSqrt (s : ℝ) (r : ℝ≥0) : ℝ :=
  (1 + s * (r : ℝ)).sqrt⁻¹

private theorem inverseSqrt_isSymbol {s : ℝ} (hs : 0 ≤ s) :
    IsSymbol (fun r => (inverseSqrt s r : ℂ)) := by
  refine realSymbol (by unfold inverseSqrt; fun_prop) 1 fun r => ?_
  have hr : 1 ≤ 1 + s * (r : ℝ) := le_add_of_nonneg_right (mul_nonneg hs r.2)
  have hh : 1 ≤ Real.sqrt (1 + s * (r : ℝ)) := by simpa using Real.sqrt_le_sqrt hr
  rw [inverseSqrt, abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ hh

private theorem inverseSqrt_sq {s : ℝ} (hs : 0 ≤ s) (r : ℝ≥0) :
    ((inverseSqrt s r ^ 2 : ℝ) : ℂ) = resolventSymbol s r := by
  have h : 0 ≤ 1 + s * (r : ℝ) := by positivity
  rw [inverseSqrt, inv_pow, Real.sq_sqrt h]
  push_cast [resolventSymbol]
  rfl

private theorem weightedPair_norm_eq (hP : IsFormCalculus G P) {s : ℝ} (hs : 0 < s)
    {f : E} {u : WithLp 2 (E × F)} (hu : SolvesGraphForm G s f u)
    (he : u.fst = P (resolventSymbol s) f) :
    ‖weightedPair s u‖ = ‖P (fun r => (inverseSqrt s r : ℂ)) f‖ := by
  have hi := congrArg Complex.re (weightedPair_inner hs.le hu hu.1)
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, he] at hi
  have hn := norm_multiplier_sq hP.calculus (inverseSqrt_isSymbol hs.le) f
  have ha : (fun r => ((‖(inverseSqrt s r : ℂ)‖ ^ 2 : ℝ) : ℂ)) = resolventSymbol s := by
    funext r
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inverseSqrt_sq hs.le]
  rw [ha, RCLike.re_to_complex] at hn
  nlinarith [norm_nonneg (weightedPair s u),
    norm_nonneg (P (fun r => (inverseSqrt s r : ℂ)) f)]

end

theorem SpectrumDualNorm.proof : SpectrumDualNorm.Stmt := by
  intro E _ _ _ F _ _ _ G P hP s f hs
  obtain ⟨u, ⟨hu, he⟩, _⟩ := hP.resolvent s hs f
  change IsGreatest _ ‖P (fun r => (inverseSqrt s r : ℂ)) f‖
  rw [← weightedPair_norm_eq hP hs hu he]
  let a := ‖weightedPair s u‖
  refine ⟨?_, ?_⟩
  · by_cases ha : a = 0
    · refine ⟨0, G.zero_mem, by simp, ?_⟩
      change a = _
      rw [ha]
      simp
    · let c : ℂ := (a⁻¹ : ℝ)
      have hc : ‖c‖ = a⁻¹ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
        exact inv_nonneg.mpr (norm_nonneg _)
      have hca : ‖c‖ * a = 1 := by rw [hc, inv_mul_cancel₀ ha]
      have hv := G.smul_mem c hu.1
      refine ⟨c • u, hv, ?_, ?_⟩
      · rw [← weightedPair_norm_sq hs.le, weightedPair_smul, norm_smul]
        change (‖c‖ * a) ^ 2 ≤ 1
        rw [hca, one_pow]
      · rw [← weightedPair_inner hs.le hu hv, weightedPair_smul, inner_smul_right,
          inner_self_eq_norm_sq_to_K]
        change a = ‖c * (a : ℂ) ^ 2‖
        have hn : ‖(a : ℂ)‖ = a := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        rw [norm_mul, norm_pow, hn, pow_two, ← mul_assoc, hca, one_mul]
  · rintro b ⟨v, hv, hn, rfl⟩
    rw [← weightedPair_inner hs.le hu hv]
    have hnv : ‖weightedPair s v‖ ≤ 1 := by
      rw [← weightedPair_norm_sq hs.le] at hn
      nlinarith [norm_nonneg (weightedPair s v)]
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hnv)

section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {G : Submodule ℂ (WithLp 2 (E × F))} {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}

omit [CompleteSpace E] in
private theorem resolvent_energy {s : ℝ} (hs : 0 ≤ s)
    {f : E} {d : F} (hd : WithLp.toLp 2 (f, d) ∈ G) {u : WithLp 2 (E × F)}
    (hu : SolvesGraphForm G s f u) (he : u.fst = P (resolventSymbol s) f) :
    ‖f‖ ^ 2 - re ⟪f, P (resolventSymbol s) f⟫_ℂ ≤ s * ‖d‖ ^ 2 := by
  let v := WithLp.toLp 2 (f, d)
  have h := norm_sub_sq (𝕜 := ℂ) (weightedPair s u) (weightedPair s v)
  rw [weightedPair_inner hs hu hd, WithLp.toLp_fst, inner_self_eq_norm_sq,
    weightedPair_norm_sq hs v] at h
  have hi := congrArg RCLike.re (weightedPair_inner hs hu hu.1)
  rw [inner_self_eq_norm_sq, he] at hi
  change ‖weightedPair s u - weightedPair s v‖ ^ 2 =
    ‖weightedPair s u‖ ^ 2 - 2 * ‖f‖ ^ 2 + (‖f‖ ^ 2 + s * ‖d‖ ^ 2) at h
  linarith [sq_nonneg ‖weightedPair s u - weightedPair s v‖]

private noncomputable def energySymbol (s : ℝ) (r : ℝ≥0) : ℝ :=
  (r : ℝ) / (1 + s * (r : ℝ))

private theorem energySymbol_isSymbol {s : ℝ} (hs : 0 < s) :
    IsSymbol (fun r => (energySymbol s r : ℂ)) := by
  refine realSymbol (by unfold energySymbol; fun_prop) s⁻¹ fun r => ?_
  have hr : 0 ≤ (r : ℝ) := r.2
  have hp : 0 < 1 + s * (r : ℝ) := by positivity
  rw [energySymbol, abs_of_nonneg (by positivity), div_le_iff₀ hp, mul_add, ← mul_assoc,
    inv_mul_cancel₀ hs.ne', one_mul]
  linarith [inv_nonneg.mpr hs.le]

private theorem energySymbol_bound (hP : IsFormCalculus G P) {s : ℝ} (hs : 0 < s)
    {f : E} {d : F} (hd : WithLp.toLp 2 (f, d) ∈ G) :
    re ⟪f, P (fun r => (energySymbol s r : ℂ)) f⟫_ℂ ≤ ‖d‖ ^ 2 := by
  have hI : (fun r => (s : ℂ) * (energySymbol s r : ℂ)) = fun r => 1 - resolventSymbol s r := by
    funext r
    have hr : 0 ≤ (r : ℝ) := r.2
    have hp : (1 + s * (r : ℝ)) ≠ 0 := by positivity
    have he : s * energySymbol s r = 1 - (1 + s * (r : ℝ))⁻¹ := by
      unfold energySymbol
      field_simp
      ring
    simpa only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_add,
      Complex.ofReal_one, resolventSymbol] using congrArg Complex.ofReal he
  have hop : (s : ℂ) • P (fun r => (energySymbol s r : ℂ)) = 1 - P (resolventSymbol s) := by
    rw [← hP.calculus.smul _ _ (energySymbol_isSymbol hs), hI,
      calculusSub hP.calculus (symbolConst 1) (resolvent_isSymbol hs.le), hP.calculus.one]
  have hi := congrArg (fun A : E →L[ℂ] E => (⟪f, A f⟫_ℂ).re) hop
  change (⟪f, ((s : ℂ) • P (fun r => (energySymbol s r : ℂ))) f⟫_ℂ).re =
    (⟪f, (1 - P (resolventSymbol s)) f⟫_ℂ).re at hi
  simp only [smul_apply, sub_apply, one_apply_eq_self, inner_smul_right, inner_sub_right,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.sub_re] at hi
  simp only [← RCLike.re_to_complex, inner_self_eq_norm_sq] at hi
  obtain ⟨u, ⟨hu, he⟩, _⟩ := hP.resolvent s hs f
  exact le_of_mul_le_mul_left (hi.trans_le (resolvent_energy hs.le hd hu he)) hs

end

theorem SpectrumBessel.proof : SpectrumBessel.Stmt := by
  intro E _ _ _ F _ _ _ G P hP f d hd m hm hmr
  let q (r : ℝ≥0) : ℝ := ‖m r‖ ^ 2
  obtain ⟨C, hC⟩ := hm.2
  have hmm := hm.1
  have hq : Measurable q := by unfold q; fun_prop
  have hq_bdd (r : ℝ≥0) : q r ≤ C ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) (hC r) 2
  have hq_sym : IsSymbol (fun r => (q r : ℂ)) :=
    realSymbol hq _ fun r => by rw [abs_of_nonneg (sq_nonneg _)]; exact hq_bdd r
  let a (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have halim : Tendsto a atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  let b (n : ℕ) (r : ℝ≥0) := q r / (1 + a n * (r : ℝ))
  have hb₀ (n : ℕ) (r : ℝ≥0) : 0 ≤ b n r := by
    have hr : 0 ≤ (r : ℝ) := r.2
    unfold b q
    positivity
  have hb_le (n : ℕ) (r : ℝ≥0) : b n r ≤ q r := by
    have hden : 1 ≤ 1 + a n * (r : ℝ) := le_add_of_nonneg_right (mul_nonneg (ha n).le r.2)
    exact div_le_self (sq_nonneg _) hden
  have hb_bound (n : ℕ) (r : ℝ≥0) : |b n r| ≤ C ^ 2 := by
    rw [abs_of_nonneg (hb₀ n r)]
    exact (hb_le n r).trans (hq_bdd r)
  have hb_sym (n : ℕ) : IsSymbol (fun r => (b n r : ℂ)) := by
    refine realSymbol ?_ _ (hb_bound n)
    unfold b
    fun_prop
  have hb_lim (r : ℝ≥0) : Tendsto (fun n => (b n r : ℂ)) atTop (𝓝 (q r : ℂ)) := by
    have hc : ContinuousAt (fun s : ℝ => (↑(q r / (1 + s * (r : ℝ))) : ℂ)) 0 := by
      fun_prop (disch := simp)
    simpa [b, Function.comp_def] using hc.tendsto.comp halim
  have ht := hP.calculus.strong_limit (fun n r => (b n r : ℂ)) (fun r => (q r : ℂ))
    (C ^ 2) hb_sym hq_sym (fun n r => by simpa using hb_bound n r) hb_lim f
  rw [norm_multiplier_sq hP.calculus hm]
  change re ⟪f, P (fun r => (q r : ℂ)) f⟫_ℂ ≤ _
  have hc : Continuous (fun y : E => re ⟪f, y⟫_ℂ) := by fun_prop
  refine le_of_tendsto (hc.continuousAt.tendsto.comp ht) (Eventually.of_forall fun n => ?_)
  have hle (r : ℝ≥0) : b n r ≤ energySymbol (a n) r := by
    have hr : 0 ≤ (r : ℝ) := r.2
    exact div_le_div_of_nonneg_right (hmr r) (by positivity)
  exact (calculusRealOrder hP.calculus (hb_sym n) (energySymbol_isSymbol (ha n)) hle f).trans
    (energySymbol_bound hP (ha n) hd)

end SigmaModel.Bg
