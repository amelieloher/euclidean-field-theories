module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import YMFlow.M3.Statements.Frames
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.Laplace.Laplace03
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.Misc15
public import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Series.Series04
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Taylor.Taylor07

/-!
# YMFlow.Lib.Taylor.Taylor08

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.Log`
- `YMFlow.M3.Proofs.Ward.Trunc`
- `YMFlow.M3.Proofs.Extension.Symbol`
- `YMFlow.M3.Proofs.Scaling.Trans`
- `YMFlow.M3.Proofs.Ward.Lists`
- `YMFlow.M3.Proofs.Compositions.Product`
- `YMFlow.M3.Proofs.Compositions.Smooth`
- `YMFlow.M3.Proofs.Extension.Cutoff`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}

set_option backward.isDefEq.respectTransparency false in
theorem le_radius_logPS : ((2⁻¹ : NNReal) : ENNReal) ≤ (YMFlow.Lib.Misc.logPS N).radius := by
  refine (YMFlow.Lib.Misc.logPS N).le_radius_of_bound 1 fun m => ?_
  have h1 : ‖YMFlow.Lib.Misc.logPS N m‖ ≤ 1 := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have : YMFlow.Lib.Misc.logPS N 0 = 0 :=
        FormalMultilinearSeries.ofScalars_eq_zero_of_scalar_zero _ (by simp [YMFlow.Lib.SUChart.logCoeff])
      rw [this, norm_zero]
      exact zero_le_one
    · exact (FormalMultilinearSeries.ofScalars_norm_le _ YMFlow.Lib.SUChart.logCoeff m hm).trans (YMFlow.Lib.Laplace.norm_logCoeff_le m)
  have h2 : ((2⁻¹ : NNReal) : ℝ) ^ m ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  calc ‖YMFlow.Lib.Misc.logPS N m‖ * ((2⁻¹ : NNReal) : ℝ) ^ m ≤ 1 * 1 :=
        mul_le_mul h1 h2 (by positivity) zero_le_one
    _ = 1 := one_mul 1

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Filter Topology
open YMFlow

/-- The Cauchy product of two truncated series. -/
theorem coefProd_two_explicit (f g : Fin 3 → ℝ) :
    coefProd ![f, g] 0 = f 0 * g 0 ∧ coefProd ![f, g] 1 = f 0 * g 1 + f 1 * g 0 ∧
      coefProd ![f, g] 2 = f 0 * g 2 + f 1 * g 1 + f 2 * g 0 := by
  have e : (![f, g] : Fin 2 → Fin 3 → ℝ) = Fin.cons f ![g] := rfl
  have h1 : ∀ k : Fin 3, coefProd ![g] (k : ℕ) = g k := YMFlow.Lib.Series.coefProd_one g
  have h0' : coefProd ![g] 0 = g 0 := h1 0
  have h1' : coefProd ![g] 1 = g 1 := h1 1
  have h2' : coefProd ![g] 2 = g 2 := h1 2
  refine ⟨?_, ?_, ?_⟩ <;> rw [e, YMFlow.Lib.Series.coefProd_cons, Fin.sum_univ_three] <;> simp [h0', h1', h2']

/-- `[tⁿ](fg) = coefProd ![[t·]f, [t·]g] n` for `n ≤ 2`. -/
theorem taylorCoeff_mul_coefProd {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (n : Fin 3) : taylorCoeff n (fun t => f t * g t) =
      coefProd ![fun m : Fin 3 => taylorCoeff m f, fun m : Fin 3 => taylorCoeff m g] n := by
  have hn : (n : ℕ) ≤ 2 := by omega
  rw [YMFlow.Lib.Misc.taylorCoeff_mul (hf.of_le (by exact_mod_cast hn)) (hg.of_le (by exact_mod_cast hn))]
  obtain ⟨h0, h1, h2⟩ := coefProd_two_explicit (fun m : Fin 3 => taylorCoeff m f)
    (fun m : Fin 3 => taylorCoeff m g)
  fin_cases n
  · simp [h0]
  · simp [Finset.sum_range_succ, h1]
  · simp [Finset.sum_range_succ, h2]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open MeasureTheory Set Real
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `Λ(k) = L + |log ‖k‖| + 1`. -/
def lam (L : ℝ) (k : Dir → ℝ) : ℝ := L + |Real.log ‖k‖| + 1

/-- The symbol class (sup norm). -/
def IsSym (a : ℤ) (C L : ℝ) (B : ℕ → ℝ) (f : (Dir → ℝ) → E) : Prop :=
  ContDiffOn ℝ ∞ f {k | k ≠ 0} ∧ (∀ k, 1 ≤ ‖k‖ → f k = 0) ∧
  ∀ (j : ℕ) (k : Dir → ℝ), k ≠ 0 → ‖k‖ ≤ 1 →
    ‖iteratedFDeriv ℝ j f k‖ ≤ B j * ‖k‖ ^ (-(a : ℝ) - j) * lam L k ^ C

/-- The extension paired with `e^{ik·x}`, without the factor `(2π)^{-4}`. -/
def ext (χ : ℝ → ℝ) (a : ℤ) (f : (Dir → ℝ) → E) (x : Dir → ℝ) : E := ∫ k, br χ a k x • f k

lemma one_le_lam {L : ℝ} (hL : 0 ≤ L) (k : Dir → ℝ) : 1 ≤ lam L k := by
  unfold lam; have := abs_nonneg (Real.log ‖k‖); linarith

lemma ae_ne_zero : ∀ᵐ k : Dir → ℝ, k ≠ 0 := by
  rw [ae_iff]; simp

lemma isOpen_ne_zero : IsOpen {k : Dir → ℝ | k ≠ 0} := isOpen_ne

lemma continuous_br {χ : ℝ → ℝ} (hχ : Continuous χ) (a : ℤ) (x : Dir → ℝ) :
    Continuous fun k => br χ a k x := by
  unfold br texp M3.Extension.kdot esq
  fun_prop

lemma aesm_integrand {χ : ℝ → ℝ} (hχ : Continuous χ) (a : ℤ) (f : (Dir → ℝ) → E)
    (hf : ContinuousOn f {k | k ≠ 0}) (x : Dir → ℝ) :
    AEStronglyMeasurable (fun k => br χ a k x • f k) := by
  have h : ContinuousOn (fun k => br χ a k x • f k) {k | k ≠ 0} :=
    ((continuous_br hχ a x).continuousOn).smul hf
  have := h.aestronglyMeasurable (μ := volume) isOpen_ne_zero.measurableSet
  rwa [show {k : Dir → ℝ | k ≠ 0} = {0}ᶜ from rfl, restrict_compl_singleton] at this

/-- `Λ(k)^C ≤ c(L+1)^C ‖k‖^{-1/2}` for `0 < ‖k‖ ≤ 1`. -/
lemma lam_rpow_le {C : ℝ} (hC : 0 ≤ C) : ∃ c : ℝ, 0 < c ∧ ∀ L : ℝ, 0 ≤ L → ∀ k : Dir → ℝ,
    0 < ‖k‖ → ‖k‖ ≤ 1 → lam L k ^ C ≤ c * (L + 1) ^ C * ‖k‖ ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨c, hc, h⟩ := logpow_le hC
  refine ⟨c, hc, fun L hL k hk0 hk1 => ?_⟩
  have hu : 1 ≤ ‖k‖⁻¹ := one_le_inv₀ hk0 |>.2 hk1
  have := h (L + 1) ‖k‖⁻¹ (by linarith) hu
  have e1 : lam L k = L + 1 + Real.log ‖k‖⁻¹ := by
    unfold lam
    rw [Real.log_inv, abs_of_nonpos (Real.log_nonpos hk0.le hk1)]; ring
  rw [e1]
  refine this.trans (le_of_eq ?_)
  rw [Real.inv_rpow hk0.le, Real.rpow_neg hk0.le]

lemma exponent_nT (a : ℤ) : (a : ℝ) - 3 ≤ (nT a : ℝ) := by
  have : a - 3 ≤ (nT a : ℤ) := Int.self_le_toNat _
  have : ((a - 3 : ℤ) : ℝ) ≤ ((nT a : ℤ) : ℝ) := by exact_mod_cast this
  push_cast at this
  exact this

/-- The integrand of `ext` is dominated, uniformly in `‖x‖ ≤ R₀`, by `c‖k‖^{-7/2}` on the unit ball. -/
lemma dom_Extension {χ : ℝ → ℝ} (hχ : IsCutoff χ) {a : ℤ} {C L : ℝ} {B : ℕ → ℝ}
    {f : (Dir → ℝ) → E} (hf : IsSym a C L B f) (hC : 0 ≤ C) (hL : 0 ≤ L) (R₀ : ℝ) :
    ∃ G : (Dir → ℝ) → ℝ, Integrable G ∧
      ∀ᵐ k, ∀ x : Dir → ℝ, ‖x‖ ≤ R₀ → ‖br χ a k x • f k‖ ≤ G k := by
  obtain ⟨c, hc, hlam⟩ := lam_rpow_le hC
  set n := nT a
  set K := cB n * (max 1 R₀) ^ n * |B 0| * (c * (L + 1) ^ C)
  have hK : 0 ≤ K := by
    have := one_le_cB n; positivity
  refine ⟨fun k => K * ann 0 1 (7 / 2) k, (ann_integrable (Or.inr (by norm_num))).const_mul K, ?_⟩
  filter_upwards [ae_ne_zero] with k hk0 x hx
  have hG : 0 ≤ K * ann 0 1 (7 / 2) k := mul_nonneg hK (ann_nonneg _ _ _ _)
  rcases le_or_gt 1 ‖k‖ with hk1 | hk1
  · rw [hf.2.1 k hk1, smul_zero, norm_zero]; exact hG
  have hk : 0 < ‖k‖ := norm_pos_iff.2 hk0
  rw [norm_smul, ann_of_mem hk hk1.le]
  have h1 : ‖br χ a k x‖ ≤ cB n * (max 1 R₀) ^ n * ‖k‖ ^ (n : ℝ) := by
    refine (norm_br_le hχ a k x).trans ?_
    rw [mul_pow, Real.rpow_natCast]
    have : max 1 ‖x‖ ≤ max 1 R₀ := max_le_max le_rfl hx
    have := one_le_cB n
    calc cB n * (‖k‖ ^ n * max 1 ‖x‖ ^ n) ≤ cB n * (‖k‖ ^ n * max 1 R₀ ^ n) := by gcongr
      _ = _ := by ring
  have h2 : ‖f k‖ ≤ |B 0| * ‖k‖ ^ (-(a : ℝ)) * (c * (L + 1) ^ C * ‖k‖ ^ (-(1 / 2 : ℝ))) := by
    have := hf.2.2 0 k hk0 hk1.le
    rw [norm_iteratedFDeriv_zero] at this
    refine this.trans ?_
    simp only [CharP.cast_eq_zero, sub_zero]
    have hl := hlam L hL k hk hk1.le
    have : 0 ≤ lam L k ^ C := Real.rpow_nonneg (by linarith [one_le_lam hL k]) _
    calc B 0 * ‖k‖ ^ (-(a : ℝ)) * lam L k ^ C ≤ |B 0| * ‖k‖ ^ (-(a : ℝ)) * lam L k ^ C := by
          gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr
  have h3 : ‖k‖ ^ (n : ℝ) * ‖k‖ ^ (-(a : ℝ)) * ‖k‖ ^ (-(1 / 2 : ℝ)) ≤ ‖k‖ ^ (-(7 / 2 : ℝ)) := by
    rw [← Real.rpow_add hk, ← Real.rpow_add hk]
    apply Real.rpow_le_rpow_of_exponent_ge hk hk1.le
    have := exponent_nT a
    linarith
  calc ‖br χ a k x‖ * ‖f k‖
      ≤ (cB n * (max 1 R₀) ^ n * ‖k‖ ^ (n : ℝ)) *
          (|B 0| * ‖k‖ ^ (-(a : ℝ)) * (c * (L + 1) ^ C * ‖k‖ ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by have := one_le_cB n; positivity)
    _ = K * (‖k‖ ^ (n : ℝ) * ‖k‖ ^ (-(a : ℝ)) * ‖k‖ ^ (-(1 / 2 : ℝ))) := by ring
    _ ≤ K * ‖k‖ ^ (-(7 / 2 : ℝ)) := by gcongr

lemma integrable_integrand {χ : ℝ → ℝ} (hχ : IsCutoff χ) {a : ℤ} {C L : ℝ}
    {B : ℕ → ℝ} {f : (Dir → ℝ) → E} (hf : IsSym a C L B f) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (x : Dir → ℝ) : Integrable fun k => br χ a k x • f k := by
  obtain ⟨G, hG, hb⟩ := YMFlow.Lib.Taylor.dom_Extension hχ hf hC hL ‖x‖
  refine hG.mono' (aesm_integrand hχ.1.continuous a f hf.1.continuousOn x) ?_
  filter_upwards [hb] with k hk using hk x le_rfl

/-- `k ↦ (v ↦ i(k·v) f(k))`. -/
def gsym (f : (Dir → ℝ) → E) (k : Dir → ℝ) : (Dir → ℝ) →L[ℝ] E :=
  ContinuousLinearMap.smulRightL ℝ (Dir → ℝ) E (dotL k) (Complex.I • f k)

lemma gsym_apply (f : (Dir → ℝ) → E) (k v : Dir → ℝ) :
    gsym f k v = (Complex.I * (M3.Extension.kdot k v : ℂ)) • f k := by
  simp only [gsym, ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
    dotL_apply]
  rw [← smul_assoc, Complex.real_smul, mul_comm]

/-- The constants of `gsym f`. -/
def Bsym (B : ℕ → ℝ) (j : ℕ) : ℝ :=
  4 * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |B (j - i)|

lemma norm_iteratedFDeriv_dotL_le (i : ℕ) (k : Dir → ℝ) :
    ‖iteratedFDeriv ℝ i (fun k => dotL k) k‖ ≤
      if i = 0 then 4 * ‖k‖ else if i = 1 then 4 else 0 := by
  rcases i with _ | m
  · simp only [norm_iteratedFDeriv_zero, if_true]; exact norm_dotL_apply_le k
  rw [← norm_iteratedFDeriv_fderiv]
  have : fderiv ℝ (fun k => dotL k) = fun _ => dotL := funext fun _ => dotL.fderiv
  rw [this]
  rcases m with _ | m
  · simp only [norm_iteratedFDeriv_zero]; simpa using norm_dotL_le
  · rw [iteratedFDeriv_const_of_ne (by omega)]; simp

lemma term_le_Extension {a : ℤ} {C L : ℝ} {B : ℕ → ℝ} {f : (Dir → ℝ) → E} (hf : IsSym a C L B f)
    (hL : 0 ≤ L) {k : Dir → ℝ} (hk0 : k ≠ 0) (hk1 : ‖k‖ ≤ 1) {i j : ℕ} (hij : i ≤ j) :
    ‖iteratedFDeriv ℝ i (fun k => dotL k) k‖ * ‖iteratedFDeriv ℝ (j - i) f k‖ ≤
      4 * |B (j - i)| * ‖k‖ ^ (-((a - 1 : ℤ) : ℝ) - j) * lam L k ^ C := by
  have hk : 0 < ‖k‖ := norm_pos_iff.2 hk0
  have hlam : 0 ≤ lam L k ^ C := Real.rpow_nonneg (by linarith [one_le_lam hL k]) _
  have hb' : ‖iteratedFDeriv ℝ (j - i) f k‖ ≤
      |B (j - i)| * ‖k‖ ^ (-(a : ℝ) - ((j - i : ℕ) : ℝ)) * lam L k ^ C :=
    (hf.2.2 (j - i) k hk0 hk1).trans (by gcongr; exact le_abs_self _)
  have hd := norm_iteratedFDeriv_dotL_le i k
  have e : (-(a : ℝ) - ((j - i : ℕ) : ℝ)) = -((a - 1 : ℤ) : ℝ) - j - 1 + i := by
    rw [Nat.cast_sub hij]; push_cast; ring
  rw [e] at hb'
  rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | h2
  · simp only [if_true] at hd
    calc _ ≤ (4 * ‖k‖) * (|B (j - 0)| * ‖k‖ ^ (-((a - 1 : ℤ) : ℝ) - j - 1 + ((0 : ℕ) : ℝ)) *
          lam L k ^ C) := mul_le_mul hd hb' (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [Nat.cast_zero, add_zero, Real.rpow_sub hk, Real.rpow_one]
        field_simp
  · simp only [one_ne_zero, if_false, if_true] at hd
    calc _ ≤ 4 * (|B (j - 1)| * ‖k‖ ^ (-((a - 1 : ℤ) : ℝ) - j - 1 + ((1 : ℕ) : ℝ)) *
          lam L k ^ C) := mul_le_mul hd hb' (norm_nonneg _) (by norm_num)
      _ = _ := by rw [Nat.cast_one, sub_add_cancel]; ring
  · have h0 : ‖iteratedFDeriv ℝ i (fun k => dotL k) k‖ = 0 :=
      le_antisymm (by simpa [show i ≠ 0 by omega, show i ≠ 1 by omega] using hd) (norm_nonneg _)
    rw [h0, zero_mul]; positivity

/-- The derivative symbol is again in the class, with the order lowered by one. -/
lemma isSym_gsym {a : ℤ} {C L : ℝ} {B : ℕ → ℝ} {f : (Dir → ℝ) → E} (hf : IsSym a C L B f)
    (hL : 0 ≤ L) : IsSym (a - 1) C L (Bsym B) (gsym f) := by
  have hs := isOpen_ne_zero
  have h1 : ContDiffOn ℝ ∞ (fun k => dotL k) {k : Dir → ℝ | k ≠ 0} := dotL.contDiff.contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun k => Complex.I • f k) {k : Dir → ℝ | k ≠ 0} := hf.1.const_smul _
  set Bl := ContinuousLinearMap.smulRightL ℝ (Dir → ℝ) E
  refine ⟨?_, ?_, ?_⟩
  · exact (Bl.contDiff.comp_contDiffOn h1).clm_apply h2
  · intro k hk; simp [gsym, hf.2.1 k hk]
  intro j k hk0 hk1
  have hk : 0 < ‖k‖ := norm_pos_iff.2 hk0
  have hl := Bl.norm_iteratedFDerivWithin_le_of_bilinear h1 h2 hs.uniqueDiffOn hk0 (n := j)
    (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen j hs hk0] at hl
  have e : gsym f = fun y => Bl (dotL y) (Complex.I • f y) := rfl
  rw [e]
  refine hl.trans ?_
  have hterm : ∀ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
      ‖iteratedFDerivWithin ℝ i (fun k => dotL k) {k | k ≠ 0} k‖ *
      ‖iteratedFDerivWithin ℝ (j - i) (fun k => Complex.I • f k) {k | k ≠ 0} k‖ ≤
      (j.choose i : ℝ) * (4 * |B (j - i)| * ‖k‖ ^ (-((a - 1 : ℤ) : ℝ) - j) * lam L k ^ C) := by
    intro i hi
    have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [iteratedFDerivWithin_of_isOpen i hs hk0, iteratedFDerivWithin_of_isOpen (j - i) hs hk0]
    have hfa : ContDiffAt ℝ ((j - i : ℕ) : ℕ∞ω) f k :=
      (hf.1.contDiffAt (hs.mem_nhds hk0)).of_le
        (by first
          | exact_mod_cast (WithTop.coe_le_coe.2 (le_top : ((j - i : ℕ) : ℕ∞) ≤ ⊤))
          | exact (WithTop.coe_le_coe.2 (le_top : ((j - i : ℕ) : ℕ∞) ≤ ⊤)))
    rw [iteratedFDeriv_const_smul_apply' hfa, norm_smul, Complex.norm_I, one_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (YMFlow.Lib.Taylor.term_le_Extension hf hL hk0 hk1 hij) (by positivity)
  have hBl := ContinuousLinearMap.norm_smulRightL_le (𝕜 := ℝ) (E := Dir → ℝ) (Fₗ := E)
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
      ‖iteratedFDerivWithin ℝ i (fun k => dotL k) {k | k ≠ 0} k‖ *
      ‖iteratedFDerivWithin ℝ (j - i) (fun k => Complex.I • f k) {k | k ≠ 0} k‖ := by positivity
  calc _ ≤ 1 * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (4 * |B (j - i)| *
        ‖k‖ ^ (-((a - 1 : ℤ) : ℝ) - j) * lam L k ^ C) :=
        mul_le_mul hBl (Finset.sum_le_sum hterm) hsum0 zero_le_one
    _ = _ := by
      rw [one_mul, Bsym, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring

/-- **Differentiation under the integral**: `D(ext χ a f) = ext χ (a-1) (gsym f)`. -/
lemma hasFDerivAt_ext [CompleteSpace E] {χ : ℝ → ℝ} (hχ : IsCutoff χ) {a : ℤ} {C L : ℝ}
    {B : ℕ → ℝ} {f : (Dir → ℝ) → E} (hf : IsSym a C L B f) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (x₀ : Dir → ℝ) : HasFDerivAt (ext χ a f) (ext χ (a - 1) (gsym f) x₀) x₀ := by
  have hg := isSym_gsym hf hL
  obtain ⟨G, hG, hb⟩ := YMFlow.Lib.Taylor.dom_Extension hχ hg hC hL (‖x₀‖ + 1)
  have hF' : ∀ k x, HasFDerivAt (fun y => br χ a k y • f k) (br χ (a - 1) k x • gsym f k) x := by
    intro k x
    refine ((hasFDerivAt_br χ a k x).smul_const (f k)).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply,
      gsym_apply, dC_apply, smul_smul, smul_eq_mul]
  unfold ext
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ one_pos)
    (Filter.Eventually.of_forall fun x => aesm_integrand hχ.1.continuous a f hf.1.continuousOn x)
    (integrable_integrand hχ hf hC hL x₀)
    (aesm_integrand hχ.1.continuous (a - 1) (gsym f) hg.1.continuousOn x₀)
    (by
      filter_upwards [hb] with k hk x hx
      refine hk x ?_
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have := norm_sub_norm_le x x₀
      linarith)
    hG (Filter.Eventually.of_forall fun k x _ => hF' k x)

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Matrix
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem smM_ex (A : LieEnd N) (c : ℝ) : SmM (fun t => YMFlow.Lib.SUChart.ex A (c * t)) :=
  smM_exp (contDiff_const.mul contDiff_id) A

theorem smM_Upsilon (X : Lie N) (x y : Dir → ℝ) : SmM (fun t => Upsilon X t x y) := by
  simp only [YMFlow.Lib.SUChart.Upsilon_eq]
  exact smM_ex _ _

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Matrix
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}
variable {S S' : Type}

theorem smM_frame (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (F : TKer N S S') (s : S) (s' : S') :
    SmM (fun t => F.frame X dS dS' t s s') :=
  (smM_Upsilon X _ _).mul (smM_eval F s s')

theorem ofFrame_apply (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (Fr : ℝ → S → S' → LieEnd N) (n : Fin 3)
    (s : S) (s' : S') :
    TKer.ofFrame X dS dS' Fr n s s' = YMFlow.Lib.Taylor.tcM_Scaling n (fun t => Upsilon X t (dS.pos s) (dS'.pos s') * Fr t s s') := rfl

/-- **The coefficients of the value in transport frames of `ofFrame Fr` are those of `Fr`.** -/
theorem tcM_frame_ofFrame (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (Fr : ℝ → S → S' → LieEnd N)
    (s : S) (s' : S') (hFr : SmM (fun t => Fr t s s')) (j : Fin 3) :
    YMFlow.Lib.Taylor.tcM_Scaling j (fun t => (TKer.ofFrame X dS dS' Fr).frame X dS dS' t s s') = YMFlow.Lib.Taylor.tcM_Scaling j (fun t => Fr t s s') := by
  have hj : (j : ℕ) ≤ 2 := by omega
  have h1 : YMFlow.Lib.Taylor.tcM_Scaling j (fun t => (TKer.ofFrame X dS dS' Fr).frame X dS dS' t s s') =
      YMFlow.Lib.Taylor.tcM_Scaling j (fun t => Upsilon X t (dS'.pos s') (dS.pos s) *
        (Upsilon X t (dS.pos s) (dS'.pos s') * Fr t s s')) := by
    refine tcM_mul_congr_right (smM_Upsilon X _ _) (smM_eval _ s s')
      ((smM_Upsilon X _ _).mul hFr) hj fun k hk => ?_
    have hk3 : k < 3 := by omega
    have := YMFlow.Lib.Taylor.tcM_eval_Scaling (TKer.ofFrame X dS dS' Fr) s s' ⟨k, hk3⟩
    simp only at this
    rw [this, ofFrame_apply]
  rw [h1]
  congr 1
  funext t
  rw [← mul_assoc, YMFlow.Lib.SUChart.Upsilon_inv, one_mul]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open YMFlow Filter Topology
variable {N : ℕ} {Ix : Type} [DecidableEq Ix]

/-- The field `Y` at the site `i`, zero elsewhere. -/
abbrev atI (i : Ix) (Y : Lie N) : Ix → Lie N := Pi.single i Y

/-- The fields of a list of directions. -/
def fieldsL (l : List (Ix × Lie N)) : Fin l.length → (Ix → Lie N) :=
  fun i => atI (l.get i).1 (l.get i).2

/-- The derivative of `F` at `B` along a list of directions. -/
def dD (F : (Ix → Lie N) → ℝ) (B : (Ix → Lie N)) (l : List (Ix × Lie N)) : ℝ :=
  iteratedFDeriv ℝ l.length (sliceX F B (fieldsL l)) 0 (YMFlow.Lib.Misc.ev _)

/-- The slice of `F` at `B` along `l` is of class `C^n` at `0`. -/
def SmL (n : ℕ) (F : (Ix → Lie N) → ℝ) (B : (Ix → Lie N))
    (l : List (Ix × Lie N)) : Prop :=
  ContDiffAt ℝ n (sliceX F B (fieldsL l)) 0

theorem dD_eq (F : (Ix → Lie N) → ℝ) (B : (Ix → Lie N)) (l : List (Ix × Lie N)) :
    dD F B l = iteratedFDeriv ℝ l.length (sliceX F B (fieldsL l)) 0 (YMFlow.Lib.Misc.ev _) :=
  rfl

theorem dD_nil (F : (Ix → Lie N) → ℝ) (B : (Ix → Lie N)) : dD F B [] = F B := by
  simp [dD, sliceX]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor.SmL

open YMFlow Filter Topology
variable {N : ℕ} {Ix : Type} [DecidableEq Ix]

theorem of_le {n m : ℕ} {F : (Ix → Lie N) → ℝ} {B : (Ix → Lie N)}
    {l : List (Ix × Lie N)} (h : SmL n F B l) (hm : m ≤ n) : SmL m F B l :=
  ContDiffAt.of_le h (by exact_mod_cast hm)

end YMFlow.Lib.Taylor.SmL

namespace YMFlow.Lib.Taylor

open YMFlow Filter Topology
variable {N : ℕ} {Ix : Type} [DecidableEq Ix]

omit [DecidableEq Ix] in
theorem sliceX_zero_base (B : (Ix → Lie N)) {K : ℕ}
    (X : Fin K → (Ix → Lie N)) : B + ∑ i, (0 : Fin K → ℝ) i • X i = B := by
  simp

theorem SmL_sub {n : ℕ} {F : (Ix → Lie N) → ℝ} {B : (Ix → Lie N)}
    {l p : List (Ix × Lie N)} (h : SmL n F B l) (hp : ∀ x ∈ p, x ∈ l) : SmL n F B p := by
  have : ∀ j : Fin p.length, ∃ i, l.get i = p.get j := fun j =>
    List.mem_iff_get.1 (hp _ (List.get_mem p j))
  choose ι hι using this
  have hX : fieldsL p = fieldsL l ∘ ι := by
    funext j
    show atI (p.get j).1 (p.get j).2 = atI (l.get (ι j)).1 (l.get (ι j)).2
    rw [hι]
  have := contDiffAt_sliceX_sub F B (fieldsL l) ι 0 h
  rw [sliceX_zero_base] at this
  unfold SmL
  rw [hX]
  exact this

theorem SmL_perm {n : ℕ} {F : (Ix → Lie N) → ℝ} {B : (Ix → Lie N)}
    {l l' : List (Ix × Lie N)} (hp : l.Perm l') (h : SmL n F B l) : SmL n F B l' :=
  SmL_sub h fun _ hx => hp.mem_iff.2 hx

theorem SmL_mul {n : ℕ} {F G : (Ix → Lie N) → ℝ} {B : (Ix → Lie N)}
    {l : List (Ix × Lie N)} (hF : SmL n F B l) (hG : SmL n G B l) :
    SmL n (fun B => F B * G B) B l :=
  ContDiffAt.mul hF hG

theorem fieldsL_cons_succ (a : Ix × Lie N) (l : List (Ix × Lie N)) :
    fieldsL (a :: l) ∘ Fin.succ = fieldsL l :=
  rfl

theorem SmL_shift {n : ℕ} {F : (Ix → Lie N) → ℝ} {B : (Ix → Lie N)}
    {a : Ix × Lie N} {l : List (Ix × Lie N)} (h : SmL n F B (a :: l)) :
    ∀ᶠ s in 𝓝 (0 : ℝ), SmL n F (B + s • atI a.1 a.2) l := by
  have hev : ∀ᶠ y in 𝓝 (0 : Fin (l.length + 1) → ℝ), ContDiffAt ℝ n (sliceX F B (fieldsL (a :: l))) y :=
    ContDiffAt.eventually h (by simp)
  have hc : Tendsto (fun s : ℝ => (Pi.single 0 s : Fin (l.length + 1) → ℝ)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun s : ℝ => (Pi.single 0 s : Fin (l.length + 1) → ℝ) := by
      refine continuous_pi fun j => ?_
      by_cases hj : j = 0
      · subst hj; simpa using continuous_id'
      · simpa [hj] using continuous_const
    simpa using this.tendsto 0
  filter_upwards [hc.eventually hev] with s hs
  have := contDiffAt_sliceX_sub F B (fieldsL (a :: l)) Fin.succ (Pi.single 0 s) hs
  rw [sum_single_smul, fieldsL_cons_succ] at this
  exact this

theorem hasDerivAt_dD_cons (F : (Ix → Lie N) → ℝ) (B : (Ix → Lie N)) (a : Ix × Lie N)
    (l : List (Ix × Lie N)) (h : SmL (l.length + 1) F B (a :: l)) :
    HasDerivAt (fun s : ℝ => dD F (B + s • atI a.1 a.2) l) (dD F B (a :: l)) 0 := by
  have := hasDerivAt_cons F B (fieldsL (a :: l)) (by exact_mod_cast h)
  exact this

omit [DecidableEq Ix] in
/-- The derivative along a sub-list given by an index map, at the base point. -/
theorem iteratedFDeriv_sliceX_comp (F : (Ix → Lie N) → ℝ) (B : (Ix → Lie N)) {m K : ℕ}
    (X : Fin K → (Ix → Lie N)) (ι : Fin m → Fin K) (h : ContDiffAt ℝ m (sliceX F B X) 0) :
    iteratedFDeriv ℝ m (sliceX F B (X ∘ ι)) 0 (YMFlow.Lib.Misc.ev m) =
      iteratedFDeriv ℝ m (sliceX F B X) 0 (fun l => Pi.single (ι l) 1) := by
  have := iteratedFDeriv_sliceX_sub_ev F B X ι 0 h
  rwa [sliceX_zero_base] at this

theorem dD_swap (F : (Ix → Lie N) → ℝ) (B : (Ix → Lie N)) (x y : Ix × Lie N)
    (l : List (Ix × Lie N)) (h : SmL (l.length + 2) F B (y :: x :: l)) :
    dD F B (y :: x :: l) = dD F B (x :: y :: l) := by
  have hX : fieldsL (x :: y :: l) = fieldsL (y :: x :: l) ∘ Equiv.swap 0 1 := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j' => ?_) j) i
    · rfl
    · rfl
    · simp only [Function.comp_apply]
      rw [Equiv.swap_apply_of_ne_of_ne] <;> first | rfl | simp [Fin.ext_iff]
  rw [dD_eq, dD_eq]
  have e := iteratedFDeriv_sliceX_comp F B (fieldsL (y :: x :: l)) (Equiv.swap 0 1)
    (by exact_mod_cast h)
  simp only [List.length_cons] at e ⊢
  rw [hX, e]
  have hs := iteratedFDeriv_swap01 (φ := sliceX F B (fieldsL (y :: x :: l))) (x := 0)
    (by exact_mod_cast h) (YMFlow.Lib.Misc.ev (l.length + 2))
  rw [← hs]
  rfl

/-- **Permutation invariance.** -/
theorem dD_perm (F : (Ix → Lie N) → ℝ) {l l' : List (Ix × Lie N)} (hp : l.Perm l') :
    ∀ B, SmL l.length F B l → dD F B l = dD F B l' := by
  induction hp with
  | nil => intro B _; rfl
  | @cons x l₁ l₂ hp ih =>
    intro B h
    have h1 := hasDerivAt_dD_cons F B x l₁ h
    have h2 := hasDerivAt_dD_cons F B x l₂
      (by have := SmL_perm (hp.cons x) h; simpa [hp.length_eq] using this)
    have hev : (fun s : ℝ => dD F (B + s • atI x.1 x.2) l₁) =ᶠ[𝓝 0]
        fun s => dD F (B + s • atI x.1 x.2) l₂ := by
      filter_upwards [SmL_shift h] with s hs
      exact ih _ (hs.of_le (by simp))
    exact h1.unique (h2.congr_of_eventuallyEq hev)
  | swap x y l =>
    intro B h
    exact dD_swap F B x y l h
  | @trans l₁ l₂ l₃ h₁ _ ih₁ ih₂ =>
    intro B h
    rw [ih₁ B h, ih₂ B (by have := SmL_perm h₁ h; rwa [h₁.length_eq] at this)]

/-- The derivatives along `b` of a function whose slices along `c ++ b` are smooth are smooth along `c`. -/
theorem SmL_dD (F : (Ix → Lie N) → ℝ) (B : (Ix → Lie N)) (c b : List (Ix × Lie N))
    {n j : ℕ} (h : SmL n F B (c ++ b)) (hj : j + b.length ≤ n) :
    SmL j (fun B' => dD F B' b) B c := by
  set X := fieldsL (c ++ b)
  set φ := sliceX F B X
  let ιc : Fin c.length → Fin (c ++ b).length := fun i => ⟨i, by simp; omega⟩
  let ιb : Fin b.length → Fin (c ++ b).length := fun i => ⟨c.length + i, by simp⟩
  have hXc : X ∘ ιc = fieldsL c := by
    funext i
    simp [X, ιc, fieldsL, List.getElem_append_left]
  have hXb : X ∘ ιb = fieldsL b := by
    funext i
    simp [X, ιb, fieldsL]
  have hφ : ContDiffAt ℝ n φ 0 := h
  have hev : ∀ᶠ t in 𝓝 (0 : Fin c.length → ℝ), ContDiffAt ℝ b.length φ (YMFlow.Lib.Misc.embL ιc t) := by
    have h1 : ∀ᶠ y in 𝓝 (0 : Fin (c ++ b).length → ℝ), ContDiffAt ℝ b.length φ y :=
      (hφ.of_le (by exact_mod_cast (le_trans (Nat.le_add_left _ _) hj))).eventually (by simp)
    have hc : Tendsto (YMFlow.Lib.Misc.embL ιc) (𝓝 0) (𝓝 0) := by
      simpa using (YMFlow.Lib.Misc.embL ιc).continuous.tendsto 0
    exact hc.eventually h1
  have hg : ContDiffAt ℝ j (fun t => iteratedFDeriv ℝ b.length φ (YMFlow.Lib.Misc.embL ιc t)
      (fun l => Pi.single (ιb l) 1)) 0 := by
    have h1 : ContDiffAt ℝ j (iteratedFDeriv ℝ b.length φ) (YMFlow.Lib.Misc.embL ιc 0) := by
      rw [map_zero]
      exact hφ.iteratedFDeriv_right (by exact_mod_cast hj)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin b.length => Fin (c ++ b).length → ℝ) ℝ
      _).contDiff.contDiffAt.comp _ (h1.comp _ (YMFlow.Lib.Misc.embL ιc).contDiff.contDiffAt)
  unfold SmL
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [hev] with t ht
  have e := iteratedFDeriv_sliceX_sub_ev F B X ιb (YMFlow.Lib.Misc.embL ιc t) ht
  rw [sum_embL, hXb] at e
  simp only [sliceX, dD_eq]
  rw [← e]
  congr 2
  funext u
  simp only [sliceX]
  congr 2
  rw [← hXc]
  rfl

/-- **Derivatives of derivatives.** -/
theorem dD_append (F : (Ix → Lie N) → ℝ) :
    ∀ (a : List (Ix × Lie N)) (B : (Ix → Lie N)) (b : List (Ix × Lie N)),
      SmL (a.length + b.length) F B (a ++ b) → dD F B (a ++ b) = dD (fun B' => dD F B' b) B a
  | [], B, b, _ => by simp [dD_nil]
  | x :: a, B, b, h => by
    have h1 := hasDerivAt_dD_cons F B x (a ++ b)
      (h.of_le (by simp only [List.length_cons, List.length_append]; omega))
    have h2 := hasDerivAt_dD_cons (fun B' => dD F B' b) B x a
      (SmL_dD F B (x :: a) b h (by simp))
    have hev : (fun s : ℝ => dD F (B + s • atI x.1 x.2) (a ++ b)) =ᶠ[𝓝 0]
        fun s => dD (fun B' => dD F B' b) (B + s • atI x.1 x.2) a := by
      filter_upwards [SmL_shift h] with s hs
      exact dD_append F a _ b (hs.of_le (by simp))
    exact h1.unique (h2.congr_of_eventuallyEq hev)

/-- **The Leibniz rule.** -/
theorem dD_mul (F G : (Ix → Lie N) → ℝ) :
    ∀ (l : List (Ix × Lie N)) (B : (Ix → Lie N)), SmL l.length F B l → SmL l.length G B l →
      dD (fun B => F B * G B) B l = ((YMFlow.Lib.Graphs.split l).map fun pq => dD F B pq.1 * dD G B pq.2).sum
  | [], B, _, _ => by simp [YMFlow.Lib.Graphs.split, dD_nil]
  | a :: l, B, hF, hG => by
    have h1 := hasDerivAt_dD_cons (fun B => F B * G B) B a l (SmL_mul hF hG)
    have h2 : HasDerivAt (fun s : ℝ => ((YMFlow.Lib.Graphs.split l).map fun pq =>
        dD F (B + s • atI a.1 a.2) pq.1 * dD G (B + s • atI a.1 a.2) pq.2).sum)
        (((YMFlow.Lib.Graphs.split l).map fun pq => dD F B (a :: pq.1) * dD G B pq.2 +
          dD F B pq.1 * dD G B (a :: pq.2)).sum) 0 := by
      refine YMFlow.Lib.Graphs.hasDerivAt_list_sum _
        (fun (pq : List (Ix × Lie N) × List (Ix × Lie N)) (s : ℝ) => dD F (B + s • atI a.1 a.2) pq.1 *
        dD G (B + s • atI a.1 a.2) pq.2) _ fun pq hpq => ?_
      have hp := YMFlow.Lib.Graphs.perm_of_mem_split l hpq
      have hlen : pq.1.length + pq.2.length = l.length := by
        simpa using hp.length_eq
      have hmem : ∀ x ∈ pq.1 ++ pq.2, x ∈ l := fun x hx => hp.mem_iff.1 hx
      have hF1 : SmL (pq.1.length + 1) F B (a :: pq.1) :=
        SmL_sub (hF.of_le (by simp; omega)) fun x hx => by
          simp only [List.mem_cons] at hx ⊢
          rcases hx with hx | hx
          · exact Or.inl hx
          · exact Or.inr (hmem x (List.mem_append_left _ hx))
      have hG2 : SmL (pq.2.length + 1) G B (a :: pq.2) :=
        SmL_sub (hG.of_le (by simp; omega)) fun x hx => by
          simp only [List.mem_cons] at hx ⊢
          rcases hx with hx | hx
          · exact Or.inl hx
          · exact Or.inr (hmem x (List.mem_append_right _ hx))
      have := (hasDerivAt_dD_cons F B a pq.1 hF1).mul (hasDerivAt_dD_cons G B a pq.2 hG2)
      simp only [zero_smul, add_zero] at this
      exact this
    have hev : (fun s : ℝ => dD (fun B => F B * G B) (B + s • atI a.1 a.2) l) =ᶠ[𝓝 0]
        fun s => ((YMFlow.Lib.Graphs.split l).map fun pq =>
          dD F (B + s • atI a.1 a.2) pq.1 * dD G (B + s • atI a.1 a.2) pq.2).sum := by
      filter_upwards [SmL_shift hF, SmL_shift hG] with s hsF hsG
      exact dD_mul F G l _ (hsF.of_le (by simp)) (hsG.of_le (by simp))
    rw [h1.unique (h2.congr_of_eventuallyEq hev)]
    simp [YMFlow.Lib.Graphs.split, List.map_append, List.sum_append, List.sum_map_add, Function.comp_def]

omit [DecidableEq Ix] in
theorem iteratedFDeriv_sliceX_cast (F : (Ix → Lie N) → ℝ) (B : (Ix → Lie N)) {k k' : ℕ}
    (h : k' = k) (X : Fin k → (Ix → Lie N)) :
    iteratedFDeriv ℝ k' (sliceX F B (X ∘ Fin.cast h)) 0 (YMFlow.Lib.Misc.ev k') =
      iteratedFDeriv ℝ k (sliceX F B X) 0 (YMFlow.Lib.Misc.ev k) := by
  subst h
  rfl

omit [DecidableEq Ix] in
theorem contDiffAt_sliceX_cast (F : (Ix → Lie N) → ℝ) (B : (Ix → Lie N)) {k k' : ℕ}
    (h : k' = k) (X : Fin k → (Ix → Lie N)) (n : ℕ) :
    ContDiffAt ℝ n (sliceX F B (X ∘ Fin.cast h)) 0 ↔ ContDiffAt ℝ n (sliceX F B X) 0 := by
  subst h
  rfl

theorem fieldsL_ofFn {k : ℕ} (fs : Fin k → Ix) (Ys : Fin k → Lie N) :
    fieldsL (List.ofFn fun i => (fs i, Ys i)) =
      (fun i => atI (fs i) (Ys i)) ∘ Fin.cast (List.length_ofFn) := by
  funext i
  simp [fieldsL]
  rfl

theorem dD_ofFn (F : (Ix → Lie N) → ℝ) (B : (Ix → Lie N)) {k : ℕ} (fs : Fin k → Ix)
    (Ys : Fin k → Lie N) : dD F B (List.ofFn fun i => (fs i, Ys i)) =
      iteratedFDeriv ℝ k (sliceX F B fun i => atI (fs i) (Ys i)) 0 (YMFlow.Lib.Misc.ev k) := by
  rw [dD_eq, fieldsL_ofFn, iteratedFDeriv_sliceX_cast]

theorem dD_ofFn_dirDeriv (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) {k : ℕ} (fs : Fin k → Link ℤ)
    (Ys : Fin k → Lie N) : dD F B (List.ofFn fun i => (fs i, Ys i)) = dirDeriv F B fs Ys := by
  rw [dD_ofFn]
  rfl

theorem dD_ofFn_labDeriv (F : (Ix → Lie N) → ℝ) {k : ℕ} (is : Fin k → Ix × LieIdx N) :
    dD F 0 (List.ofFn fun i => ((is i).1, lieBasis N (is i).2)) = labDeriv F is := by
  rw [dD_ofFn]
  unfold labDeriv sliceX
  simp only [zero_add]

theorem SmL_ofFn {n : ℕ} (F : (Ix → Lie N) → ℝ) (B : (Ix → Lie N)) {k : ℕ}
    (fs : Fin k → Ix) (Ys : Fin k → Lie N) :
    SmL n F B (List.ofFn fun i => (fs i, Ys i)) ↔
      ContDiffAt ℝ n (sliceX F B fun i => atI (fs i) (Ys i)) 0 := by
  unfold SmL
  rw [fieldsL_ofFn, contDiffAt_sliceX_cast]

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open Matrix
open YMFlow
variable {N : ℕ} {S S₀ S' : Type}

/-- The coefficient of `t^j` of the value in transport frames. -/
def fc (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (K : TKer N S S') (j : ℕ) (s : S) (s' : S') :
    LieEnd N :=
  YMFlow.Lib.Taylor.tcM_Scaling j (fun t => K.frame X dS dS' t s s')

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped ContDiff
open YMFlow

theorem abs_coord_le_Compositions (v : Dir → ℝ) (i : Dir) : |v i| ≤ ‖v‖ := by
  have := norm_le_pi_norm v i
  rwa [Real.norm_eq_abs] at this

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open MeasureTheory Set Real Filter Topology
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A fixed bump: one on `‖y‖ ≤ 1`, zero on `‖y‖ ≥ 2`. -/
def bump : ContDiffBump (0 : Dir → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- `φ(k) = bump(r k)`. -/
def phi (r : ℝ) (k : Dir → ℝ) : ℝ := bump (r • k)

/-- `ψ = 1 - φ`. -/
def psi_Extension (r : ℝ) (k : Dir → ℝ) : ℝ := 1 - phi r k

/-- `M = 1 + L + log(2 + r)`. -/
def Mlog (L r : ℝ) : ℝ := 1 + L + Real.log (2 + r)

lemma one_le_Mlog {L r : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) : 1 ≤ Mlog L r := by
  unfold Mlog
  have : 0 ≤ Real.log (2 + r) := Real.log_nonneg (by linarith)
  linarith

lemma bump_eq_one {y : Dir → ℝ} (hy : ‖y‖ ≤ 1) : bump y = 1 :=
  bump.one_of_mem_closedBall (by simpa [bump] using hy)

lemma bump_eq_zero {y : Dir → ℝ} (hy : 2 ≤ ‖y‖) : bump y = 0 :=
  bump.zero_of_le_dist (by simpa [bump] using hy)

lemma phi_nonneg (r : ℝ) (k : Dir → ℝ) : 0 ≤ phi r k := bump.nonneg

lemma phi_le_one (r : ℝ) (k : Dir → ℝ) : phi r k ≤ 1 := bump.le_one

lemma norm_smul_r {r : ℝ} (hr : 0 < r) (k : Dir → ℝ) : ‖r • k‖ = r * ‖k‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]

lemma psi_eq_zero {r : ℝ} (hr : 0 < r) {k : Dir → ℝ} (hk : ‖k‖ ≤ 1 / r) : YMFlow.Lib.Taylor.psi_Extension r k = 0 := by
  unfold YMFlow.Lib.Taylor.psi_Extension phi
  rw [bump_eq_one, sub_self]
  rw [norm_smul_r hr]
  rw [le_div_iff₀ hr] at hk; linarith

lemma phi_eq_zero {r : ℝ} (hr : 0 < r) {k : Dir → ℝ} (hk : 2 / r ≤ ‖k‖) : phi r k = 0 := by
  unfold phi
  apply bump_eq_zero
  rw [norm_smul_r hr]
  rw [div_le_iff₀ hr] at hk; linarith

lemma abs_psi_le (r : ℝ) (k : Dir → ℝ) : |YMFlow.Lib.Taylor.psi_Extension r k| ≤ 1 := by
  unfold YMFlow.Lib.Taylor.psi_Extension; rw [abs_le]; constructor <;> linarith [phi_nonneg r k, phi_le_one r k]

lemma contDiff_phi (r : ℝ) : ContDiff ℝ ∞ (phi r) :=
  bump.contDiff.comp (contDiff_id.const_smul r)

lemma contDiff_psi (r : ℝ) : ContDiff ℝ ∞ (YMFlow.Lib.Taylor.psi_Extension r) := contDiff_const.sub (contDiff_phi r)

lemma bump_deriv_bound (i : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖iteratedFDeriv ℝ i bump y‖ ≤ M := by
  obtain ⟨M, hM⟩ := (bump.contDiff.continuous_iteratedFDeriv (m := i)
    (by exact_mod_cast le_top)).bounded_above_of_compact_support
    (bump.hasCompactSupport.iteratedFDeriv i)
  exact ⟨max M 0, le_max_right _ _, fun y => (hM y).trans (le_max_left _ _)⟩

/-- A bound of `‖D^i bump‖`. -/
def Mb (i : ℕ) : ℝ := (bump_deriv_bound i).choose

lemma Mb_nonneg (i : ℕ) : 0 ≤ Mb i := (bump_deriv_bound i).choose_spec.1

lemma norm_iteratedFDeriv_bump_le (i : ℕ) (y : Dir → ℝ) : ‖iteratedFDeriv ℝ i bump y‖ ≤ Mb i :=
  (bump_deriv_bound i).choose_spec.2 y

lemma iteratedFDeriv_eq_zero_of_eventually {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : (Dir → ℝ) → F} {k : Dir → ℝ} (h : g =ᶠ[𝓝 k] fun _ => 0) (i : ℕ) :
    iteratedFDeriv ℝ i g k = 0 := by
  rw [(h.iteratedFDeriv ℝ i).eq_of_nhds]; simp

lemma norm_iteratedFDeriv_phi_le_Extension {r : ℝ} (hr : 0 < r) (i : ℕ) (k : Dir → ℝ) :
    ‖iteratedFDeriv ℝ i (phi r) k‖ ≤ Mb i * r ^ i := by
  have e : phi r = bump ∘ (r • ContinuousLinearMap.id ℝ (Dir → ℝ)) := by
    ext y; simp [phi]
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ bump.contDiff k
    (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h1 : ‖r • ContinuousLinearMap.id ℝ (Dir → ℝ)‖ ≤ r := by
    refine (norm_smul_le r (ContinuousLinearMap.id ℝ (Dir → ℝ))).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le ContinuousLinearMap.norm_id_le
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul (norm_iteratedFDeriv_bump_le i _) (pow_le_pow_left₀ (norm_nonneg _) h1 i)
    (by positivity) (Mb_nonneg i)

/-- The constants of `ψ`. -/
def Mpsi (i : ℕ) : ℝ := max 1 (Mb i * 2 ^ i)

lemma norm_iteratedFDeriv_psi_le {r : ℝ} (hr : 0 < r) (i : ℕ) {k : Dir → ℝ} (hk : k ≠ 0) :
    ‖iteratedFDeriv ℝ i (YMFlow.Lib.Taylor.psi_Extension r) k‖ ≤ Mpsi i * ‖k‖ ^ (-(i : ℝ)) := by
  have hk' : 0 < ‖k‖ := norm_pos_iff.2 hk
  rcases i with _ | i
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    simp only [CharP.cast_eq_zero, neg_zero, Real.rpow_zero, mul_one]
    exact (abs_psi_le r k).trans (le_max_left _ _)
  have e : iteratedFDeriv ℝ (i + 1) (YMFlow.Lib.Taylor.psi_Extension r) k = -iteratedFDeriv ℝ (i + 1) (phi r) k := by
    have : YMFlow.Lib.Taylor.psi_Extension r = (fun _ => (1 : ℝ)) - phi r := rfl
    rw [this, iteratedFDeriv_sub_apply contDiffAt_const ((contDiff_phi r).contDiffAt.of_le
      (by exact_mod_cast le_top)), iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, zero_sub]
  rw [e, norm_neg]
  rcases le_or_gt (r * ‖k‖) 2 with h2 | h2
  · refine (YMFlow.Lib.Taylor.norm_iteratedFDeriv_phi_le_Extension hr _ k).trans ?_
    have hr' : r ≤ 2 * ‖k‖⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hk']; exact h2
    calc Mb (i + 1) * r ^ (i + 1) ≤ Mb (i + 1) * (2 * ‖k‖⁻¹) ^ (i + 1) := by
          gcongr; exact Mb_nonneg _
      _ = Mb (i + 1) * 2 ^ (i + 1) * ‖k‖ ^ (-((i + 1 : ℕ) : ℝ)) := by
          rw [Real.rpow_neg hk'.le, Real.rpow_natCast, mul_pow, inv_pow]; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · have hz : phi r =ᶠ[𝓝 k] fun _ => 0 := by
      have : {y : Dir → ℝ | 2 / r < ‖y‖} ∈ 𝓝 k :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds
          (by show 2 / r < ‖k‖; rw [div_lt_iff₀ hr]; linarith)
      filter_upwards [this] with y hy using phi_eq_zero hr hy.le
    rw [iteratedFDeriv_eq_zero_of_eventually hz, norm_zero]
    have := le_max_left 1 (Mb (i + 1) * 2 ^ (i + 1))
    unfold Mpsi
    positivity

lemma Mpsi_pos (i : ℕ) : 0 < Mpsi i := lt_of_lt_of_le one_pos (le_max_left _ _)

lemma lam_le_Mlog {L r : ℝ} (hr : 0 < r) {k : Dir → ℝ} (hk1 : 1 / r ≤ ‖k‖) (hk2 : ‖k‖ ≤ 1) :
    lam L k ≤ Mlog L r := by
  have hk : 0 < ‖k‖ := lt_of_lt_of_le (by positivity) hk1
  unfold lam Mlog
  rw [abs_of_nonpos (Real.log_nonpos hk.le hk2)]
  have h1 : -Real.log ‖k‖ ≤ Real.log r := by
    rw [← Real.log_inv]
    apply Real.log_le_log (by positivity)
    rw [inv_le_comm₀ hk hr]; rwa [one_div] at hk1
  have h2 : Real.log r ≤ Real.log (2 + r) := Real.log_le_log hr (by linarith)
  linarith

lemma norm_f_le {a : ℤ} {C L : ℝ} {B : ℕ → ℝ} {f : (Dir → ℝ) → E} (hf : IsSym a C L B f)
    (hL : 0 ≤ L) (hC : 0 ≤ C) {r : ℝ} (hr : 0 < r) {k : Dir → ℝ} (hk1 : 1 / r ≤ ‖k‖)
    (hk2 : ‖k‖ ≤ 1) : ‖f k‖ ≤ |B 0| * ‖k‖ ^ (-(a : ℝ)) * Mlog L r ^ C := by
  have hk : 0 < ‖k‖ := lt_of_lt_of_le (by positivity) hk1
  have := hf.2.2 0 k (norm_pos_iff.1 hk) hk2
  rw [norm_iteratedFDeriv_zero] at this
  simp only [CharP.cast_eq_zero, sub_zero] at this
  refine this.trans ?_
  have h0 : 0 ≤ lam L k ^ C := Real.rpow_nonneg (by linarith [one_le_lam hL k]) _
  have h1 : lam L k ^ C ≤ Mlog L r ^ C :=
    Real.rpow_le_rpow (by linarith [one_le_lam hL k]) (lam_le_Mlog hr hk1 hk2) hC
  have h2 : B 0 * ‖k‖ ^ (-(a : ℝ)) ≤ |B 0| * ‖k‖ ^ (-(a : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  exact mul_le_mul h2 h1 h0 (by positivity)

/-- The high-frequency part of the symbol, `ψ f`. -/
def gpsi (r : ℝ) (f : (Dir → ℝ) → E) (k : Dir → ℝ) : E := YMFlow.Lib.Taylor.psi_Extension r k • f k

lemma gpsi_eq_zero_small {r : ℝ} (hr : 0 < r) (f : (Dir → ℝ) → E) {k : Dir → ℝ}
    (hk : ‖k‖ ≤ 1 / r) : gpsi r f k = 0 := by
  simp [gpsi, psi_eq_zero hr hk]

lemma gpsi_eventually_zero_small {r : ℝ} (hr : 0 < r) (f : (Dir → ℝ) → E) {k : Dir → ℝ}
    (hk : ‖k‖ < 1 / r) : gpsi r f =ᶠ[𝓝 k] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hk] with y hy
  exact gpsi_eq_zero_small hr f (le_of_lt hy)

lemma gpsi_eventually_zero_large {a : ℤ} {C L : ℝ} {B : ℕ → ℝ} {f : (Dir → ℝ) → E}
    (hf : IsSym a C L B f) (r : ℝ) {k : Dir → ℝ} (hk : 1 < ‖k‖) :
    gpsi r f =ᶠ[𝓝 k] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hk] with y hy
  simp [gpsi, hf.2.1 y (le_of_lt hy)]

lemma contDiff_gpsi {a : ℤ} {C L : ℝ} {B : ℕ → ℝ} {f : (Dir → ℝ) → E} (hf : IsSym a C L B f)
    {r : ℝ} (hr : 0 < r) : ContDiff ℝ ∞ (gpsi r f) := by
  rw [contDiff_iff_contDiffAt]
  intro k
  by_cases hk : k = 0
  · subst hk
    exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      (gpsi_eventually_zero_small hr f (by simp; positivity))
  · exact ((contDiff_psi r).contDiffAt).smul (hf.1.contDiffAt (isOpen_ne_zero.mem_nhds hk))

lemma hasCompactSupport_gpsi {a : ℤ} {C L : ℝ} {B : ℕ → ℝ} {f : (Dir → ℝ) → E}
    (hf : IsSym a C L B f) (r : ℝ) : HasCompactSupport (gpsi r f) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Dir → ℝ) 1) fun k hk => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hk
  simp [gpsi, hf.2.1 k hk.le]

/-- The constants of `ψ f`. -/
def Kg (B : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * Mpsi i * |B (p - i)|

lemma Kg_nonneg (B : ℕ → ℝ) (p : ℕ) : 0 ≤ Kg B p :=
  Finset.sum_nonneg fun i _ => by have := Mpsi_pos i; positivity

end YMFlow.Lib.Taylor
