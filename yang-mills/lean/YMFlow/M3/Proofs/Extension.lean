module

public import YMFlow.M3.Statements.Frames
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import YMFlow.Defs.Lattice
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
import YMFlow.Lib.Poly.Poly03
import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Taylor.Taylor08
import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Misc.PI1

/-!
# x.extension (B:217-228)

The derivative of `ext χ a f` is `ext χ (a-1) (gsym f)` (`hasFDerivAt_ext`), with `gsym f` again a symbol of the
class, one order lower. So the bound of order `q` is the bound of order `0` (`core_bound`) for a symbol of order
`a - q`, valued in a space of continuous linear maps; smoothness follows by the same induction. The statement's
Euclidean norm `|·|` is compared with the sup norm: `‖k‖ ≤ |k| ≤ 2‖k‖`.
-/

public section

noncomputable section

open MeasureTheory Real

open scoped ContDiff

namespace YMFlow.M3.Proofs.Extension

universe u

lemma fderiv_ext {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {χ : ℝ → ℝ} (hχ : IsCutoff χ) {a : ℤ} {C L : ℝ} {B : ℕ → ℝ} {f : (Dir → ℝ) → E}
    (hf : Lib.Taylor.IsSym a C L B f) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    fderiv ℝ (Lib.Taylor.ext χ a f) = Lib.Taylor.ext χ (a - 1) (Lib.Taylor.gsym f) :=
  funext fun x => (Lib.Taylor.hasFDerivAt_ext hχ hf hC hL x).fderiv

/-- **Bounds of all orders**, by induction on `q`, generalizing the space of values. -/
theorem deriv_bound {χ : ℝ → ℝ} (hχ : IsCutoff χ) {C : ℝ} (hC : 0 ≤ C) :
    ∀ (q : ℕ) (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (a : ℤ),
      a ≤ 5 → ∀ B : ℕ → ℝ, ∃ K : ℝ, ∀ L : ℝ, 0 ≤ L → ∀ f : (Dir → ℝ) → E, Lib.Taylor.IsSym a C L B f →
        ∀ x : Dir → ℝ, 1 / 2 ≤ ‖x‖ →
          ‖iteratedFDeriv ℝ q (Lib.Taylor.ext χ a f) x‖ ≤ K * ‖x‖ ^ ((a : ℝ) - 4 - q) * Lib.Taylor.Mlog L ‖x‖ ^ (C + 1)
  | 0 => fun E _ _ _ a ha B => by
    obtain ⟨K, hK⟩ := Lib.Taylor.core_bound (E := E) hχ ha hC B
    refine ⟨K, fun L hL f hf x hx => ?_⟩
    rw [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero]
    exact hK L hL f hf x hx
  | q + 1 => fun E _ _ _ a ha B => by
    obtain ⟨K, hK⟩ := deriv_bound hχ hC q ((Dir → ℝ) →L[ℝ] E) (a - 1) (by omega) (Lib.Taylor.Bsym B)
    refine ⟨K, fun L hL f hf x hx => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv, fderiv_ext hχ hf hC hL]
    refine (hK L hL (Lib.Taylor.gsym f) (Lib.Taylor.isSym_gsym hf hL) x hx).trans (le_of_eq ?_)
    push_cast
    ring_nf

/-- **Smoothness**, by the same induction. -/
theorem contDiff_ext_nat {χ : ℝ → ℝ} (hχ : IsCutoff χ) {C : ℝ} (hC : 0 ≤ C) :
    ∀ (n : ℕ) (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (a : ℤ)
      (B : ℕ → ℝ) (L : ℝ), 0 ≤ L → ∀ f : (Dir → ℝ) → E, Lib.Taylor.IsSym a C L B f →
        ContDiff ℝ n (Lib.Taylor.ext χ a f)
  | 0 => fun E _ _ _ a B L hL f hf => by
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 fun x => (Lib.Taylor.hasFDerivAt_ext hχ hf hC hL x).continuousAt
  | n + 1 => fun E _ _ _ a B L hL f hf => by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (Lib.Taylor.hasFDerivAt_ext hχ hf hC hL x).differentiableAt, by simp, ?_⟩
    rw [fderiv_ext hχ hf hC hL]
    exact contDiff_ext_nat hχ hC n _ (a - 1) (Lib.Taylor.Bsym B) L hL (Lib.Taylor.gsym f) (Lib.Taylor.isSym_gsym hf hL)

lemma contDiff_ext {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {χ : ℝ → ℝ} (hχ : IsCutoff χ) {a : ℤ} {C L : ℝ} {B : ℕ → ℝ} {f : (Dir → ℝ) → E}
    (hf : Lib.Taylor.IsSym a C L B f) (hC : 0 ≤ C) (hL : 0 ≤ L) : ContDiff ℝ ∞ (Lib.Taylor.ext χ a f) :=
  contDiff_infty.2 fun n => contDiff_ext_nat hχ hC n E a B L hL f hf

/-! ## From the statement (Euclidean norm) to the symbol class (sup norm) -/

lemma isSym_of_hyp {a : ℕ} {C L : ℝ} {Cq : ℕ → ℝ} {g : (Dir → ℝ) → ℂ} (hL : 0 ≤ L)
    (h1 : ContDiffOn ℝ ∞ g {k | k ≠ 0}) (h2 : ∀ k, 1 ≤ enorm4 k → g k = 0)
    (h3 : ∀ (q : ℕ) (k : Dir → ℝ), k ≠ 0 → enorm4 k ≤ 1 →
      ‖iteratedFDeriv ℝ q g k‖ ≤
        Cq q * enorm4 k ^ (-(a : ℝ) - q) * (L + |Real.log (enorm4 k)| + 1) ^ C) :
    Lib.Taylor.IsSym (a : ℤ) (max C 0) L (fun j => |Cq j|) g := by
  refine ⟨h1, fun k hk => h2 k (hk.trans (Lib.Poly.norm_le_enorm4 k)), fun j k hk0 hk1 => ?_⟩
  have hk : 0 < ‖k‖ := norm_pos_iff.2 hk0
  have hl1 : 1 ≤ Lib.Taylor.lam L k := Lib.Taylor.one_le_lam hL k
  have hR : 0 ≤ |Cq j| * ‖k‖ ^ (-((a : ℤ) : ℝ) - j) * Lib.Taylor.lam L k ^ max C 0 := by
    have : 0 ≤ Lib.Taylor.lam L k ^ max C 0 := Real.rpow_nonneg (by linarith) _
    positivity
  by_cases hE : enorm4 k ≤ 1
  · have hkE : ‖k‖ ≤ enorm4 k := Lib.Poly.norm_le_enorm4 k
    have hE0 : 0 < enorm4 k := lt_of_lt_of_le hk hkE
    have b1 : enorm4 k ^ (-(a : ℝ) - j) ≤ ‖k‖ ^ (-((a : ℤ) : ℝ) - j) := by
      rw [Int.cast_natCast]
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      exact Real.rpow_le_rpow_of_nonpos hk hkE (by linarith)
    have hb1 : 1 ≤ L + |Real.log (enorm4 k)| + 1 := by
      have := abs_nonneg (Real.log (enorm4 k)); linarith
    have b2 : L + |Real.log (enorm4 k)| + 1 ≤ Lib.Taylor.lam L k := by
      unfold Lib.Taylor.lam
      rw [abs_of_nonpos (Real.log_nonpos hE0.le hE),
        abs_of_nonpos (Real.log_nonpos hk.le (hkE.trans hE))]
      have := Real.log_le_log hk hkE
      linarith
    have b3 : (L + |Real.log (enorm4 k)| + 1) ^ C ≤ Lib.Taylor.lam L k ^ max C 0 :=
      (Real.rpow_le_rpow_of_exponent_le hb1 (le_max_left _ _)).trans
        (Real.rpow_le_rpow (by linarith) b2 (le_max_right _ _))
    refine (h3 j k hk0 hE).trans ?_
    have : 0 ≤ (L + |Real.log (enorm4 k)| + 1) ^ C := Real.rpow_nonneg (by linarith) _
    calc Cq j * enorm4 k ^ (-(a : ℝ) - j) * (L + |Real.log (enorm4 k)| + 1) ^ C
        ≤ |Cq j| * enorm4 k ^ (-(a : ℝ) - j) * (L + |Real.log (enorm4 k)| + 1) ^ C := by
          gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr
  · have hz : g =ᶠ[nhds k] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const Lib.Misc.continuous_enorm4).mem_nhds (not_le.1 hE)] with y hy
      exact h2 y (le_of_lt hy)
    rw [Lib.Taylor.iteratedFDeriv_eq_zero_of_eventually hz, norm_zero]
    exact hR

lemma fourierExt_eq (χ : ℝ → ℝ) (a : ℕ) (f : (Dir → ℝ) → ℂ) :
    M3.Extension.fourierExt χ a f = fun x => (((2 * π) ^ 4)⁻¹ : ℝ) • Lib.Taylor.ext χ (a : ℤ) f x := by
  funext x
  unfold M3.Extension.fourierExt Lib.Taylor.ext
  congr 2
  funext k
  exact Lib.Taylor.extIntegrand_eq χ a f x k

lemma rpow_norm_le {x : Dir → ℝ} (hx : 1 ≤ enorm4 x) {s : ℝ} {q : ℕ} (hs : |s| ≤ q + 4) :
    ‖x‖ ^ s ≤ 2 ^ (q + 4) * enorm4 x ^ s := by
  have hE2 := Lib.Poly.enorm4_le x
  have hE := Lib.Poly.norm_le_enorm4 x
  have hxn : 0 < ‖x‖ := by linarith
  have h2 : (1 : ℝ) ≤ 2 ^ (q + 4) := one_le_pow₀ (by norm_num)
  have hEs : 0 ≤ enorm4 x ^ s := Real.rpow_nonneg (by linarith) _
  rcases le_or_gt 0 s with hs0 | hs0
  · calc ‖x‖ ^ s ≤ enorm4 x ^ s := Real.rpow_le_rpow hxn.le hE hs0
      _ ≤ _ := le_mul_of_one_le_left hEs h2
  · have h1 : ‖x‖ ^ s ≤ (enorm4 x / 2) ^ s :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hs0.le
    rw [Real.div_rpow (by linarith) (by norm_num)] at h1
    refine h1.trans ?_
    rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num), mul_comm]
    gcongr
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    have := neg_abs_le s
    linarith

/-- **x.extension**. -/
theorem proof : _root_.YMFlow.M3.Extension.Stmt := by
  intro χ hχ a ha f C Cq hf
  set C' := max C 0 with hC'def
  have hC' : 0 ≤ C' := le_max_right _ _
  set B : ℕ → ℝ := fun j => |Cq j|
  have hL : ∀ R : ℝ, 2 ≤ R → 0 ≤ Real.log R := fun R hR => Real.log_nonneg (by linarith)
  have hsym : ∀ R : ℝ, 2 ≤ R → Lib.Taylor.IsSym (a : ℤ) C' (Real.log R) B (f R) := fun R hR =>
    isSym_of_hyp (hL R hR) (hf R hR).1 (hf R hR).2.1 (hf R hR).2.2
  have hK := fun q => deriv_bound hχ hC' q ℂ (a : ℤ) (by exact_mod_cast ha) B
  choose K hK using hK
  have hc : (0 : ℝ) ≤ ((2 * π) ^ 4)⁻¹ := by positivity
  refine ⟨fun q => ((2 * π) ^ 4)⁻¹ * max (K q) 0 * 2 ^ (q + 4), fun R hR => ⟨?_, ?_, ?_⟩⟩
  · intro x
    have e : M3.Extension.extIntegrand χ a (f R) x = fun k => Lib.Taylor.br χ a k x • f R k :=
      funext fun k => Lib.Taylor.extIntegrand_eq χ a (f R) x k
    rw [e]
    exact Lib.Taylor.integrable_integrand hχ (hsym R hR) hC' (hL R hR) x
  · rw [fourierExt_eq]
    exact (contDiff_ext hχ (hsym R hR) hC' (hL R hR)).const_smul _
  · intro q x hx
    have hcd := contDiff_ext hχ (hsym R hR) hC' (hL R hR)
    rw [fourierExt_eq, iteratedFDeriv_const_smul_apply'
      (hcd.contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul, Real.norm_of_nonneg hc]
    have hx2 : 1 / 2 ≤ ‖x‖ := by have := Lib.Poly.enorm4_le x; linarith
    have hb := hK q (Real.log R) (hL R hR) (f R) (hsym R hR) x hx2
    have hxn : 0 < ‖x‖ := by linarith
    set s : ℝ := (a : ℝ) - 4 - q
    have hs' : ((a : ℤ) : ℝ) - 4 - q = s := by push_cast; rfl
    rw [hs'] at hb
    have hs : |s| ≤ q + 4 := by
      have : (a : ℝ) ≤ 5 := by exact_mod_cast ha
      have : (0 : ℝ) ≤ a := by positivity
      have : (0 : ℝ) ≤ q := by positivity
      rw [abs_le]; constructor <;> simp only [s] <;> linarith
    have hp := rpow_norm_le hx hs
    have hM1 : 1 ≤ Lib.Taylor.Mlog (Real.log R) ‖x‖ := Lib.Taylor.one_le_Mlog (hL R hR) hxn.le
    have hM : Lib.Taylor.Mlog (Real.log R) ‖x‖ ^ (C' + 1) ≤
        (1 + Real.log R + Real.log (2 + enorm4 x)) ^ (C' + 1) := by
      apply Real.rpow_le_rpow (by linarith) _ (by linarith)
      unfold Lib.Taylor.Mlog
      have := Real.log_le_log (by linarith) (by linarith [Lib.Poly.norm_le_enorm4 x] :
        2 + ‖x‖ ≤ 2 + enorm4 x)
      linarith
    have hxs : 0 ≤ ‖x‖ ^ s := Real.rpow_nonneg hxn.le _
    have hMp : 0 ≤ Lib.Taylor.Mlog (Real.log R) ‖x‖ ^ (C' + 1) := Real.rpow_nonneg (by linarith) _
    calc ((2 * π) ^ 4)⁻¹ * ‖iteratedFDeriv ℝ q (Lib.Taylor.ext χ (a : ℤ) (f R)) x‖
        ≤ ((2 * π) ^ 4)⁻¹ * (max (K q) 0 * ‖x‖ ^ s * Lib.Taylor.Mlog (Real.log R) ‖x‖ ^ (C' + 1)) := by
          gcongr
          exact hb.trans (by gcongr; exact le_max_left _ _)
      _ ≤ ((2 * π) ^ 4)⁻¹ * (max (K q) 0 * (2 ^ (q + 4) * enorm4 x ^ s) *
          (1 + Real.log R + Real.log (2 + enorm4 x)) ^ (C' + 1)) := by
          have := le_max_right (K q) 0
          gcongr
      _ = _ := by ring

end YMFlow.M3.Proofs.Extension
