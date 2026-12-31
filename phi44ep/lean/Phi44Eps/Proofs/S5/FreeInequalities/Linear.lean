module

public import Phi44Eps.Statements.S5.FreeStateStatements
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Linear observables with summable weights

Paper `paper/phi44eps.tex`, lines 1058 and 5457. If `E[φ(x)²] ≤ M` for all `x`, then `E[(∑_x |f(x)φ(x)|)²] = ∑_{x,y} |f(x)f(y)| E[|φ(x)φ(y)|] ≤ M (∑_x |f(x)|)²`. So the series
converges absolutely almost surely, its sum is in `L²`, and the same bound for the sum over the complement of a finite set gives the convergence in `L²`.

* `linearObservables`: the target.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace LinearObservables

variable {μ : Measure Field} {M : ℝ}

/-- `E[|φ(x)φ(y)|] ≤ M` in `[0,∞]`. -/
private theorem lintegral_pair_le (h : ∀ x, MemLp (fun φ : Field => φ x) 2 μ ∧ ∫ φ, φ x ^ 2 ∂μ ≤ M) (x y : Site) :
    ∫⁻ φ, ENNReal.ofReal |φ x| * ENNReal.ofReal |φ y| ∂μ ≤ ENNReal.ofReal M := by
  have hx := (h x).1.integrable_sq
  have hy := (h y).1.integrable_sq
  calc ∫⁻ φ, ENNReal.ofReal |φ x| * ENNReal.ofReal |φ y| ∂μ ≤ ∫⁻ φ, ENNReal.ofReal ((φ x ^ 2 + φ y ^ 2) / 2) ∂μ := by
        refine lintegral_mono fun φ => ?_
        rw [← ENNReal.ofReal_mul (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs (φ x), ← sq_abs (φ y)]
        linarith [sq_nonneg (|φ x| - |φ y|)]
    _ = ENNReal.ofReal (∫ φ, (φ x ^ 2 + φ y ^ 2) / 2 ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal ((hx.add hy).div_const 2) (ae_of_all _ fun φ => div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_two)).symm
    _ ≤ ENNReal.ofReal M := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_div, integral_add hx hy]
        linarith [(h x).2, (h y).2]

/-- The second moment of `∑_x |f(x)φ(x)|` over a set `S` of sites. -/
private theorem lintegral_sq_tsum_le (h : ∀ x, MemLp (fun φ : Field => φ x) 2 μ ∧ ∫ φ, φ x ^ 2 ∂μ ≤ M) (f : Field) (S : Set Site) :
    ∫⁻ φ, (∑' x : S, ENNReal.ofReal |f x * φ x|) ^ 2 ∂μ ≤ ENNReal.ofReal M * (∑' x : S, ENNReal.ofReal |f x|) ^ 2 := by
  have h1 (φ : Field) : (∑' x : S, ENNReal.ofReal |f x * φ x|) ^ 2 =
      ∑' x : S, ∑' y : S, ENNReal.ofReal |f x| * ENNReal.ofReal |f y| * (ENNReal.ofReal |φ x| * ENNReal.ofReal |φ y|) := by
    rw [pow_two, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => ?_
    rw [abs_mul, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (abs_nonneg _)]
    ring
  have hm (x y : S) : Measurable fun φ : Field => ENNReal.ofReal |φ x| * ENNReal.ofReal |φ y| := by fun_prop
  simp only [h1]
  rw [lintegral_tsum fun x => (Measurable.tsum fun y => (hm x y).const_mul _).aemeasurable]
  simp only [lintegral_tsum fun y => ((hm _ y).const_mul _).aemeasurable, lintegral_const_mul _ (hm _ _)]
  calc ∑' x : S, ∑' y : S, ENNReal.ofReal |f x| * ENNReal.ofReal |f y| * ∫⁻ φ, ENNReal.ofReal |φ x| * ENNReal.ofReal |φ y| ∂μ
      ≤ ∑' x : S, ∑' y : S, ENNReal.ofReal |f x| * ENNReal.ofReal |f y| * ENNReal.ofReal M :=
        ENNReal.tsum_le_tsum fun x => ENNReal.tsum_le_tsum fun y => mul_le_mul_right (lintegral_pair_le h x y) _
    _ = _ := by
        simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
        rw [pow_two, mul_comm]

end LinearObservables

open Phi44Eps.Proofs.LinearObservables in
/-- **Linear observables with summable weights** (lines 1058, 5457). -/
theorem linearObservables : Phi44Eps.LinearObservables.Stmt := by
  intro μ M f hP h hf
  have hF : ∑' x, ENNReal.ofReal |f x| ≠ ⊤ := hf.tsum_ofReal_ne_top
  have hmS (S : Set Site) : Measurable fun φ : Field => (∑' x : S, ENNReal.ofReal |f x * φ x|) ^ 2 :=
    (Measurable.tsum fun x => by fun_prop).pow_const 2
  -- the series converges absolutely
  have hsum : ∀ᵐ φ ∂μ, Summable fun x => |f x * φ x| := by
    have h1 := lintegral_sq_tsum_le h f Set.univ
    have h2 : ∫⁻ φ, (∑' x : (Set.univ : Set Site), ENNReal.ofReal |f x * φ x|) ^ 2 ∂μ ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ?_)) h1
      rwa [tsum_univ fun x => ENNReal.ofReal |f x|]
    filter_upwards [ae_lt_top (hmS _) h2] with φ hφ
    rw [tsum_univ fun x => ENNReal.ofReal |f x * φ x|] at hφ
    have h3 : ∑' x, ENNReal.ofReal |f x * φ x| ≠ ⊤ := fun h4 => by rw [h4] at hφ; simp at hφ
    exact (ENNReal.summable_toReal h3).congr fun x => ENNReal.toReal_ofReal (abs_nonneg _)
  -- the difference with a finite sum
  have hdiff (s : Finset Site) : ∀ᵐ φ ∂μ, ‖linearSum s f φ - fieldPairing f φ‖ₑ ≤ ∑' x : {x // x ∉ s}, ENNReal.ofReal |f x * φ x| := by
    filter_upwards [hsum] with φ hφ
    have h1 : fieldPairing f φ - linearSum s f φ = ∑' x : {x // x ∉ s}, f x * φ x := by
      rw [fieldPairing, ← hφ.of_abs.sum_add_tsum_subtype_compl s, linearSum, add_sub_cancel_left]
    have h2 : Summable fun x : {x // x ∉ s} => |f x * φ x| := hφ.subtype _
    rw [← enorm_neg, neg_sub, h1, ← ofReal_norm, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) h2]
    exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm h2)
  have hms (s : Finset Site) : Measurable (linearSum s f) := by unfold linearSum; fun_prop
  have hmF : AEStronglyMeasurable (fieldPairing f) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun s => (hms s).aestronglyMeasurable) (hsum.mono fun φ hφ => hφ.of_abs.hasSum)
  have hbound (s : Finset Site) : ∫⁻ φ, ‖linearSum s f φ - fieldPairing f φ‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal M * (∑' x : {x // x ∉ s}, ENNReal.ofReal |f x|) ^ 2 :=
    (lintegral_mono_ae ((hdiff s).mono fun φ hφ => pow_le_pow_left₀ zero_le hφ 2)).trans (lintegral_sq_tsum_le h f {x | x ∉ s})
  have hlim : Tendsto (fun s : Finset Site => ENNReal.ofReal M * (∑' x : {x // x ∉ s}, ENNReal.ofReal |f x|) ^ 2) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) ((ENNReal.continuous_pow 2).tendsto 0 |>.comp
      (ENNReal.tendsto_tsum_compl_atTop_zero hF)) (Or.inr ENNReal.ofReal_ne_top)
    simpa only [Function.comp_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] using h1
  refine ⟨hsum, ?_, ?_⟩
  · rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hmF]
    have h1 := hbound ∅
    have h2 : ENNReal.ofReal M * (∑' x : {x // x ∉ (∅ : Finset Site)}, ENNReal.ofReal |f x|) ^ 2 < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top (lt_top_iff_ne_top.2 (ne_top_of_le_ne_top hF
        (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective fun x => ENNReal.ofReal |f x|))))
    simpa [linearSum] using h1.trans_lt h2
  · have h1 (s : Finset Site) : ∫ φ, (linearSum s f φ - fieldPairing f φ) ^ 2 ∂μ = (∫⁻ φ, ‖linearSum s f φ - fieldPairing f φ‖ₑ ^ 2 ∂μ).toReal := by
      refine (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun φ => sq_nonneg _) (((hms s).aestronglyMeasurable.sub hmF).pow 2)).trans ?_
      refine congrArg _ (lintegral_congr fun φ => ?_)
      rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]
      rfl
    simp only [h1]
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hbound)
    exact h2

end Phi44Eps.Proofs
