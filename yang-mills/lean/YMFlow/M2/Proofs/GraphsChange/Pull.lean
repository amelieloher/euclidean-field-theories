module

public import YMFlow.M1.Defs.Forms

/-!
# GraphsChange: the series of `J^*F` converges absolutely

If every column of `J` is in `ℓ^l` and `F` has a finite norm, then `Σ_es |∏_s J(es_s, f_s)| ‖F es‖ < ∞`:
`∏_s a_s ≤ Σ_s a_s^l` and the sum over the tuples with `es_s = e` fixed is at most `‖F‖_ν`.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.GraphsChange

open YMFlow

variable {N : ℕ}

/-- `∏_s a_s ≤ Σ_s a_s^l` for `l ≥ 1` nonnegative numbers. -/
theorem prod_le_sum_pow {l : ℕ} (hl : 1 ≤ l) (a : Fin l → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∏ i, a i ≤ ∑ i, a i ^ l := by
  haveI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  calc ∏ i, a i ≤ ∏ _i : Fin l, a i₀ :=
        Finset.prod_le_prod (fun i _ => ha i) (fun i _ => hi₀ i (Finset.mem_univ _))
    _ = a i₀ ^ l := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∑ i, a i ^ l :=
        Finset.single_le_sum (f := fun i => a i ^ l) (fun i _ => pow_nonneg (ha i) l) (Finset.mem_univ i₀)

/-- The sum over the tuples with one link fixed is at most the norm. -/
theorem fiber_le_wnorm {l : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (F : Form N l) (i : Fin l) (e : Link ℤ) :
    ∑' es : {es : Fin l → Link ℤ // es i = e}, (‖F es.1‖₊ : ℝ≥0∞) ≤ F.wnorm ν := by
  refine le_trans (ENNReal.tsum_le_tsum fun es => ?_) (le_iSup₂ (f := fun e i => ∑' es : {es : Fin l → Link ℤ //
    es i = e}, ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖F es.1‖₊ : ℝ≥0∞)) e i)
  refine le_mul_of_one_le_left zero_le ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hν (Nat.cast_nonneg _)))

/-- One slot weighted by a summable function of its link. -/
theorem summable_fiber {l : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (F : Form N l) (hF : F.wnorm ν ≠ ⊤) (i : Fin l)
    (a : Link ℤ → ℝ) (ha : ∀ e, 0 ≤ a e) (hs : Summable a) :
    Summable fun es : Fin l → Link ℤ => a (es i) * ‖F es‖ := by
  have hfin : ∑' es : Fin l → Link ℤ, ENNReal.ofReal (a (es i)) * (‖F es‖₊ : ℝ≥0∞) ≠ ⊤ := by
    rw [← ENNReal.tsum_fiberwise _ (fun es : Fin l → Link ℤ => es i)]
    have h1 : ∀ e : Link ℤ, ∑' es : (fun es : Fin l → Link ℤ => es i) ⁻¹' {e},
        ENNReal.ofReal (a (es.1 i)) * (‖F es.1‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (a e) * F.wnorm ν := by
      intro e
      have h2 : ∀ es : (fun es : Fin l → Link ℤ => es i) ⁻¹' {e},
          ENNReal.ofReal (a (es.1 i)) * (‖F es.1‖₊ : ℝ≥0∞) = ENNReal.ofReal (a e) * (‖F es.1‖₊ : ℝ≥0∞) :=
        fun es => by rw [show es.1 i = e from es.2]
      rw [tsum_congr h2, ENNReal.tsum_mul_left]
      gcongr
      exact fiber_le_wnorm hν F i e
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg ha hs]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF
  refine (ENNReal.summable_toReal hfin).congr fun es => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (ha _), ENNReal.coe_toReal, coe_nnnorm]

/-- **The series of `J^*F` converges absolutely** when the columns of `J` are in `ℓ^l`. -/
theorem summable_pull {l : ℕ} (hl : 1 ≤ l) {ν : ℝ} (hν : 0 ≤ ν) (J : Kern)
    (hJ : ∀ f, Summable fun e => |J e f| ^ l) (F : Form N l) (hF : F.wnorm ν ≠ ⊤) (fs : Fin l → Link ℤ) :
    Summable fun es : Fin l → Link ℤ => ‖(∏ s, J (es s) (fs s)) • F es‖ := by
  refine Summable.of_nonneg_of_le
    (fun _ => norm_nonneg (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) _) (fun es => ?_)
    (summable_sum (s := Finset.univ) fun i _ =>
      summable_fiber hν F hF i (fun e => |J e (fs i)| ^ l) (fun e => pow_nonneg (abs_nonneg _) _) (hJ (fs i)))
  refine (norm_smul_le (α := ℝ) (β := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) _ _).trans ?_
  rw [Real.norm_eq_abs, Finset.abs_prod, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (prod_le_sum_pow hl _ fun _ => abs_nonneg _)
    (norm_nonneg (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) _)

end YMFlow.M2.Proofs.GraphsChange
