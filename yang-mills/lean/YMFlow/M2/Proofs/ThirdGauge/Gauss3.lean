module

public import YMFlow.M2.Proofs.ThirdGauge.Step
import YMFlow.Lib.Gaussian.Gaussian06
import YMFlow.Lib.Haar.Haar02
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Taylor.Taylor16
public import YMFlow.Lib.Taylor.Taylor24

/-!
# x.thirdgauge: one Gaussian step of the telescoping (10:278-281)

For a field `Y` and the columns `a'_s` of `J_{L+1,n-k-1}`, the expectation over `Z_L` of the pairing of
`D³𝓡_L(J_LY + Z_L)` with the columns `a_s = J_L a'_s` of `J_{L,n-k}` is the pairing of
`E[D³𝓡_L(J_L Y + Z_L)]` pulled back by `J_L` (`gaussDeriv` with `Γ_L`, `J_L`) with `a'_s`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdGauge

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- `|Σ_g K(f,g) a(g)| ≤ (Σ_g |K(f,g)|) sup|a|`, termwise summable. -/
theorem summable_row_mul {K : Kern} {SR W : ℝ≥0∞} (hSR : SR ≠ ⊤) (hW : W ≠ ⊤)
    (hrow : ∀ f, ∑' g, ENNReal.ofReal |K f g| ≤ SR) {a : Link ℤ → ℝ}
    (ha : ∑' g, ENNReal.ofReal |a g| ≤ W) (f : Link ℤ) : Summable fun g => ‖K f g * a g‖ := by
  refine Summable.of_enorm ?_
  · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hSR hW) ?_
    calc ∑' g, ‖‖K f g * a g‖‖ₑ = ∑' g, ENNReal.ofReal |K f g| * ENNReal.ofReal |a g| :=
          tsum_congr fun g => by
            rw [enorm_norm, enorm_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
      _ ≤ ∑' g, ENNReal.ofReal |K f g| * W := ENNReal.tsum_le_tsum fun g =>
          mul_le_mul_right ((ENNReal.le_tsum g).trans ha) _
      _ = (∑' g, ENNReal.ofReal |K f g|) * W := ENNReal.tsum_mul_right
      _ ≤ SR * W := mul_le_mul_left (hrow f) _

/-- The columns `a = K a'`: their sums are at most `SC W`. -/
theorem tsum_comp_col_le {K : Kern} {SC W : ℝ≥0∞} (hcol : ∀ g, ∑' f, ENNReal.ofReal |K f g| ≤ SC)
    {a : Link ℤ → ℝ} (ha : ∑' g, ENNReal.ofReal |a g| ≤ W) :
    ∑' f, ENNReal.ofReal |∑' g, K f g * a g| ≤ SC * W := by
  calc ∑' f, ENNReal.ofReal |∑' g, K f g * a g|
      ≤ ∑' f, ∑' g, ENNReal.ofReal |K f g| * ENNReal.ofReal |a g| := ENNReal.tsum_le_tsum fun f => by
        rw [← Real.enorm_eq_ofReal_abs]
        refine enorm_tsum_le_tsum_enorm.trans (le_of_eq (tsum_congr fun g => ?_))
        rw [enorm_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    _ = ∑' g, (∑' f, ENNReal.ofReal |K f g|) * ENNReal.ofReal |a g| := by
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun g => ENNReal.tsum_mul_right
    _ ≤ ∑' g, SC * ENNReal.ofReal |a g| := ENNReal.tsum_le_tsum fun g => mul_le_mul_left (hcol g) _
    _ = SC * ∑' g, ENNReal.ofReal |a g| := ENNReal.tsum_mul_left
    _ ≤ SC * W := mul_le_mul_right ha _

section Gauss

variable {β : ℝ} (R : WeaklyLocal N β) {c C : ℝ} {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀}
  {Z' : Ω₀ → Field ℤ (Lie N)} {Γ : Kern}

/-- The expectation `E[D³𝓡(A + Z)(e')[Ys]]` is bounded by `Π|Ys| Cβ^C`. -/
theorem enorm_integral_deriv_le [IsProbabilityMeasure P]
    (hdec : HasDecayOf R.a β c C) (A : Field ℤ (Lie N)) (e' : Fin 3 → Link ℤ) (Ys : Fin 3 → Lie N) :
    ‖∫ ω, R.deriv (A + Z' ω) e' Ys ∂P‖ₑ ≤ (∏ i, ‖Ys i‖ₑ) * ENNReal.ofReal (C * β ^ C) := by
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc ∫⁻ ω, ‖R.deriv (A + Z' ω) e' Ys‖ₑ ∂P ≤ ∫⁻ _, (∏ i, ‖Ys i‖ₑ) * ENNReal.ofReal (C * β ^ C) ∂P :=
        lintegral_mono fun ω => enorm_tsum_le_tsum_enorm.trans
          (Lib.Taylor.tsum_enorm_dirDeriv_le R hdec (j' := 2) (by norm_num) _ e' Ys)
    _ = _ := by simp

theorem measurable_deriv_add (hZ : IsCentredGaussianField P Z' (scalarCov Γ)) (A : Field ℤ (Lie N))
    (e' : Fin 3 → Link ℤ) (Ys : Fin 3 → Lie N) :
    Measurable fun ω => R.deriv (A + Z' ω) e' Ys :=
  (Lib.Taylor.measurable_deriv R le_rfl e' Ys).comp ((Lib.Haar.measurable_add_field A).comp hZ.1)

/-- `Σ_{(gs,e')} Π_s w_s(gs_s, e'_s) = Π_s Σ_{(g,f)} w_s(g,f)`. -/
theorem tsum_pair_pi (w : Fin 3 → Link ℤ → Link ℤ → ℝ≥0∞) :
    ∑' q : (Fin 3 → Link ℤ) × (Fin 3 → Link ℤ), ∏ s, w s (q.1 s) (q.2 s) =
      ∏ s, ∑' x : Link ℤ × Link ℤ, w s x.1 x.2 := by
  rw [← (Equiv.arrowProdEquivProdArrow (Fin 3) (fun _ => Link ℤ) (fun _ => Link ℤ)).tsum_eq]
  exact Lib.Series.tsum_pi_prod 3 (fun s (x : Link ℤ × Link ℤ) => w s x.1 x.2)

theorem enorm_prod_real {ι : Type} (s : Finset ι) (x : ι → ℝ) :
    ‖∏ i ∈ s, x i‖ₑ = ∏ i ∈ s, ENNReal.ofReal |x i| := by
  rw [Real.enorm_eq_ofReal_abs, Finset.abs_prod, ENNReal.ofReal_prod_of_nonneg fun i _ => abs_nonneg _]

/-- **One Gaussian step**: `E[⟨D³𝓡(JY + Z), (Ja')^{⊗3}⟩] = ⟨E[D³𝓡](pulled back by J) at Y, a'^{⊗3}⟩`, and
the right side converges. -/
theorem integral_qform_eq [IsProbabilityMeasure P] (hZ : IsCentredGaussianField P Z' (scalarCov Γ))
    (hdec : HasDecayOf R.a β c C) {J : Kern} {SC SR W : ℝ≥0∞} (hSC : SC ≠ ⊤) (hSR : SR ≠ ⊤)
    (hW : W ≠ ⊤) (hcol : ∀ g, ∑' f, ENNReal.ofReal |J f g| ≤ SC)
    (hrow : ∀ f, ∑' g, ENNReal.ofReal |J f g| ≤ SR) (a' : Fin 3 → Link ℤ → ℝ)
    (ha' : ∀ s, ∑' g, ENNReal.ofReal |a' s g| ≤ W) (Y : Field ℤ (Lie N)) (Ys : Fin 3 → Lie N) :
    (Summable fun gs : Fin 3 → Link ℤ => (∏ s, a' s (gs s)) * R.gaussDeriv Γ J Y gs Ys) ∧
      ∫ ω, Lib.Taylor.qform R (J.act Y + Z' ω) (fun s f => ∑' g, J f g * a' s g) Ys ∂P =
        ∑' gs, (∏ s, a' s (gs s)) * R.gaussDeriv Γ J Y gs Ys := by
  set A := J.act Y
  set h : (Fin 3 → Link ℤ) → ℝ := fun e' => ∫ ω, R.deriv (A + Z' ω) e' Ys ∂P
  set K0 := (∏ i, ‖Ys i‖ₑ) * ENNReal.ofReal (C * β ^ C)
  have hK0 : K0 ≠ ⊤ := ENNReal.mul_ne_top (Lib.Taylor.prod_enorm_ne_top Ys) ENNReal.ofReal_ne_top
  have hh : ∀ e', ‖h e'‖ₑ ≤ K0 := fun e' => enorm_integral_deriv_le R hdec A e' Ys
  have hgd : ∀ gs, R.gaussDeriv Γ J Y gs Ys = ∑' e', (∏ s, J (e' s) (gs s)) * h e' := by
    intro gs
    rw [Lib.Gaussian.gaussDeriv_eq_pullC R (Lib.Gaussian.gaussDerivSummable_of R hZ hdec hSC hcol Y gs Ys)]
    unfold Lib.OneStep.pullC
    exact tsum_congr fun e' =>
      congrArg _ (Lib.Taylor.gaussDeriv_eq_integral R hZ hdec (j' := 2) (by norm_num) A e' Ys).1
  set F : (Fin 3 → Link ℤ) → (Fin 3 → Link ℤ) → ℝ :=
    fun gs e' => (∏ s, a' s (gs s)) * ((∏ s, J (e' s) (gs s)) * h e')
  have hF : Summable (Function.uncurry F) := by
    refine Summable.of_enorm (ne_top_of_le_ne_top (b := K0 * (W * SC) ^ 3)
      (ENNReal.mul_ne_top hK0 (ENNReal.pow_ne_top (ENNReal.mul_ne_top hW hSC))) ?_)
    have h1 : ∀ q : (Fin 3 → Link ℤ) × (Fin 3 → Link ℤ), ‖Function.uncurry F q‖ₑ ≤
        K0 * ∏ s, (fun s g f => ENNReal.ofReal |a' s g| * ENNReal.ofReal |J f g|) s (q.1 s) (q.2 s) := by
      intro q
      simp only [Function.uncurry, F, enorm_mul, enorm_prod_real]
      rw [Finset.prod_mul_distrib]
      calc (∏ s, ENNReal.ofReal |a' s (q.1 s)|) * ((∏ s, ENNReal.ofReal |J (q.2 s) (q.1 s)|) *
            ‖h q.2‖ₑ) ≤ (∏ s, ENNReal.ofReal |a' s (q.1 s)|) * ((∏ s, ENNReal.ofReal |J (q.2 s) (q.1 s)|) *
            K0) := by gcongr; exact hh _
        _ = _ := by ring
    refine (ENNReal.tsum_le_tsum h1).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine mul_le_mul_right ?_ _
    refine (le_of_eq (tsum_pair_pi (fun s g f => ENNReal.ofReal |a' s g| * ENNReal.ofReal |J f g|))).trans ?_
    refine (Finset.prod_le_prod' (g := fun _ => W * SC) fun s _ => ?_).trans (by simp)
    rw [ENNReal.tsum_prod']
    calc ∑' g, ∑' f, ENNReal.ofReal |a' s g| * ENNReal.ofReal |J f g|
        = ∑' g, ENNReal.ofReal |a' s g| * ∑' f, ENNReal.ofReal |J f g| :=
          tsum_congr fun g => ENNReal.tsum_mul_left
      _ ≤ ∑' g, ENNReal.ofReal |a' s g| * SC := ENNReal.tsum_le_tsum fun g => mul_le_mul_right (hcol g) _
      _ = (∑' g, ENNReal.ofReal |a' s g|) * SC := ENNReal.tsum_mul_right
      _ ≤ W * SC := mul_le_mul_left (ha' s) _
  have hrowsum : ∀ gs, (∏ s, a' s (gs s)) * R.gaussDeriv Γ J Y gs Ys = ∑' e', F gs e' := by
    intro gs
    rw [hgd, ← tsum_mul_left]
  refine ⟨?_, ?_⟩
  · simp_rw [hrowsum]
    exact hF.prod
  · simp_rw [hrowsum]
    rw [← hF.tsum_comm]
    have hinner : ∀ e', ∑' gs, F gs e' = h e' * ∏ s, ∑' g, J (e' s) g * a' s g := by
      intro e'
      have hp := (Lib.Gaussian.tsum_pi_prod_real 3 (fun s g => J (e' s) g * a' s g)
        fun s => summable_row_mul hSR hW hrow (ha' s) (e' s)).2
      rw [← hp, ← tsum_mul_left]
      refine tsum_congr fun gs => ?_
      simp only [F, Finset.prod_mul_distrib]
      ring
    simp_rw [hinner]
    -- the left side
    set a : Fin 3 → Link ℤ → ℝ := fun s f => ∑' g, J f g * a' s g
    have hmeas : ∀ e', Measurable fun ω => (∏ s, a s (e' s)) * R.deriv (A + Z' ω) e' Ys := fun e' =>
      measurable_const.mul (measurable_deriv_add R hZ A e' Ys)
    have hbd : ∀ e', ∫⁻ ω, ‖(∏ s, a s (e' s)) * R.deriv (A + Z' ω) e' Ys‖ₑ ∂P ≤
        (∏ s, ENNReal.ofReal |a s (e' s)|) * K0 := by
      intro e'
      calc ∫⁻ ω, ‖(∏ s, a s (e' s)) * R.deriv (A + Z' ω) e' Ys‖ₑ ∂P
          ≤ ∫⁻ _, (∏ s, ENNReal.ofReal |a s (e' s)|) * K0 ∂P := lintegral_mono fun ω => by
            rw [enorm_mul, enorm_prod_real]
            exact mul_le_mul_right (enorm_tsum_le_tsum_enorm.trans
              (Lib.Taylor.tsum_enorm_dirDeriv_le R hdec (j' := 2) (by norm_num) _ e' Ys)) _
        _ = _ := by simp
    have hfin : ∑' e', ∫⁻ ω, ‖(∏ s, a s (e' s)) * R.deriv (A + Z' ω) e' Ys‖ₑ ∂P ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := (SC * W) ^ 3 * K0)
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.mul_ne_top hSC hW)) hK0)
        ((ENNReal.tsum_le_tsum hbd).trans ?_)
      rw [ENNReal.tsum_mul_right, Lib.Series.tsum_pi_prod 3 (fun s f => ENNReal.ofReal |a s f|)]
      refine mul_le_mul_left ?_ _
      exact (Finset.prod_le_prod' (g := fun _ => SC * W) fun s _ => tsum_comp_col_le hcol (ha' s)).trans
        (by simp)
    unfold Lib.Taylor.qform
    rw [integral_tsum (fun e' => (hmeas e').aestronglyMeasurable) hfin]
    refine tsum_congr fun e' => ?_
    rw [integral_const_mul, mul_comm]

end Gauss

end YMFlow.M2.Proofs.ThirdGauge
