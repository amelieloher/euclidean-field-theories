module

public import YMFlow.M2.Proofs.ScalingAll.ExpSums
public import YMFlow.M2.Statements.Linear
import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Resolvent.Resolvent02
import YMFlow.Lib.Series.Series01

/-!
# l.scaling: pulled back forms, absolute convergence and norms

`AbsConv J F` for a bounded kernel with summable columns and a form whose fibres are summable;
`|Πa - Πb| ≤ Σ_s Π_t c_{s,t}` (telescoping); the norms `‖J^*F‖_ν` and `‖J^*F - J'^*F‖_ν` for kernels with the
decay `|K(e,f)| ≤ C e^{-cρ(e,f)}`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

attribute [local instance] Lib.Resolvent.normSMulCML

theorem summable_of_tsum_ofReal_ne_top {α : Type} (g : α → ℝ) (hg : ∀ a, 0 ≤ g a)
    (h : ∑' a, ENNReal.ofReal (g a) ≠ ⊤) : Summable g :=
  (ENNReal.summable_toReal h).congr fun a => ENNReal.toReal_ofReal (hg a)

theorem nnnorm_smul_form {N l : ℕ} (c : ℝ) (G : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) :
    (‖c • G‖₊ : ℝ≥0∞) = ENNReal.ofReal |c| * ‖G‖₊ := by
  rw [nnnorm_smul, ENNReal.coe_mul, Lib.Misc.enorm_eq]

theorem prod_ofReal_abs {l : ℕ} (a : Fin l → ℝ) :
    ∏ t, ENNReal.ofReal |a t| = ENNReal.ofReal |∏ t, a t| := by
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _), Finset.abs_prod]

/-- Absolute convergence of the coefficients of `J^*F`. -/
theorem absConv_of {N l : ℕ} (J : Kern) (F : Form N l) (i : Fin l) (M W : ℝ≥0∞)
    (hM : ∀ e f, ENNReal.ofReal |J e f| ≤ M) (hMt : M ≠ ⊤)
    (hcol : ∀ f, ∑' e, ENNReal.ofReal |J e f| ≠ ⊤)
    (hW : ∀ e, ∑' x : {es : Fin l → Link ℤ // es i = e}, (‖F x.1‖₊ : ℝ≥0∞) ≤ W) (hWt : W ≠ ⊤) :
    YMFlow.M2.ScalingAll.AbsConv J F := by
  intro fs
  refine summable_of_tsum_ofReal_ne_top _ (fun _ => by positivity) ?_
  have h1 : ∀ es : Fin l → Link ℤ, ENNReal.ofReal ‖(∏ s, J (es s) (fs s)) • F es‖ ≤
      M ^ (Finset.univ.erase i).card * (ENNReal.ofReal |J (es i) (fs i)| * ‖F es‖₊) := by
    intro es
    rw [norm_smul, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _), Lib.Series.coe_nnnorm_real',
      ← prod_ofReal_abs, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    calc ENNReal.ofReal |J (es i) (fs i)| * (∏ t ∈ Finset.univ.erase i, ENNReal.ofReal |J (es t) (fs t)|) *
          ‖F es‖₊
        ≤ ENNReal.ofReal |J (es i) (fs i)| * (∏ t ∈ Finset.univ.erase i, M) * ‖F es‖₊ := by
          gcongr with t ht; exact hM _ _
      _ = _ := by rw [Finset.prod_const]; ring
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
  rw [ENNReal.tsum_mul_left, tsum_fiber i]
  refine ENNReal.mul_ne_top (ENNReal.pow_ne_top hMt) (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (hcol (fs i)) hWt) ?_)
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun e => ?_
  calc ∑' x : {es : Fin l → Link ℤ // es i = e}, ENNReal.ofReal |J (x.1 i) (fs i)| * ‖F x.1‖₊
      = ∑' x : {es : Fin l → Link ℤ // es i = e}, ENNReal.ofReal |J e (fs i)| * ‖F x.1‖₊ :=
        tsum_congr fun x => by rw [x.2]
    _ ≤ ENNReal.ofReal |J e (fs i)| * W := by
        rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right (hW e) _

/-- Telescoping: `|Π_S a - Π_S b| ≤ Σ_{s∈S} Π_{t∈S} c_{s,t}`, `c_{s,s} = |a_s - b_s|`, else `max |a_t| |b_t|`. -/
theorem prod_sub_le {ι : Type} [DecidableEq ι] (S : Finset ι) (a b : ι → ℝ) :
    |∏ t ∈ S, a t - ∏ t ∈ S, b t| ≤
      ∑ s ∈ S, ∏ t ∈ S, (if t = s then |a t - b t| else max |a t| |b t|) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx, Finset.prod_insert hx]
    have e1 : a x * ∏ t ∈ S, a t - b x * ∏ t ∈ S, b t =
        a x * (∏ t ∈ S, a t - ∏ t ∈ S, b t) + (a x - b x) * ∏ t ∈ S, b t := by ring
    rw [e1]
    have hS : ∀ s ∈ S, ∏ t ∈ insert x S, (if t = s then |a t - b t| else max |a t| |b t|) =
        max |a x| |b x| * ∏ t ∈ S, (if t = s then |a t - b t| else max |a t| |b t|) := by
      intro s hs
      rw [Finset.prod_insert hx, if_neg (fun h : x = s => hx (h ▸ hs))]
    rw [Finset.sum_congr rfl hS, ← Finset.mul_sum, if_pos rfl]
    have hx2 : ∏ t ∈ S, (if t = x then |a t - b t| else max |a t| |b t|) =
        ∏ t ∈ S, max |a t| |b t| :=
      Finset.prod_congr rfl fun t ht => if_neg (fun h : t = x => hx (h ▸ ht))
    rw [hx2]
    have hb : |∏ t ∈ S, b t| ≤ ∏ t ∈ S, max |a t| |b t| := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun t _ => le_max_right _ _
    have h0 : 0 ≤ ∑ s ∈ S, ∏ t ∈ S, (if t = s then |a t - b t| else max |a t| |b t|) :=
      Finset.sum_nonneg fun s _ => Finset.prod_nonneg fun t _ => by split_ifs <;> positivity
    calc |a x * (∏ t ∈ S, a t - ∏ t ∈ S, b t) + (a x - b x) * ∏ t ∈ S, b t|
        ≤ |a x| * |∏ t ∈ S, a t - ∏ t ∈ S, b t| + |a x - b x| * |∏ t ∈ S, b t| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ max |a x| |b x| * ∑ s ∈ S, ∏ t ∈ S, (if t = s then |a t - b t| else max |a t| |b t|) +
          |a x - b x| * ∏ t ∈ S, max |a t| |b t| := by
          gcongr
          · exact le_max_left _ _
      _ = _ := by ring

/-- The weighted sums of a kernel with the decay `|K(e,f)| ≤ C e^{-cρ(e,f)}`, `ν ≤ c/2`. -/
theorem wk_row_le (L : ℕ) (hL : 1 ≤ L) {ν c C : ℝ} (hν : ν ≤ c / 2) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (K : Kern) (hK : ∀ e f, |K e f| ≤ C * Real.exp (-(c * rho L e f))) (e : Link ℤ) :
    ∑' f, wk L ν K e f ≤
      ENNReal.ofReal C * (ENNReal.ofReal (Real.exp (c / 2)) * (4 * ((L ^ 4 : ℝ≥0∞) * Texp (c / 2)))) := by
  have h1 : ∀ f, wk L ν K e f ≤ ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(c / 2 * rho L e f))) := by
    intro f
    rw [← ENNReal.ofReal_mul hC]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr := rho_nonneg L e f
    calc |K e f| * Real.exp (ν * rho L e f) ≤ C * Real.exp (-(c * rho L e f)) * Real.exp (c / 2 * rho L e f) :=
          mul_le_mul (hK e f) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by positivity)
      _ = C * Real.exp (-(c / 2 * rho L e f)) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul_right ((row_sum_le L hL (by positivity) e).trans ?_) _
  refine mul_le_mul_right (mul_le_mul_right ?_ _) _
  calc Texp (c / 2) = 1 * Texp (c / 2) := (one_mul _).symm
    _ ≤ (L ^ 4 : ℝ≥0∞) * Texp (c / 2) := by
        refine mul_le_mul_left ?_ _
        exact one_le_pow₀ (by exact_mod_cast hL)

theorem wk_col_le (L : ℕ) (hL : 1 ≤ L) {ν c C : ℝ} (hν : ν ≤ c / 2) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (K : Kern) (hK : ∀ e f, |K e f| ≤ C * Real.exp (-(c * rho L e f))) (f : Link ℤ) :
    ∑' e, wk L ν K e f ≤
      ENNReal.ofReal C * (ENNReal.ofReal (Real.exp (c / 2)) * (4 * ((L ^ 4 : ℝ≥0∞) * Texp (c / 2)))) := by
  have h1 : ∀ e, wk L ν K e f ≤ ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(c / 2 * rho L e f))) := by
    intro e
    rw [← ENNReal.ofReal_mul hC]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr := rho_nonneg L e f
    calc |K e f| * Real.exp (ν * rho L e f) ≤ C * Real.exp (-(c * rho L e f)) * Real.exp (c / 2 * rho L e f) :=
          mul_le_mul (hK e f) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by positivity)
      _ = C * Real.exp (-(c / 2 * rho L e f)) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right (col_sum_le L hL (by positivity) f) _

/-- The norm is monotone in the rate. -/
theorem wnorm_mono {N l : ℕ} (F : Form N l) {ν ν' : ℝ} (h : ν' ≤ ν) : F.wnorm ν' ≤ F.wnorm ν := by
  unfold Form.wnorm
  refine iSup_mono fun e => iSup_mono fun i => ENNReal.tsum_le_tsum fun es => ?_
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

/-- The coefficients of `J^*F` as an absolutely convergent series: the norm is at most the sum of norms. -/
theorem nnnorm_pull_le {N l : ℕ} (J : Kern) (F : Form N l) (fs : Fin l → Link ℤ) :
    (‖formPullK J F fs‖₊ : ℝ≥0∞) ≤
      ∑' es : Fin l → Link ℤ, (∏ t, ENNReal.ofReal |J (es t) (fs t)|) * ‖F es‖₊ := by
  refine (Lib.Resolvent.nnnorm_tsum_le (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) _).trans
    (le_of_eq (tsum_congr fun es => ?_))
  rw [nnnorm_smul_form, prod_ofReal_abs]

/-- `‖J^*F‖_ν ≤ B^l ‖F‖_ν` for a kernel with the decay `C e^{-cρ}` at the scale `L`, `ν ≤ c/2`. -/
theorem wnorm_pull_le {N l : ℕ} (L : ℕ) (hL : 1 ≤ L) {ν c C : ℝ} (hν0 : 0 ≤ ν) (hν : ν ≤ c / 2)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (J : Kern) (hK : ∀ e f, |J e f| ≤ C * Real.exp (-(c * rho L e f)))
    (F : Form N l) :
    (formPullK J F).wnorm ν ≤
      (ENNReal.ofReal C * (ENNReal.ofReal (Real.exp (c / 2)) * (4 * ((L ^ 4 : ℝ≥0∞) * Texp (c / 2))))) ^ l *
        F.wnorm ν := by
  have := wnorm_le_of_major L hL hν0 ({()} : Finset Unit) (fun _ _ => J)
    (fun _ _ => ENNReal.ofReal C * (ENNReal.ofReal (Real.exp (c / 2)) * (4 * ((L ^ 4 : ℝ≥0∞) * Texp (c / 2)))))
    (fun _ _ e => wk_row_le L hL hν hc hC J hK e) (fun _ _ f => wk_col_le L hL hν hc hC J hK f) F
    (formPullK J F) (fun fs => by simpa using nnnorm_pull_le J F fs)
  simpa using this

end YMFlow.M2.Proofs.ScalingAll
