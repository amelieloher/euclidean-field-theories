module

public import YMFlow.M2.Proofs.ScalingAll.P24
public import YMFlow.M2.Proofs.ScalingAll.Pullback
public import YMFlow.M1.Defs.Cstar
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import YMFlow.Lib.Misc.Misc11
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Misc.Misc16
import YMFlow.Lib.Poly.Poly01
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Taylor.Taylor12
import YMFlow.Lib.Torus.Torus06
import YMFlow.Lib.Torus.Torus10

/-!
# From the symbol to the norm: coefficients and interpolation

* A translation invariant kernel with summable rows has coefficients at most `sup_{kbox} |k̂|` (Fourier
  inversion, `integral_tser`).
* The weighted norm `‖G‖_{νθ/2}` is at most `(sup|G|)^{1-θ}‖G‖_ν^θ` times a constant (the `wnorm` version
  of `onorm_interp`).
-/

public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow MeasureTheory

/-- **The coefficients are at most the symbol.** -/
theorem coef_le_sym {k : Kern} (hT : k.TransInv) (hrow : ∀ e, Summable fun e' => |k e e'|) {S : ℝ}
    (hS : ∀ q ∈ kbox, mnorm (k.symbolK q) ≤ S) (f f' : Link ℤ) : |k f f'| ≤ S := by
  have e1 : k f f' = k (0, f.2) (f'.1 - f.1, f'.2) := by
    have := hT (-f.1) f f'
    simp only [add_neg_cancel, ← sub_eq_add_neg] at this
    exact this.symm
  rw [e1]
  set z := f'.1 - f.1
  set c : Pt ℤ → ℂ := fun y => (k (0, f.2) (y, f'.2) : ℂ)
  have hc := summable_row_dir hrow f.2 f'.2
  have h := integral_tser hc (-z)
  rw [neg_neg] at h
  have hb : ‖∫ q in kbox, ewave q (-z) * Lib.Torus.tser c q‖ ≤ S * (2 * Real.pi) ^ 4 := by
    rw [← Lib.Torus.volume_real_kbox]
    refine norm_setIntegral_le_of_norm_le_const Lib.Taylor.volume_kbox_lt_top fun q hq => ?_
    rw [norm_mul, norm_ewave, one_mul, ← Lib.Torus.symbolK_eq_tser]
    exact (Lib.Misc.norm_entry_le_mnorm _ _ _).trans (hS q hq)
  rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hb
  have hp : (0 : ℝ) < (2 * Real.pi) ^ 4 := by positivity
  have : ‖c z‖ ≤ S := by nlinarith
  simpa [c, Complex.norm_real, Real.norm_eq_abs] using this

variable {N : ℕ}

/-- The operator norm of a form `k⟨X,Y⟩` at `(f,f')` is at most `|k(f,f')|`. -/
theorem norm_rep_le {G : Form N 2}
    (hrep : ∀ e e' (X Y : Lie N), G ![e, e'] ![X, Y] = QuadForm.formKern G e e' * inner ℝ X Y)
    (fs : Fin 2 → Link ℤ) : ‖G fs‖ ≤ |QuadForm.formKern G (fs 0) (fs 1)| := by
  refine ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _) fun m => ?_
  rw [Lib.Misc.fin2_eta fs, Lib.Misc.fin2_eta m, hrep, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_mul,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)

/-- The sum of `e^{-a diam}` over a fibre `{es_i = e}` is at most `(4T(a/l))^l`. -/
theorem fiber_exp_le {l : ℕ} {a : ℝ} (ha : 0 < a) (i : Fin l) (e : Link ℤ) :
    ∑' x : {es : Fin l → Link ℤ // es i = e},
      ENNReal.ofReal (Real.exp (-(a * (tupleDiam x.1 : ℝ)))) ≤ (4 * Texp (a / l)) ^ l := by
  have hl : (0 : ℝ) < l := by exact_mod_cast (Fin.pos i)
  set g : (Fin l → Link ℤ) → ℝ≥0∞ := fun es =>
    ∏ s, ENNReal.ofReal (Real.exp (-((a / l) * (pdist (es s).1 e.1 : ℝ))))
  have h1 : ∀ x : {es : Fin l → Link ℤ // es i = e},
      ENNReal.ofReal (Real.exp (-(a * (tupleDiam x.1 : ℝ)))) ≤ g x.1 := by
    rintro ⟨es, hes⟩
    simp only [g]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h2 : ∀ s, (pdist (es s).1 e.1 : ℝ) ≤ (tupleDiam es : ℝ) := fun s => by
      have := Lib.Misc.ldist_le_diam es s i
      rw [ldist, hes] at this
      exact_mod_cast this
    have h3 : ∑ s, (pdist (es s).1 e.1 : ℝ) ≤ l * (tupleDiam es : ℝ) := by
      calc ∑ s, (pdist (es s).1 e.1 : ℝ) ≤ ∑ _s : Fin l, (tupleDiam es : ℝ) :=
            Finset.sum_le_sum fun s _ => h2 s
        _ = l * (tupleDiam es : ℝ) := by simp
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_le_neg_iff]
    calc a * (tupleDiam es : ℝ) = (a / l) * (l * (tupleDiam es : ℝ)) := by field_simp
      _ ≥ (a / l) * ∑ s, (pdist (es s).1 e.1 : ℝ) := mul_le_mul_of_nonneg_left h3 (by positivity)
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective g).trans (le_of_eq ?_)
  simp only [g]
  refine (Lib.Series.tsum_pi_prod (β := Link ℤ) l
    (fun _ f => ENNReal.ofReal (Real.exp (-((a / l) * (pdist f.1 e.1 : ℝ)))))).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Lib.Series.tsum_link_eq (fun x => ENNReal.ofReal (Real.exp (-((a / l) * (pdist x e.1 : ℝ)))))]
  rw [tsum_pt_translate' e.1 (a / l)]

/-- **Interpolation** for the weighted norm. -/
theorem wnorm_interp {l : ℕ} (G : Form N l) {ν θ s0 S0 : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hS0 : 0 ≤ S0) (hG : ∀ fs, ‖G fs‖ ≤ s0) (hGw : G.wnorm ν ≤ ENNReal.ofReal S0) {T : ℝ≥0∞}
    (hT : ∀ e i, ∑' x : {es : Fin l → Link ℤ // es i = e},
      ENNReal.ofReal (Real.exp (-((ν * θ / 2) * (tupleDiam x.1 : ℝ)))) ≤ T) :
    G.wnorm (ν * θ / 2) ≤ ENNReal.ofReal (s0 ^ (1 - θ) * S0 ^ θ) * T := by
  unfold Form.wnorm
  refine iSup_le fun e => iSup_le fun i => ?_
  refine le_trans ?_ (mul_le_mul_right (hT e i) _)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have hterm : ENNReal.ofReal (Real.exp (ν * (tupleDiam x.1 : ℝ))) * (‖G x.1‖₊ : ℝ≥0∞) ≤
      ENNReal.ofReal S0 := by
    refine le_trans ?_ hGw
    unfold Form.wnorm
    refine le_trans ?_ (le_iSup₂ (f := fun (e : Link ℤ) (i : Fin l) =>
      ∑' es : {es : Fin l → Link ℤ // es i = e},
        ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖G es.1‖₊ : ℝ≥0∞)) e i)
    exact ENNReal.le_tsum (f := fun es : {es : Fin l → Link ℤ // es i = e} =>
      ENNReal.ofReal (Real.exp (ν * (tupleDiam es.1 : ℝ))) * (‖G es.1‖₊ : ℝ≥0∞)) x
  have hS : Real.exp (ν * (tupleDiam x.1 : ℝ)) * ‖G x.1‖ ≤ S0 := by
    rw [← Lib.Series.coe_nnnorm_real' (G x.1), ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hterm
    exact (ENNReal.ofReal_le_ofReal_iff hS0).1 hterm
  have hs0 : 0 ≤ s0 := (ContinuousMultilinearMap.opNorm_nonneg (G x.1)).trans (hG x.1)
  rw [← Lib.Series.coe_nnnorm_real' (G x.1), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (Lib.Poly.interp_real (by positivity) hθ0 hθ1 (hG x.1) hS)

end YMFlow.M2.Proofs.ScalingAll
