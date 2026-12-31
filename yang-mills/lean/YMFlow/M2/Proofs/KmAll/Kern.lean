module

public import YMFlow.M2.Proofs.KmAll.Holo
public import YMFlow.M2.Proofs.KmAll.Pre
public import YMFlow.M2.Statements.Linear
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.XU1

/-!
# KmAll: kernels — monotonicity of the class, the weighted norm, and the assembly of `Body`

`wnorm` is monotone in the rate and lower semicontinuous under pointwise convergence (its finite
partial sums converge); the class (e.class) is monotone in `η` and `ν`; a kernel with the decay
`A e^{-3μ|e-e'|}` has summable rows. `body_of` assembles `KmAll.Body` from its clauses, the analytic
extension coming from the decay with the rate `8ν` (`analytic_ext`) and the domain clauses from the
Loewner bounds of the symbol (`tinv_of_bounds`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.KmAll

open YMFlow Matrix Filter Topology
open scoped ENNReal NNReal ComplexOrder MatrixOrder

/-! ## The weighted norm -/

theorem finsum_col_le (Y : Kern) (ν : ℝ) (e : Link ℤ) (s : Finset (Link ℤ)) :
    ENNReal.ofReal (∑ e' ∈ s, Real.exp (ν * ldist e' e) * |Y e' e|) ≤ Y.wnorm ν := by
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  simp only [ENNReal.ofReal_mul (Real.exp_pos _).le, ← Lib.Misc.enorm_eq]
  refine (ENNReal.sum_le_tsum s).trans ?_
  unfold Kern.wnorm
  exact (le_max_right _ _).trans (le_iSup (fun e => max
    (∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖Y e e'‖₊ : ℝ≥0∞))
    (∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist e' e)) * (‖Y e' e‖₊ : ℝ≥0∞))) e)

/-- A coefficient is at most the norm (`ν ≥ 0`). -/
theorem abs_le_of_wnorm {Y : Kern} {ν B : ℝ} (hν : 0 ≤ ν) (hB : 0 ≤ B)
    (h : Y.wnorm ν ≤ ENNReal.ofReal B) (e e' : Link ℤ) : |Y e e'| ≤ B := by
  have h1 := (Lib.Torus.finsum_row_le Y ν e {e'}).trans h
  rw [Finset.sum_singleton, ENNReal.ofReal_le_ofReal_iff hB] at h1
  have h2 : 1 ≤ Real.exp (ν * ldist e e') := Real.one_le_exp (by positivity)
  nlinarith [abs_nonneg (Y e e')]

/-- **Lower semicontinuity of the norm** under pointwise convergence. -/
theorem wnorm_le_of_tendsto {F : ℕ → Kern} {Y : Kern} {ν B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ e e', Tendsto (fun n => F n e e') atTop (𝓝 (Y e e')))
    (hb : ∀ n, (F n).wnorm ν ≤ ENNReal.ofReal B) : Y.wnorm ν ≤ ENNReal.ofReal B := by
  have key : ∀ (w : Link ℤ → ℝ) (g : ℕ → Link ℤ → ℝ) (y : Link ℤ → ℝ) (s : Finset (Link ℤ)),
      (∀ e', 0 ≤ w e') → (∀ e', Tendsto (fun n => g n e') atTop (𝓝 (y e'))) →
      (∀ n, ∑ e' ∈ s, w e' * |g n e'| ≤ B) →
      ∑ e' ∈ s, ENNReal.ofReal (w e') * (‖y e'‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal B := by
    intro w g y s hw hg hn
    have ht : Tendsto (fun n => ∑ e' ∈ s, w e' * |g n e'|) atTop
        (𝓝 (∑ e' ∈ s, w e' * |y e'|)) :=
      tendsto_finsetSum _ fun e' _ => ((hg e').abs).const_mul _
    have e1 : ∑ e' ∈ s, ENNReal.ofReal (w e') * (‖y e'‖₊ : ℝ≥0∞) =
        ENNReal.ofReal (∑ e' ∈ s, w e' * |y e'|) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun e' _ => mul_nonneg (hw e') (abs_nonneg _)]
      exact Finset.sum_congr rfl fun e' _ => by rw [Lib.Misc.enorm_eq, ENNReal.ofReal_mul (hw e')]
    rw [e1]
    exact ENNReal.ofReal_le_ofReal (le_of_tendsto' ht hn)
  unfold Kern.wnorm
  refine iSup_le fun e => max_le ?_ ?_
  · rw [ENNReal.tsum_eq_iSup_sum]
    exact iSup_le fun s => key (fun e' => Real.exp (ν * ldist e e')) (fun n e' => F n e e')
      (fun e' => Y e e') s (fun _ => (Real.exp_pos _).le) (fun e' => hF e e')
      (fun n => (ENNReal.ofReal_le_ofReal_iff hB).1 ((Lib.Torus.finsum_row_le (F n) ν e s).trans (hb n)))
  · rw [ENNReal.tsum_eq_iSup_sum]
    exact iSup_le fun s => key (fun e' => Real.exp (ν * ldist e' e)) (fun n e' => F n e' e)
      (fun e' => Y e' e) s (fun _ => (Real.exp_pos _).le) (fun e' => hF e' e)
      (fun n => (ENNReal.ofReal_le_ofReal_iff hB).1 ((finsum_col_le (F n) ν e s).trans (hb n)))

/-! ## The class -/

/-! ## Decay -/

/-- `|Y(e,e')| ≤ A e^{-3μ|e-e'|}`. -/
def Decay (Y : Kern) (A μ : ℝ) : Prop :=
  ∀ e e' : Link ℤ, |Y e e'| ≤ A * Real.exp (-(3 * μ * (ldist e e' : ℝ)))

theorem Decay.nonneg {Y : Kern} {A μ : ℝ} (h : Decay Y A μ) : 0 ≤ A :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h (0, 0) (0, 0))) (Real.exp_pos _)

theorem Decay.rowDecay {Y : Kern} {A μ : ℝ} (h : Decay Y A μ) : RowDecay Y A μ :=
  fun i i' z => h (0, i) (z, i')

theorem Decay.mono {Y : Kern} {A A' μ μ' : ℝ} (h : Decay Y A μ) (hA : A ≤ A') (hμ : μ' ≤ μ) :
    Decay Y A' μ' := fun e e' => by
  refine (h e e').trans ?_
  have hA0 := h.nonneg
  have hd : (0 : ℝ) ≤ ldist e e' := Nat.cast_nonneg _
  refine mul_le_mul hA (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (hA0.trans hA)
  nlinarith

theorem Decay.wnorm_ne_top {Y : Kern} {A μ : ℝ} (h : Decay Y A μ) (hμ : 0 < μ) :
    Y.wnorm 0 ≠ ⊤ := by
  have h1 := Lib.Series.wnorm_le_of_decay hμ h.nonneg h
  refine ne_top_of_le_ne_top ?_ ((Lib.OneStep.wnorm_mono hμ.le).trans h1)
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (Lib.Series.sgeo_lt_top hμ).ne))

theorem Decay.summable_row {Y : Kern} {A μ : ℝ} (h : Decay Y A μ) (hμ : 0 < μ) (e : Link ℤ) :
    Summable fun e' => |Y e e'| :=
  Lib.Torus.row_summable (h.wnorm_ne_top hμ) e

theorem Decay.summable_z {Y : Kern} {A μ : ℝ} (h : Decay Y A μ) (hμ : 0 < μ) (i i' : Dir) :
    Summable fun z : Pt ℤ => |Y (0, i) (z, i')| :=
  Lib.Torus.symb_summable (h.wnorm_ne_top hμ) i i'

theorem realK_mem_strip {ν : ℝ} (hν : 0 < ν) (k : Dir → ℝ) : realK k ∈ stripS (4 * ν) :=
  fun α => by simp [realK]; linarith

theorem Decay.mnorm_symbol_le {Y : Kern} {A μ : ℝ} (h : Decay Y A μ) (hμ : 0 < μ) (k : Dir → ℝ) :
    mnorm (Y.symbolK k) ≤ A * geoT μ := by
  rw [← khol_real]
  exact norm_khol_le h.rowDecay hμ (le_of_eq (by ring)) h.nonneg
    (realK_mem_strip (by linarith : 0 < μ / 8) k)

/-! ## The assembly of `Body` -/

/-- The domain clauses from the Loewner bounds of the symbol. -/
theorem domain_of_sym {c C : ℝ} {Kk : Kern} (hc : 0 < c)
    (hsym : ∀ k : Dir → ℝ, k ≠ 0 → (c : ℂ) • symbolK0 k ≤ Kk.symbolK k ∧
      Kk.symbolK k ≤ (C : ℂ) • symbolK0 k) :
    ∀ k ∈ kbox, k ≠ 0 →
      Kk.transInv k *ᵥ hvec k = 0 ∧ Kk.transInv k * Kk.symbolK k = piK k ∧
        Kk.symbolK k * Kk.transInv k = piK k := fun k hk hk0 =>
  tinv_of_bounds (Lib.Misc.hvec_ne_zero hk hk0) hc (hsym k hk0).1 (hsym k hk0).2

theorem body_of {c ν C A : ℝ} {Kk : Kern} {G : (Dir → ℝ) → Matrix Dir Dir ℂ} (hc : 0 < c)
    (hν : 0 < ν)
    (hi : ∀ k : Dir → ℝ, hsq k ≠ 0 →
      Kk.transInv k = piK k * G k * piK k ∧
      (c : ℂ) • (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ G k ∧
      G k ≤ (C : ℂ) • (((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ∧
      mnorm (G k - ((hsq k : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) ≤ C)
    (hcl : InClass c ν Kk) (hdec : Decay Kk A (8 * ν)) (hAC : A ≤ C)
    (hC1 : Real.exp (4 * ν) * (A * geoT (8 * ν)) ≤ C) (hC2 : A * geoT (8 * ν) ≤ C)
    (hsym : ∀ k : Dir → ℝ, (c : ℂ) • symbolK0 k ≤ Kk.symbolK k ∧
      Kk.symbolK k ≤ (C : ℂ) • symbolK0 k ∧ mnorm (Kk.symbolK k - symbolK0 k) ≤ C * kEuc k ^ 4)
    (hS : Kk.SymInv) (hM : Kk.HasMaxwell 1)
    (hint : ∀ i i' : Dir, MeasureTheory.IntegrableOn (fun k => Kk.transInv k i i') kbox) :
    M2.KmAll.Body c ν C Kk G := by
  have hμ : 0 < 8 * ν := by linarith
  obtain ⟨Kc, Kh, h1, h2, h3, h4, h5⟩ := analytic_ext hdec.rowDecay hμ hν le_rfl hdec.nonneg
  refine ⟨hi, hcl, hdec.mono hAC (by linarith), hsym, ⟨Kc, Kh, h1, h2, fun k hk =>
    ⟨(h3 k hk).1.trans hC1, (h3 k hk).2.trans hC2⟩, h4, h5⟩, hS, hM,
    fun e => (hdec.summable_row hμ e).of_abs, hint,
    domain_of_sym hc fun k _ => ⟨(hsym k).1, (hsym k).2.1⟩⟩

end YMFlow.M2.Proofs.KmAll
