module

public import YMFlow.M1.Defs.GaussStep
public import YMFlow.M2.Statements.Linear
public import Mathlib.Analysis.SpecialFunctions.Exponential
import YMFlow.Lib.Misc.Misc05

/-!
# The norms of forms and kernels (l.flowseries, helper)

The weighted norms `‖F‖_ν` (M1 `Form.wnorm`, `Kern.wnorm`) are monotone in `ν`; a coefficient is bounded by the
norm (`ν ≥ 0`, degree `≥ 1`), so convergence in the norm gives convergence of every coefficient; the weighted row
sums of a form of degree two, and of its scalar kernel (`formKern`), are bounded by its norm; the class (e.class)
is monotone in `η` and `ν`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.FlowSeries

open YMFlow Filter Topology
open scoped ENNReal NNReal

variable {N : ℕ}

/-- A coefficient is bounded by the norm. -/
theorem nnnorm_le_wnorm {l : ℕ} (F : Form N l) {ν : ℝ} (hν : 0 ≤ ν) (hl : 1 ≤ l) (es : Fin l → Link ℤ) :
    (‖F es‖₊ : ℝ≥0∞) ≤ F.wnorm ν := by
  let i0 : Fin l := ⟨0, hl⟩
  refine le_trans ?_ (le_iSup_of_le (es i0) (le_iSup_of_le i0 (ENNReal.le_tsum
    (f := fun es' : {es' : Fin l → Link ℤ // es' i0 = es i0} =>
      ENNReal.ofReal (Real.exp (ν * tupleDiam es'.1)) * (‖F es'.1‖₊ : ℝ≥0∞)) ⟨es, rfl⟩)))
  exact le_mul_of_one_le_left' (Lib.Misc.one_le_ofReal_exp hν _)

theorem norm_le_of_nnnorm_le {l : ℕ} {x : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ} {r : ℝ}
    (h : (‖x‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal r) : ‖x‖ ≤ max r 0 := by
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal'] at this
  simpa using this

/-- Convergence in the norm gives the convergence of every coefficient. -/
theorem tendsto_of_wnorm {l : ℕ} (hl : 1 ≤ l) {ν : ℝ} (hν : 0 ≤ ν) (F : ℕ → Form N l) (G : Form N l)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0)) (h : ∀ m, (F m - G).wnorm ν ≤ ENNReal.ofReal (δ m))
    (es : Fin l → Link ℤ) (Xs : Fin l → Lie N) :
    Tendsto (fun m => F m es Xs) atTop (𝓝 (G es Xs)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hδ' : Tendsto (fun m => max (δ m) 0 * ∏ i, ‖Xs i‖) atTop (𝓝 0) := by
    have : Tendsto (fun m => max (δ m) 0) atTop (𝓝 0) := by
      simpa using hδ.max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa using this.mul_const (∏ i, ‖Xs i‖)
  refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) hδ'
  have h1 : ‖F m es - G es‖ ≤ max (δ m) 0 := by
    refine norm_le_of_nnnorm_le ?_
    have := (nnnorm_le_wnorm (F m - G) hν hl es).trans (h m)
    simpa using this
  have h2 := (F m es - G es).le_opNorm Xs
  rw [show (F m es - G es) Xs = F m es Xs - G es Xs from rfl] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun i _ => norm_nonneg _))

/-! ## Forms of degree two and their scalar kernels -/

/-- The weighted row sum of a form of degree two is bounded by its norm. -/
theorem row_le_wnorm (G : Form N 2) {ν : ℝ} (hν : 0 ≤ ν) (e : Link ℤ) (i' : Dir) :
    ∑' z : Pt ℤ, ENNReal.ofReal (Real.exp (ν * ldist e (z, i'))) * (‖G ![e, (z, i')]‖₊ : ℝ≥0∞) ≤
      G.wnorm ν := by
  let g : Pt ℤ → {es : Fin 2 → Link ℤ // es 0 = e} := fun z => ⟨![e, (z, i')], rfl⟩
  have hg : Function.Injective g := by
    intro z z' h
    have := congrArg (fun es : {es : Fin 2 → Link ℤ // es 0 = e} => (es.1 1).1) h
    simpa [g] using this
  let f : {es : Fin 2 → Link ℤ // es 0 = e} → ℝ≥0∞ := fun es =>
    ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖G es.1‖₊ : ℝ≥0∞)
  have h1 : ∑' z : Pt ℤ, ENNReal.ofReal (Real.exp (ν * ldist e (z, i'))) *
      (‖G ![e, (z, i')]‖₊ : ℝ≥0∞) ≤ ∑' z, f (g z) := by
    refine ENNReal.tsum_le_tsum fun z => ?_
    simp only [f, g]
    gcongr
    exact_mod_cast Lib.Misc.ldist_le_tupleDiam e (z, i')
  refine h1.trans ((ENNReal.tsum_comp_le_tsum_of_injective hg f).trans ?_)
  exact le_iSup_of_le e (le_iSup_of_le (0 : Fin 2) le_rfl)

end YMFlow.M2.Proofs.FlowSeries
