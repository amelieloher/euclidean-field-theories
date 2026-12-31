module

public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Defs.Fourier
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import YMFlow.M1.Defs.Aliases
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Matrix.IsDiag
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Resolvent.Resolvent05
import YMFlow.Lib.SUChart.SUChart01
import YMFlow.Lib.Torus.Torus06

/-!
# The kernel of `Ĝ_m` is `G_m` (helper of Analytic)

note:858: by (e.conj) of Statement 4.5 with `Y = 1` and `Y = |h|⁻²`, the kernel of the alias sum
`Ĝ_m` is `G_m = Σ_{j<m} T^j(T^*)^j + T^mG_0(T^*)^m`; `covKernel` is additive on symbols with
integrable entries, and `covKernel 1 = 1` by the orthogonality of the plane waves.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix

namespace YMFlow.M1.Analytic

open YMFlow

/-- Integrable entries. -/
def IntEntries (Y : (Dir → ℝ) → Matrix Dir Dir ℂ) : Prop :=
  ∀ i i', IntegrableOn (fun k => Y k i i') kbox

theorem integrand_int {Y : (Dir → ℝ) → Matrix Dir Dir ℂ} (hY : IntEntries Y) (x x' : Pt ℤ)
    (i i' : Dir) :
    Integrable (fun k => ewave k x * star (ewave k x') * Y k i i') (volume.restrict kbox) := by
  refine (hY i i').bdd_mul (c := 1) ?_ ?_
  · exact ((continuous_ewave x).mul (continuous_ewave x').star).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun k => ?_
    rw [norm_mul, norm_star, norm_ewave, norm_ewave, one_mul]

theorem IntEntries.add {Y Y' : (Dir → ℝ) → Matrix Dir Dir ℂ} (hY : IntEntries Y)
    (hY' : IntEntries Y') : IntEntries (fun k => Y k + Y' k) := fun i i' => by
  exact (hY i i').add (hY' i i')

theorem IntEntries.sum {ι : Type} (s : Finset ι) {Y : ι → (Dir → ℝ) → Matrix Dir Dir ℂ}
    (hY : ∀ j ∈ s, IntEntries (Y j)) : IntEntries (fun k => ∑ j ∈ s, Y j k) := fun i i' => by
  simp only [Matrix.sum_apply]
  exact integrable_finsetSum _ fun j hj => hY j hj i i'

theorem covKernel_add {Y Y' : (Dir → ℝ) → Matrix Dir Dir ℂ} (hY : IntEntries Y)
    (hY' : IntEntries Y') : covKernel (fun k => Y k + Y' k) = covKernel Y + covKernel Y' := by
  funext e e'
  simp only [covKernel, Pi.add_apply, Matrix.add_apply, mul_add]
  rw [integral_add (integrand_int hY _ _ _ _) (integrand_int hY' _ _ _ _), Complex.add_re, mul_add]

theorem covKernel_zero : covKernel (fun _ => (0 : Matrix Dir Dir ℂ)) = 0 := by
  funext e e'
  simp [covKernel]

theorem covKernel_sum {ι : Type} (s : Finset ι) {Y : ι → (Dir → ℝ) → Matrix Dir Dir ℂ}
    (hY : ∀ j ∈ s, IntEntries (Y j)) :
    covKernel (fun k => ∑ j ∈ s, Y j k) = ∑ j ∈ s, covKernel (Y j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact covKernel_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [covKernel_add (hY a (Finset.mem_insert_self a s))
      (IntEntries.sum s fun j hj => hY j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hY j (Finset.mem_insert_of_mem hj)]

theorem covKernel_one : covKernel (fun _ => (1 : Matrix Dir Dir ℂ)) = Kern.idK := by
  funext e e'
  unfold covKernel Kern.idK
  have hw : ∀ k, ewave k e.1 * star (ewave k e'.1) = ewave k (e.1 - e'.1) := fun k => by
    rw [Lib.SUChart.star_ewave, ← ewave_add, sub_eq_add_neg]
  simp only [hw, Matrix.one_apply]
  have hpi : ((2 * Real.pi) ^ 4 : ℝ) ≠ 0 := by positivity
  by_cases h2 : e.2 = e'.2
  · simp only [h2, if_true, mul_one]
    rw [Lib.SUChart.integral_wave_box]
    by_cases h1 : e.1 - e'.1 = 0
    · have he : e = e' := Prod.ext (sub_eq_zero.1 h1) h2
      rw [if_pos h1, if_pos he, Complex.ofReal_re, inv_mul_cancel₀ hpi]
    · have he : e ≠ e' := fun h => h1 (by rw [h, sub_self])
      rw [if_neg h1, if_neg he, Complex.zero_re, mul_zero]
  · have he : e ≠ e' := fun h => h2 (by rw [h])
    simp [h2, he]

theorem intEntries_one : IntEntries (fun _ => (1 : Matrix Dir Dir ℂ)) := fun i i' =>
  integrableOn_const (isCompact_Icc.measure_lt_top).ne

theorem intEntries_green :
    IntEntries (fun u => ((hsq u : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) := fun i i' => by
  have h : IntegrableOn (fun k => (((hsq k)⁻¹ : ℝ) : ℂ) * (1 : Matrix Dir Dir ℂ) i i') kbox :=
    (Lib.Misc.integrableOn_hsq_inv.ofReal (𝕜 := ℂ)).mul_const ((1 : Matrix Dir Dir ℂ) i i')
  refine IntegrableOn.congr_fun h (fun k _ => ?_) measurableSet_Icc
  simp [Matrix.smul_apply]

/-- The kernel of the alias sum `Ĝ_m` is `G_m`, and the entries of `Ĝ_m` are integrable. -/
theorem covKernel_ghat {b r : ℕ} {C : ℝ} (hb : Odd b) (hC : ∀ j, Symbols.Conj b r j C) (m : ℕ) :
    IntEntries (fun k => Ghat b r m (realK k)) ∧
      covKernel (fun k => Ghat b r m (realK k)) = Gkern b r m := by
  have he : (fun k => Ghat b r m (realK k)) = fun k =>
      (∑ j ∈ Finset.range m, conjSymbol b r j (fun _ => 1) k) +
        conjSymbol b r m (fun u => ((hsq u : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ)) k := by
    funext k; exact Lib.Torus.ghat_eq_conj hb r m k
  have h1 : ∀ j, IntEntries (conjSymbol b r j (fun _ => 1)) := fun j =>
    ((hC j).1 _ intEntries_one).1
  have h2 : IntEntries (conjSymbol b r m (fun u => ((hsq u : ℂ)⁻¹) • (1 : Matrix Dir Dir ℂ))) :=
    ((hC m).1 _ intEntries_green).1
  have hs : IntEntries (fun k => ∑ j ∈ Finset.range m, conjSymbol b r j (fun _ => 1) k) :=
    IntEntries.sum _ fun j _ => h1 j
  refine ⟨he ▸ hs.add h2, ?_⟩
  rw [he, covKernel_add hs h2, covKernel_sum _ fun j _ => h1 j]
  have e1 : ∀ j, covKernel (conjSymbol b r j (fun _ => 1)) = (Tpow b r j).comp (Tpow b r j).transpose :=
    fun j => by
      rw [← ((hC j).1 _ intEntries_one).2.1, covKernel_one, Lib.Resolvent.comp_idK]
  have e2 := ((hC m).1 _ intEntries_green).2.1
  rw [← e2, ← G0kern]
  simp only [e1]
  unfold Gkern
  rw [add_comm]

end YMFlow.M1.Analytic
