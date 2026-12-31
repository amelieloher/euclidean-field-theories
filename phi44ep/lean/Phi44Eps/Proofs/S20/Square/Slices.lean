module

public import Phi44Eps.Proofs.S20.Square.Level
public import Phi44Eps.Proofs.S20.Square.PathVersion
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The slices of `𝒴`

Paper `paper/phi44eps.tex`, line 9006. The slices `slice B (w̄) t h_t` have second moments that are bounded in the level, they have a version that is measurable in the level and the chance variable, and the sum over the sites of the
mean of the product at two levels is the mean of `double`.
-/

public section

open MeasureTheory Finset

namespace Phi44Eps.Proofs.LowerSquare

variable {B : LowerBlock} {E M : ℝ} {v : B.Fld → B.Fld} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}

/-- The second moment of a slice is bounded in the level. -/
theorem slice_moment (h : Bounds B E) (hch : B.IsChain φ H P) (hv : CoeffBounds B v M H P) (y : TorusSite B.N) :
    ∃ A : ℝ, ∀ t ∈ Set.Icc 0 B.last, MemLp (fun ω => slice B (v (B.path H ω 0)) t (B.path H ω t) y) 2 P ∧
      ∫ ω, slice B (v (B.path H ω 0)) t (B.path H ω t) y ^ 2 ∂P ≤ A := by
  refine ⟨Fintype.card (TorusSite B.N) * ∑ _x : TorusSite B.N, E ^ 2 * ((E * B.ε) ^ 2 * M), fun t ht => ?_⟩
  have h1 (x : TorusSite B.N) := site_moment h hch hv ht x
  have h2 : MemLp (fun ω => slice B (v (B.path H ω 0)) t (B.path H ω t) y) 2 P := memLp_finsetSum _ fun x _ => (h1 x).1.mul_const _
  refine ⟨h2, ?_⟩
  have h3 (x : TorusSite B.N) := (h1 x).1.integrable_sq
  have hi : Integrable (fun ω => (Fintype.card (TorusSite B.N) : ℝ) * ∑ x, E ^ 2 * (v (B.path H ω 0) x * sq B t (B.path H ω t) x) ^ 2) P :=
    (integrable_finsetSum _ fun x _ => (h3 x).const_mul _).const_mul _
  refine (integral_mono h2.integrable_sq hi fun ω => ?_).trans ?_
  · refine (sq_sum_le_card_mul_sum_sq (s := univ)).trans ?_
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
    rw [mul_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.kernel t ht _) 2
  · rw [integral_const_mul, integral_finsetSum _ fun x _ => (h3 x).const_mul _]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h1 x).2 (sq_nonneg _)

/-- The mean of the sum over the sites is the sum of the means of the slices. -/
theorem double_eq (h : Bounds B E) (hch : B.IsChain φ H P) (hv : CoeffBounds B v M H P) {t s : ℝ} (ht : t ∈ Set.Icc 0 B.last) (hs : s ∈ Set.Icc 0 B.last) :
    ∑ y, ∫ ω, slice B (v (B.path H ω 0)) t (B.path H ω t) y * slice B (v (B.path H ω 0)) s (B.path H ω s) y ∂P = ∫ ω, double B v t s (B.path H ω) ∂P := by
  choose A hA using fun y => slice_moment h hch hv y
  have hi (y : TorusSite B.N) : Integrable (fun ω => slice B (v (B.path H ω 0)) t (B.path H ω t) y * slice B (v (B.path H ω 0)) s (B.path H ω s) y) P :=
    (hA y t ht).1.integrable_mul (hA y s hs).1
  rw [← integral_finsetSum _ fun y _ => hi y]
  exact integral_congr_ae (.of_forall fun ω => sum_slice _ t s _ _)

/-- The slice is a measurable function of measurable data. -/
private theorem measurable_slice (h : Bounds B E) {w : B.Fld → B.Fld} (hw : ∀ x, Measurable fun k => w k x) {Y : Type} [MeasurableSpace Y] {t : Y → ℝ} {k k' : Y → B.Fld} (ht : Measurable t)
    (hk : Measurable k) (hk' : Measurable k') (y : TorusSite B.N) : Measurable fun z => slice B (w (k z)) (t z) (k' z) y := by
  unfold slice
  refine Finset.measurable_fun_sum _ fun x _ => ?_
  have h1 := (hw x).comp hk
  have h2 := (continuous_sq h x).measurable.comp (ht.prodMk hk')
  have h3 := (continuous_kKer h (x - y)).measurable.comp ht
  simp only [Function.comp_def] at h1 h2 h3
  exact (h1.mul h2).mul h3

/-- A measurable version of the slices, and `𝒴` as its integral. -/
theorem exists_slices (h : Bounds B E) (hch : B.IsChain φ H P) {F : B.Fld → ℝ} (hF : ∀ x, Measurable fun k => B.wbar F k x) (h0 : (0 : ℝ) ∈ Set.Icc 0 B.last) :
    ∃ a : TorusSite B.N → ℝ × Ω → ℝ, (∀ y, Measurable (a y)) ∧
      ∀ᵐ ω ∂P, (∀ t ∈ Set.Icc 0 B.last, ∀ y, a y (t, ω) = slice B (B.wbar F (B.path H ω 0)) t (B.path H ω t) y) ∧
        ∀ y, B.termY F (B.path H ω) y = -∫ t in Set.Ioc 0 B.last, a y (t, ω) := by
  obtain ⟨q, hq, hqe⟩ := exists_version h hch
  have hq0 : Measurable fun p : ℝ × Ω => q 0 p.2 := hq.comp ((measurable_const (a := (0 : ℝ))).prodMk measurable_snd)
  have hq1 : Measurable fun p : ℝ × Ω => q p.1 p.2 := hq
  refine ⟨fun y p => slice B (B.wbar F (q 0 p.2)) p.1 (q p.1 p.2) y, fun y => measurable_slice h hF measurable_fst hq0 hq1 y, ?_⟩
  · filter_upwards [hqe] with ω hω
    have h1 (t : ℝ) (ht : t ∈ Set.Icc 0 B.last) (y : TorusSite B.N) :
        slice B (B.wbar F (q 0 ω)) t (q t ω) y = slice B (B.wbar F (B.path H ω 0)) t (B.path H ω t) y := by rw [hω.2 0 h0, hω.2 t ht]
    refine ⟨h1, fun y => ?_⟩
    rw [termY_eq h F hω.1 y]
    exact congrArg Neg.neg (setIntegral_congr_fun measurableSet_Ioc fun t ht => (h1 t (Set.Ioc_subset_Icc_self ht) y).symm)

end Phi44Eps.Proofs.LowerSquare
