module

public import YMFlow.M1.Proofs.Normal.WLim
public import YMFlow.M1.Defs.Fourier
public import YMFlow.M1.Defs.Forms
public import YMFlow.Lib.Misc.Misc03
import YMFlow.Lib.OneStep.OneStep01

@[expose] public section

noncomputable section

open Filter Topology

namespace YMFlow.M1.Normal

open YMFlow

/-- The test field `1_{box n}(x) φ(k·x) v_i`. -/
def tf (k : Dir → ℝ) (v : Dir → ℝ) (φ : ℝ → ℝ) (n : ℕ) (e : Link ℤ) : ℝ :=
  if e.1 ∈ Lib.Misc.boxN n then φ (kdot k e.1) * v e.2 else 0

/-- The test field as a finitely supported field. -/
def tfs (k : Dir → ℝ) (v : Dir → ℝ) (φ : ℝ → ℝ) (n : ℕ) : Link ℤ →₀ ℝ :=
  Finsupp.onFinset (Lib.Misc.boxN n ×ˢ Finset.univ) (tf k v φ n) (fun e he => by
    refine Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩
    by_contra h
    exact he (by simp [tf, h]))

theorem quad_tfs (Y : Kern) (k v : Dir → ℝ) (φ : ℝ → ℝ) (n : ℕ) :
    Kern.quad Y (tfs k v φ n) = ∑ e ∈ Lib.Misc.boxN n ×ˢ Finset.univ, ∑ e' ∈ Lib.Misc.boxN n ×ˢ Finset.univ,
      tf k v φ n e * Y e e' * tf k v φ n e' := by
  unfold Kern.quad
  have hsub : (tfs k v φ n).support ⊆ Lib.Misc.boxN n ×ˢ Finset.univ := Finsupp.support_onFinset_subset
  have h1 : ∀ e : Link ℤ, (tfs k v φ n) e = tf k v φ n e := fun e => rfl
  simp only [h1]
  rw [Finset.sum_subset hsub fun e _ he => by
    have := Finsupp.notMem_support_iff.1 he
    rw [h1] at this
    simp [this]]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_subset hsub fun e' _ he' => by
    have := Finsupp.notMem_support_iff.1 he'
    rw [h1] at this
    simp [this]]

/-- The kernel function whose box sum is the sum of the two quadratic forms. -/
def gk (Y : Kern) (k v : Dir → ℝ) (z : Pt ℤ) : ℝ :=
  ∑ i, ∑ i', v i * v i' * Y (0, i) (z, i') * Real.cos (kdot k z)

theorem quad_pair (Y : Kern) (hT : Y.TransInv) (k v : Dir → ℝ) (n : ℕ) :
    Kern.quad Y (tfs k v Real.cos n) + Kern.quad Y (tfs k v Real.sin n) =
      ∑ x ∈ Lib.Misc.boxN n, ∑ x' ∈ Lib.Misc.boxN n, gk Y k v (x' - x) := by
  rw [quad_tfs, quad_tfs, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib]
  simp only [Finset.sum_product]
  have h1 : ∀ x ∈ Lib.Misc.boxN n, ∀ x' ∈ Lib.Misc.boxN n, ∀ i i' : Dir,
      tf k v Real.cos n (x, i) * Y (x, i) (x', i') * tf k v Real.cos n (x', i') +
        tf k v Real.sin n (x, i) * Y (x, i) (x', i') * tf k v Real.sin n (x', i') =
      v i * v i' * Y (0, i) (x' - x, i') * Real.cos (kdot k (x' - x)) := by
    intro x hx x' hx' i i'
    have hY : Y (x, i) (x', i') = Y (0, i) (x' - x, i') := by
      have := hT x (0, i) (x' - x, i')
      simpa using this
    simp only [tf, if_pos hx, if_pos hx', hY, Lib.OneStep.kdot_sub]
    have : Real.cos (kdot k x' - kdot k x) = Real.cos (kdot k x) * Real.cos (kdot k x') +
        Real.sin (kdot k x) * Real.sin (kdot k x') := by
      rw [← Real.cos_neg, neg_sub, Real.cos_sub]
    rw [this]
    ring
  unfold gk
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' hx' => ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => h1 x hx x' hx' i i'

theorem re_symbolK (Y : Kern) (hS : ∀ i i', Summable fun z => |Y (0, i) (z, i')|) (k : Dir → ℝ)
    (i i' : Dir) :
    (Y.symbolK k i i').re = ∑' z : Pt ℤ, Y (0, i) (z, i') * Real.cos (kdot k z) := by
  unfold Kern.symbolK
  simp only [Matrix.of_apply, exp_I_sum_eq_ewave]
  have hs : Summable fun z : Pt ℤ => ((Y (0, i) (z, i') : ℝ) : ℂ) * ewave k z :=
    Summable.of_norm_bounded (g := fun z => |Y (0, i) (z, i')|) (hS i i') fun z => by
      rw [norm_mul, norm_ewave, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hs]
  refine tsum_congr fun z => ?_
  simp only [Complex.reCLM_apply, ewave]
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem summable_gk (Y : Kern) (hS : ∀ i i', Summable fun z => |Y (0, i) (z, i')|)
    (k v : Dir → ℝ) (i i' : Dir) :
    Summable fun z : Pt ℤ => v i * v i' * Y (0, i) (z, i') * Real.cos (kdot k z) := by
  refine Summable.of_norm_bounded (g := fun z => |v i * v i'| * |Y (0, i) (z, i')|)
    ((hS i i').mul_left _) fun z => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc _ ≤ |v i * v i'| * |Y (0, i) (z, i')| * 1 := by
        gcongr; exact Real.abs_cos_le_one _
    _ = _ := mul_one _

theorem tsum_gk (Y : Kern) (hS : ∀ i i', Summable fun z => |Y (0, i) (z, i')|) (k v : Dir → ℝ) :
    ∑' z, gk Y k v z = ∑ i, ∑ i', v i * v i' * (Y.symbolK k i i').re := by
  unfold gk
  rw [Summable.tsum_finsetSum fun i _ => summable_sum fun i' _ => summable_gk Y hS k v i i']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Summable.tsum_finsetSum fun i' _ => summable_gk Y hS k v i i']
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [re_symbolK Y hS, ← tsum_mul_left]
  exact tsum_congr fun z => by ring

theorem tendsto_quad_pair (Y : Kern) (hT : Y.TransInv)
    (hS : ∀ i i', Summable fun z => |Y (0, i) (z, i')|) (k v : Dir → ℝ) :
    Tendsto (fun n : ℕ => (Kern.quad Y (tfs k v Real.cos n) + Kern.quad Y (tfs k v Real.sin n)) /
      (n : ℝ) ^ 4) atTop (𝓝 (∑ i, ∑ i', v i * v i' * (Y.symbolK k i i').re)) := by
  simp only [quad_pair Y hT]
  rw [← tsum_gk Y hS k v]
  refine tendsto_box_sum (gk Y k v) ?_
  have : Summable fun z => ∑ i, ∑ i', |v i * v i'| * |Y (0, i) (z, i')| :=
    summable_sum fun i _ => summable_sum fun i' _ => (hS i i').mul_left _
  refine Summable.of_nonneg_of_le (fun z => abs_nonneg _) (fun z => ?_) this
  unfold gk
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i' _ => ?_)
  rw [abs_mul, abs_mul, abs_mul]
  calc _ ≤ |v i| * |v i'| * |Y (0, i) (z, i')| * 1 := by
        gcongr; exact Real.abs_cos_le_one _
    _ = _ := by rw [mul_one]

end YMFlow.M1.Normal
