module

public import Phi44Eps.Proofs.S20.Square.Pointwise
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Size
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The mean at two levels

Paper `paper/phi44eps.tex`, lines 9008–9024. For the chain without cutoff the mean of the sum over the sites at the levels `(t,s)` is `coeff B t s` times the mean of `|w̄|²`, up to the rate `errRate`. The coefficient is any measurable
function `v` of `h_0`, with a bound `M` for its weighted square and its squared gradient.
-/

public section

open MeasureTheory Finset

namespace Phi44Eps.Proofs.LowerSquare

variable {B : LowerBlock} {E : ℝ}

/-- The bounds for the coefficient along the chain. -/
structure CoeffBounds (B : LowerBlock) (v : B.Fld → B.Fld) (M : ℝ) {Ω : Type} [MeasurableSpace Ω] (H : ℝ → Ω → B.Fld) (P : Measure Ω) : Prop where
  meas : ∀ x, Measurable fun k => v k x
  weight : ∀ τ ∈ Set.Icc 0 B.last, Integrable (fun ω => ∑ x, v (B.path H ω 0) x ^ 2 * B.ρ τ (B.path H ω τ) x ^ 36) P ∧
    ∫ ω, ∑ x, v (B.path H ω 0) x ^ 2 * B.ρ τ (B.path H ω τ) x ^ 36 ∂P ≤ M
  grad : Integrable (fun ω => B.sqGrad (v (B.path H ω 0))) P ∧ B.r₀ ^ 2 * ∫ ω, B.sqGrad (v (B.path H ω 0)) ∂P ≤ M

variable {v : B.Fld → B.Fld} {M : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}

private theorem measurable_path (h : Bounds B E) (hch : B.IsChain φ H P) (t : ℝ) : Measurable fun ω => B.path H ω t :=
  hch.measurable_obs _ (mem_chainLengths_top.2 (B.len_pos h.r_pos t))

/-- One factor of the square: its second moment is bounded at every level. -/
theorem site_moment (h : Bounds B E) (hch : B.IsChain φ H P) (hv : CoeffBounds B v M H P) {t : ℝ} (ht : t ∈ Set.Icc 0 B.last) (x : TorusSite B.N) :
    MemLp (fun ω => v (B.path H ω 0) x * sq B t (B.path H ω t) x) 2 P ∧
      ∫ ω, (v (B.path H ω 0) x * sq B t (B.path H ω t) x) ^ 2 ∂P ≤ (E * B.ε) ^ 2 * M := by
  have hm : Measurable fun ω => v (B.path H ω 0) x * sq B t (B.path H ω t) x :=
    ((hv.meas x).comp (measurable_path h hch 0)).mul ((measurable_sq h t x).comp (measurable_path h hch t))
  have hb (ω : Ω) : (v (B.path H ω 0) x * sq B t (B.path H ω t) x) ^ 2 ≤ (E * B.ε) ^ 2 * ∑ x, v (B.path H ω 0) x ^ 2 * B.ρ t (B.path H ω t) x ^ 36 := by
    have hρ := MovingWeights.one_le_rho h.r_pos t (B.path H ω t) x
    have h1 : sq B t (B.path H ω t) x ^ 2 ≤ (E * B.ε * B.ρ t (B.path H ω t) x ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg' h ht _ x) (h.square t ht _ x) 2
    have h2 : B.ρ t (B.path H ω t) x ^ 4 ≤ B.ρ t (B.path H ω t) x ^ 36 := pow_le_pow_right₀ hρ (by norm_num)
    calc _ = v (B.path H ω 0) x ^ 2 * sq B t (B.path H ω t) x ^ 2 := mul_pow _ _ _
      _ ≤ v (B.path H ω 0) x ^ 2 * (E * B.ε * B.ρ t (B.path H ω t) x ^ 2) ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (E * B.ε) ^ 2 * (v (B.path H ω 0) x ^ 2 * B.ρ t (B.path H ω t) x ^ 4) := by ring
      _ ≤ (E * B.ε) ^ 2 * (v (B.path H ω 0) x ^ 2 * B.ρ t (B.path H ω t) x ^ 36) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (single_le_sum (f := fun x => v (B.path H ω 0) x ^ 2 * B.ρ t (B.path H ω t) x ^ 36)
          (fun x _ => mul_nonneg (sq_nonneg _) (Even.pow_nonneg (by decide) _)) (mem_univ x)) (sq_nonneg _)
  obtain ⟨w1, w2⟩ := hv.weight t ht
  have hi : Integrable (fun ω => (v (B.path H ω 0) x * sq B t (B.path H ω t) x) ^ 2) P :=
    (w1.const_mul ((E * B.ε) ^ 2)).mono' (hm.pow_const 2).aestronglyMeasurable (.of_forall fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hb ω)
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi, (integral_mono hi (w1.const_mul _) hb).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left w2 (sq_nonneg _)

/-- The sum over the sites at the levels `(t,s)`. -/
@[expose] noncomputable def double (B : LowerBlock) (v : B.Fld → B.Fld) (t s : ℝ) (p : ℝ → B.Fld) : ℝ :=
  ∑ x, ∑ y, v (p 0) x * v (p 0) y * B.op (B.symk t * B.symk s) (x - y) * (sq B t (p t) x * sq B s (p s) y)

/-- **The mean at two levels.** -/
theorem level_le (h : Bounds B E) (hch : B.IsChain φ H P) (hv : CoeffBounds B v M H P) {t s : ℝ} (ht : t ∈ Set.Icc 0 B.last) (hs : s ∈ Set.Icc 0 B.last) :
    |∫ ω, double B v t s (B.path H ω) ∂P - coeff B t s * ∫ ω, sqNorm (v (B.path H ω 0)) ∂P| ≤ 5960 * E ^ 7 * B.ε ^ 2 * errRate B.ε t s * (2 * M) := by
  have hE : 0 < E := one_pos.trans_le h.one_le
  have h0 : (0 : ℝ) ∈ Set.Icc 0 B.last := ⟨le_rfl, ht.1.trans ht.2⟩
  have hp0 := measurable_path h hch 0
  choose m hm hmb hmc using fun x y => cond_level h ht hs x y
  let g : TorusSite B.N → TorusSite B.N → B.Fld → ℝ := fun x y k => v k x * v k y * B.op (B.symk t * B.symk s) (x - y)
  have hg (x y : TorusSite B.N) : Measurable (g x y) := ((hv.meas x).mul (hv.meas y)).mul_const _
  have hi (x y : TorusSite B.N) : Integrable (fun ω => g x y (B.path H ω 0) * (sq B t (B.path H ω t) x * sq B s (B.path H ω s) y)) P := by
    refine (((site_moment h hch hv ht x).1.integrable_mul (site_moment h hch hv hs y).1).mul_const (B.op (B.symk t * B.symk s) (x - y))).congr (.of_forall fun ω => ?_)
    simp only [g, Pi.mul_apply]
    ring
  have hc (x y : TorusSite B.N) := hmc x y Ω P φ H hch (g x y) (hg x y) (hi x y)
  have e1 : ∫ ω, double B v t s (B.path H ω) ∂P = ∫ ω, ∑ x, ∑ y, g x y (B.path H ω 0) * m x y (B.path H ω 0) ∂P := by
    unfold double
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hc x y).1]
    refine sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => hi x y, integral_finsetSum _ fun y _ => (hc x y).1]
    exact sum_congr rfl fun y _ => (hc x y).2
  obtain ⟨w1, w2⟩ := hv.weight 0 h0
  obtain ⟨g1, g2⟩ := hv.grad
  have i1 : Integrable (fun ω => ∑ x, ∑ y, g x y (B.path H ω 0) * m x y (B.path H ω 0)) P := integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hc x y).1
  have i2 : Integrable (fun ω => sqNorm (v (B.path H ω 0))) P := by
    refine w1.mono' (Finset.measurable_fun_sum _ fun x _ => ((hv.meas x).comp hp0).pow_const 2).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ sqNorm (v (B.path H ω 0)) from sum_nonneg fun _ _ => sq_nonneg _)]
    exact sum_le_sum fun x _ => le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (MovingWeights.one_le_rho h.r_pos 0 _ x))
  have i3 : Integrable (fun ω => size B (v (B.path H ω 0)) (B.path H ω 0)) P := w1.add (g1.const_mul _)
  have i4 : ∫ ω, size B (v (B.path H ω 0)) (B.path H ω 0) ∂P ≤ 2 * M := by
    have e : ∫ ω, size B (v (B.path H ω 0)) (B.path H ω 0) ∂P = ∫ ω, ∑ x, v (B.path H ω 0) x ^ 2 * B.ρ 0 (B.path H ω 0) x ^ 36 ∂P + B.r₀ ^ 2 * ∫ ω, B.sqGrad (v (B.path H ω 0)) ∂P := by
      rw [← integral_const_mul]
      exact integral_add w1 (g1.const_mul _)
    rw [e]
    linarith
  have hr := errRate_nonneg h.ε_pos.le t s
  rw [e1, ← integral_const_mul, ← integral_sub i1 (i2.const_mul _), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (i3.const_mul (5960 * E ^ 7 * B.ε ^ 2 * errRate B.ε t s)) (.of_forall fun ω => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact fixed_le h ht hs (v (B.path H ω 0)) (B.path H ω 0) fun x y => hmb x y (B.path H ω 0)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left i4 (by positivity)

end Phi44Eps.Proofs.LowerSquare
