module

public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Defs.Nodes
public import YMFlow.M1.Defs.Forms
public import Mathlib.Algebra.Order.Chebyshev
import YMFlow.Lib.Misc.Misc08

/-!
# Moments of Gaussian fields (Fact 2.3 (a)) and the products of moments

`MomBound P Y M`: the powers `‖Y e‖^n` are integrable with integral at most `M n`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory YMFlow

namespace YMFlow.M1.ManySteps

variable {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀]

/-- The values of the field have moments of every order, bounded by `M n`. -/
def MomBound (P : Measure Ω₀) (Y : Ω₀ → Field ℤ (Lie N)) (M : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (e : Link ℤ), Integrable (fun ω => ‖Y ω e‖ ^ n) P ∧ ∫ ω, ‖Y ω e‖ ^ n ∂P ≤ M n

theorem measurable_Y_apply {Y : Ω₀ → Field ℤ (Lie N)} (hY : Measurable Y) (e : Link ℤ) :
    Measurable fun ω => Y ω e := (measurable_pi_apply e).comp hY

/-- The moments of one coordinate of a centred Gaussian field (Fact 2.3 (a)). -/
theorem coord_moment (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {P : Measure Ω₀}
    [IsProbabilityMeasure P] {Y : Ω₀ → Field ℤ (Lie N)}
    {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ} (hY : IsCentredGaussianField P Y Γ)
    (e : Link ℤ) (a : LieIdx N) (n : ℕ) (hn : 0 < n) :
    Integrable (fun ω => |inner ℝ (lieBasis N a) (Y ω e)| ^ n) P ∧
      ∫ ω, |inner ℝ (lieBasis N a) (Y ω e)| ^ n ∂P =
        Γ (e, a) (e, a) ^ ((n : ℝ) / 2) * ∫ y, |y| ^ (n : ℝ) ∂(gaussianReal 0 1) := by
  set es : Fin 1 → Link ℤ := fun _ => e with hes
  obtain ⟨hpsd, hmap⟩ := hY.2 1 es
  obtain ⟨-, h2, -, -, -, h6⟩ := hM (Fin 1 × LieIdx N) 0 (covMatGen Γ es) hpsd
  have hm := Lib.Misc.measurable_coordVecC hY.1 es
  set g : EuclideanSpace ℝ (Fin 1 × LieIdx N) → ℝ := fun x => |x (0, a)| ^ n with hg
  have hgm : Measurable g := by
    have : Measurable fun x : EuclideanSpace ℝ (Fin 1 × LieIdx N) => x (0, a) :=
      (measurable_pi_apply (0, a)).comp (MeasurableEquiv.toLp 2 _).symm.measurable
    exact (this.abs).pow_const n
  have hcoord : ∀ ω, g (coordVec (Y ω) es) = |inner ℝ (lieBasis N a) (Y ω e)| ^ n := fun ω => rfl
  have hrp : ∀ x : EuclideanSpace ℝ (Fin 1 × LieIdx N), |x (0, a) - (0 : EuclideanSpace ℝ _) (0, a)| ^ (n : ℝ) = g x := by
    intro x
    simp [hg, Real.rpow_natCast]
  obtain ⟨hint, -⟩ := h6 (0, a) n (by exact_mod_cast hn)
  constructor
  · have : Integrable g (P.map fun ω => coordVec (Y ω) es) := by
      rw [hmap]
      refine hint.congr (Filter.Eventually.of_forall fun x => ?_)
      exact hrp x
    rw [integrable_map_measure hgm.aestronglyMeasurable hm.aemeasurable] at this
    exact this
  · have h3 : ∫ x, g x ∂(multivariateGaussian 0 (covMatGen Γ es)) =
        covMatGen Γ es (0, a) (0, a) ^ ((n : ℝ) / 2) * ∫ y, |y| ^ (n : ℝ) ∂(gaussianReal 0 1) := by
      simpa [hg, Real.rpow_natCast] using h2 (0, a) n (by exact_mod_cast hn)
    rw [← hmap, integral_map hm.aemeasurable hgm.aestronglyMeasurable] at h3
    simp only [hcoord] at h3
    rw [h3]
    rfl

theorem norm_pow_le_sum {v : Lie N} (n : ℕ) :
    ‖v‖ ^ (n + 1) ≤ (Fintype.card (LieIdx N) : ℝ) ^ n *
      ∑ a, |inner ℝ (lieBasis N a) v| ^ (n + 1) := by
  have h1 : ‖v‖ ≤ ∑ a, |inner ℝ (lieBasis N a) v| := by
    conv_lhs => rw [← (lieBasis N).sum_repr' v]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_smul, (lieBasis N).orthonormal.1 a, mul_one, Real.norm_eq_abs]
  calc ‖v‖ ^ (n + 1) ≤ (∑ a, |inner ℝ (lieBasis N a) v|) ^ (n + 1) := by gcongr
    _ ≤ (Finset.univ : Finset (LieIdx N)).card ^ n * ∑ a, |inner ℝ (lieBasis N a) v| ^ (n + 1) :=
        pow_sum_le_card_mul_sum_pow (fun _ _ => abs_nonneg _) n
    _ = _ := by simp

/-- The moment bounds of a centred Gaussian field with variances at most `V` (Fact 2.3 (a)). -/
def momConst (N : ℕ) (V : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else (Fintype.card (LieIdx N) : ℝ) ^ n *
    (V ^ ((n : ℝ) / 2) * ∫ y, |y| ^ (n : ℝ) ∂(gaussianReal 0 1))

/-- A centred Gaussian field with bounded variances has bounded moments (Fact 2.3 (a)); the
bound depends on `V` only. -/
theorem gauss_momBound (hM : _root_.YMFlow.Facts.Gauss.MomentStmt) {P : Measure Ω₀}
    [IsProbabilityMeasure P] {Y : Ω₀ → Field ℤ (Lie N)}
    {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ} (hY : IsCentredGaussianField P Y Γ) {V : ℝ}
    (hV : ∀ (e : Link ℤ) (a : LieIdx N), Γ (e, a) (e, a) ≤ V) : MomBound P Y (momConst N V) := by
  set D : ℝ := (Fintype.card (LieIdx N) : ℝ) with hD
  set mm : ℕ → ℝ := fun n => ∫ y, |y| ^ (n : ℝ) ∂(gaussianReal 0 1) with hmm
  have hnn : ∀ (e : Link ℤ) (a : LieIdx N), 0 ≤ Γ (e, a) (e, a) := by
    intro e a
    have := (hY.2 1 (fun _ => e)).1
    exact this.diag_nonneg (i := (0, a))
  intro n e
  simp only [momConst]
  rcases n with _ | k
  · simp
  · simp only [Nat.succ_ne_zero, if_false]
    have hk : 0 < k + 1 := Nat.succ_pos k
    have hmeas : Measurable fun ω => ‖Y ω e‖ ^ (k + 1) :=
      ((measurable_Y_apply hY.1 e).norm).pow_const _
    have hint : ∀ a, Integrable (fun ω => |inner ℝ (lieBasis N a) (Y ω e)| ^ (k + 1)) P :=
      fun a => (coord_moment hM hY e a (k + 1) hk).1
    have hdom : ∀ ω, ‖Y ω e‖ ^ (k + 1) ≤ D ^ k * ∑ a, |inner ℝ (lieBasis N a) (Y ω e)| ^ (k + 1) :=
      fun ω => norm_pow_le_sum k
    have hI : Integrable (fun ω => D ^ k * ∑ a, |inner ℝ (lieBasis N a) (Y ω e)| ^ (k + 1)) P :=
      (integrable_finsetSum _ fun a _ => hint a).const_mul _
    have hI2 : Integrable (fun ω => ‖Y ω e‖ ^ (k + 1)) P :=
      hI.mono' hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hdom ω)
    refine ⟨hI2, ?_⟩
    calc ∫ ω, ‖Y ω e‖ ^ (k + 1) ∂P ≤ ∫ ω, D ^ k * ∑ a, |inner ℝ (lieBasis N a) (Y ω e)| ^ (k + 1) ∂P :=
          integral_mono hI2 hI hdom
      _ = D ^ k * ∑ a, ∫ ω, |inner ℝ (lieBasis N a) (Y ω e)| ^ (k + 1) ∂P := by
          rw [integral_const_mul, integral_finsetSum _ fun a _ => hint a]
      _ = D ^ k * ∑ a, Γ (e, a) (e, a) ^ (((k + 1 : ℕ) : ℝ) / 2) * mm (k + 1) := by
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          exact (coord_moment hM hY e a (k + 1) hk).2
      _ ≤ D ^ k * ∑ _a : LieIdx N, V ^ (((k + 1 : ℕ) : ℝ) / 2) * mm (k + 1) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hnn e a) (hV e a) (by positivity))
            (integral_nonneg fun y => by positivity)
      _ = D ^ (k + 1) * (V ^ (((k + 1 : ℕ) : ℝ) / 2) * mm (k + 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hD]
          ring

theorem prod_le_sum_pow {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (hx : ∀ s, 0 ≤ x s) :
    ∏ s, x s ≤ ∑ s, x s ^ n := by
  set T : ℝ := ∑ s, x s ^ n with hT
  have h1 : ∀ s, x s ^ n ≤ T := fun s =>
    Finset.single_le_sum (f := fun s => x s ^ n) (fun t _ => pow_nonneg (hx t) n) (Finset.mem_univ s)
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun s _ => pow_nonneg (hx s) n
  have h2 : (∏ s, x s) ^ n ≤ T ^ n := by
    rw [← Finset.prod_pow]
    calc ∏ s, x s ^ n ≤ ∏ _s : Fin n, T :=
          Finset.prod_le_prod (fun s _ => pow_nonneg (hx s) n) fun s _ => h1 s
      _ = T ^ n := by simp
  exact le_of_pow_le_pow_left₀ hn.ne' hT0 h2

/-- The product of `a + ‖Y e_s‖` has a bounded expectation. -/
theorem prod_moment {P : Measure Ω₀} [IsProbabilityMeasure P] {Y : Ω₀ → Field ℤ (Lie N)}
    (hYm : Measurable Y) {M : ℕ → ℝ} (hM : MomBound P Y M) {n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (es : Fin n → Link ℤ) :
    Integrable (fun ω => ∏ s, (a + ‖Y ω (es s)‖)) P ∧
      ∫ ω, ∏ s, (a + ‖Y ω (es s)‖) ∂P ≤ 1 + n * 2 ^ n * (a ^ n + M n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hmeas : Measurable fun ω => ∏ s, (a + ‖Y ω (es s)‖) :=
    Finset.measurable_prod _ fun s _ => measurable_const.add (measurable_Y_apply hYm _).norm
  have hdom : ∀ ω, ∏ s, (a + ‖Y ω (es s)‖) ≤ ∑ s, 2 ^ n * (a ^ n + ‖Y ω (es s)‖ ^ n) := by
    intro ω
    refine (prod_le_sum_pow hn _ fun s => by positivity).trans (Finset.sum_le_sum fun s _ => ?_)
    refine (add_pow_le ha (norm_nonneg _) n).trans ?_
    have : (2 : ℝ) ^ (n - 1) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)
    have h0 : 0 ≤ a ^ n + ‖Y ω (es s)‖ ^ n := by positivity
    nlinarith
  have hI : Integrable (fun ω => ∑ s, 2 ^ n * (a ^ n + ‖Y ω (es s)‖ ^ n)) P :=
    integrable_finsetSum _ fun s _ => (integrable_const _).add (hM n (es s)).1 |>.const_mul _
  have hnn : ∀ ω, 0 ≤ ∏ s, (a + ‖Y ω (es s)‖) := fun ω => Finset.prod_nonneg fun s _ => by positivity
  have hI2 : Integrable (fun ω => ∏ s, (a + ‖Y ω (es s)‖)) P :=
    hI.mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω)]; exact hdom ω)
  refine ⟨hI2, ?_⟩
  calc ∫ ω, ∏ s, (a + ‖Y ω (es s)‖) ∂P ≤ ∫ ω, ∑ s, 2 ^ n * (a ^ n + ‖Y ω (es s)‖ ^ n) ∂P :=
        integral_mono hI2 hI hdom
    _ = ∑ s, 2 ^ n * (a ^ n + ∫ ω, ‖Y ω (es s)‖ ^ n ∂P) := by
        rw [integral_finsetSum (f := fun s ω => 2 ^ n * (a ^ n + ‖Y ω (es s)‖ ^ n)) _
          fun s _ => ((integrable_const _).add (hM n (es s)).1).const_mul _]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [integral_const_mul, integral_add (integrable_const _) (hM n (es s)).1]
        simp
    _ ≤ ∑ _s : Fin n, 2 ^ n * (a ^ n + M n) := by
        refine Finset.sum_le_sum fun s _ => ?_
        gcongr
        exact (hM n (es s)).2
    _ = n * 2 ^ n * (a ^ n + M n) := by simp; ring
    _ ≤ 1 + n * 2 ^ n * (a ^ n + M n) := by linarith

end YMFlow.M1.ManySteps
