module

public import Phi44Eps.Statements.S9.ObservationBounds
import Phi44Eps.Proofs.S9.Tangent.Exponential
import Phi44Eps.Proofs.S9.Tangent.Flow
import Phi44Eps.Proofs.S9.Tangent.Response
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A linear integral inequality with convolution matrices

Paper `paper/phi44eps.tex`, Lemma 9.8 (line 3003) and Proposition 16.8(ii). If bounded measurable functions satisfy `f_s ≤ f_r + ∫_r^s α d_t K_t G_t f_t dt/t` for `r ≤ s ≤ R`, then `f_R ≤ Π_{r,R} f_r`
(`le_chainPropagator`). This is Gronwall's lemma for the matrices `A_t = α d_t K_tG_t/t`, which commute and have nonnegative entries (`gronwall`).
-/

public section

open MeasureTheory
open scoped ENNReal Matrix Nat

namespace Phi44Eps.Proofs.CostBounds

section General

variable {X : Type*} [Fintype X] {A : ℝ → Matrix X X ℝ} {r R : ℝ}

/-- A bounded solution of `D_s ≤ ∫_r^s A_t D_t dt` is at most zero. -/
private theorem nonpos_of_le_integral (hA : ∀ x y, Continuous fun t => A t x y) (hA0 : ∀ t x y, 0 ≤ A t x y) {D : ℝ → X → ℝ}
    (hm : ∀ y, AEStronglyMeasurable (fun t => D t y) (volume.restrict (Set.Icc r R))) {B : ℝ} (hB : ∀ t ∈ Set.Icc r R, ∀ y, |D t y| ≤ B)
    (h : ∀ s ∈ Set.Icc r R, ∀ x, D s x ≤ ∫ t in Set.Icc r s, ∑ y, A t x y * D t y) {s : ℝ} (hs : s ∈ Set.Icc r R) (x : X) : D s x ≤ 0 := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB s hs x)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ∀ t ∈ Set.Icc r R, ∀ x y, A t x y ≤ a := by
    have h1 (p : X × X) : ∃ a : ℝ, ∀ t ∈ Set.Icc r R, A t p.1 p.2 ≤ a := by
      obtain ⟨a, ha⟩ := isCompact_Icc.bddAbove_image (hA p.1 p.2).continuousOn (K := Set.Icc r R)
      exact ⟨a, fun t ht => ha (Set.mem_image_of_mem _ ht)⟩
    choose a ha using h1
    exact ⟨∑ p, |a p|, fun t ht x y => (ha (x, y) t ht).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun p => |a p|) (fun p _ => abs_nonneg _) (Finset.mem_univ (x, y))))⟩
  have ha0 : 0 ≤ a := (hA0 s x x).trans (ha s hs x x)
  set c : ℝ := Fintype.card X * a with hc
  have hc0 : 0 ≤ c := by positivity
  clear_value c
  have hint (x : X) {s : ℝ} (hs : s ∈ Set.Icc r R) : IntegrableOn (fun t => ∑ y, A t x y * D t y) (Set.Icc r s) := by
    refine integrable_finsetSum _ fun y _ => ?_
    have h1 : IntegrableOn (fun t => D t y) (Set.Icc r s) :=
      IntegrableOn.mono_set (.of_bound (by simp) (hm y) B ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun t ht => hB t ht y))) (Set.Icc_subset_Icc_right hs.2)
    exact h1.continuousOn_mul (hA x y).continuousOn isCompact_Icc
  have key (n : ℕ) : ∀ s ∈ Set.Icc r R, ∀ x, D s x ≤ B * ((c * (s - r)) ^ n / n !) := by
    induction n with
    | zero => intro s hs x; simpa using (le_abs_self _).trans (hB s hs x)
    | succ n ih =>
      intro s hs x
      have h2 : Continuous fun t : ℝ => c * (B * ((c * (t - r)) ^ n / n !)) := by fun_prop
      refine (h s hs x).trans ((setIntegral_mono_on (hint x hs) (h2.integrableOn_Icc) measurableSet_Icc fun t ht => ?_).trans_eq ?_)
      · have ht' : t ∈ Set.Icc r R := ⟨ht.1, ht.2.trans hs.2⟩
        have h3 : 0 ≤ B * ((c * (t - r)) ^ n / n !) := mul_nonneg hB0 (div_nonneg (pow_nonneg (mul_nonneg hc0 (sub_nonneg.2 ht.1)) _) (by positivity))
        calc _ ≤ ∑ _y : X, a * (B * ((c * (t - r)) ^ n / n !)) :=
              Finset.sum_le_sum fun y _ => (mul_le_mul_of_nonneg_left (ih t ht' y) (hA0 t x y)).trans (mul_le_mul_of_nonneg_right (ha t ht' x y) h3)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hc]; ring
      · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.1]
        have h4 (t : ℝ) : c * (B * ((c * (t - r)) ^ n / n !)) = c ^ (n + 1) * B / n ! * (t - r) ^ n := by
          rw [mul_pow]
          ring
        simp only [h4]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun t => t ^ n) r, integral_pow, sub_self, zero_pow (Nat.succ_ne_zero n), sub_zero, mul_pow,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        have h5 : (n ! : ℝ) ≠ 0 := by positivity
        have h6 : (n + 1 : ℝ) ≠ 0 := by positivity
        field_simp
  have h7 := (FloorSemiring.tendsto_pow_div_factorial_atTop (c * (s - r))).const_mul B
  rw [mul_zero] at h7
  exact ge_of_tendsto' h7 fun n => key n s hs x

variable [DecidableEq X] [AddCommGroup X]

/-- **Gronwall's lemma for commuting convolutions with nonnegative entries.** -/
theorem gronwall (hA : Continuous A) (hA0 : ∀ t x y, 0 ≤ A t x y) (hT : ∀ t a x y, A t (x + a) (y + a) = A t x y) (hrR : r ≤ R) {f : ℝ → X → ℝ}
    (hm : ∀ y, AEStronglyMeasurable (fun t => f t y) (volume.restrict (Set.Icc r R))) {B : ℝ} (hB : ∀ t ∈ Set.Icc r R, ∀ y, |f t y| ≤ B)
    (h : ∀ s ∈ Set.Icc r R, ∀ x, f s x ≤ f r x + ∫ t in Set.Icc r s, ∑ y, A t x y * f t y) (x : X) :
    f R x ≤ (NormedSpace.exp (Matrix.of fun x y => ∫ t in r..R, A t x y) *ᵥ f r) x := by
  have hAe (x y : X) : Continuous fun t => A t x y := hA.matrix_elem x y
  obtain ⟨h1, h2⟩ := SourceTangent.exp_integral_eq (M := fun u => A (r + u)) (hA.comp (continuous_const.add continuous_id)) fun t => hT _
  set E : ℝ → Matrix X X ℝ := fun s => NormedSpace.exp (Matrix.of fun x y => ∫ t in r..s, A t x y) with hE
  have e (s : ℝ) : E s = NormedSpace.exp (Matrix.of fun x y => ∫ u in (0 : ℝ)..(s - r), A (r + u) x y) := by
    simp only [hE]
    congr 2
    ext x y
    rw [intervalIntegral.integral_comp_add_left (fun u => A u x y) r, add_zero, add_sub_cancel]
  have hEc : Continuous E := by
    rw [funext e]
    exact h1.comp (continuous_id.sub continuous_const)
  have hEe (x y : X) : Continuous fun t => E t x y := hEc.matrix_elem x y
  have hEq (s : ℝ) (x y : X) : E s x y = (1 : Matrix X X ℝ) x y + ∫ t in r..s, (A t * E t) x y := by
    rw [e, h2]
    congr 1
    have h3 := intervalIntegral.integral_comp_add_left (a := 0) (b := s - r) (fun t => (A t * E t) x y) r
    rw [add_zero, add_sub_cancel] at h3
    rw [← h3]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [e, add_sub_cancel_left]
  have hWc (y : X) : Continuous fun t => (E t *ᵥ f r) y := by
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun z _ => (hEe y z).mul continuous_const
  have hAW (x : X) : Continuous fun t => ∑ y, A t x y * (E t *ᵥ f r) y := continuous_finsetSum _ fun y _ => (hAe x y).mul (hWc y)
  have hW {s : ℝ} (hs : r ≤ s) (x : X) : (E s *ᵥ f r) x = f r x + ∫ t in Set.Icc r s, ∑ y, A t x y * (E t *ᵥ f r) y := by
    have h3 (z : X) : Continuous fun t => (A t * E t) x z := by
      simp only [Matrix.mul_apply]
      exact continuous_finsetSum _ fun y _ => (hAe x y).mul (hEe y z)
    have h4 (t : ℝ) : ∑ y, A t x y * (E t *ᵥ f r) y = ∑ z, (A t * E t) x z * f r z := congrFun (Matrix.mulVec_mulVec (f r) (A t) (E t)) x
    simp only [h4]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs, intervalIntegral.integral_finsetSum fun z _ => ((h3 z).mul_const (f r z)).intervalIntegrable _ _]
    simp only [intervalIntegral.integral_mul_const]
    have h5 : f r x = ∑ z, (1 : Matrix X X ℝ) x z * f r z := (congrFun (Matrix.one_mulVec (f r)) x).symm
    rw [h5, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => (congrArg (· * f r z) (hEq s x z)).trans (add_mul _ _ _)
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ, ∀ t ∈ Set.Icc r R, ∀ y, |(E t *ᵥ f r) y| ≤ B' := by
    have h3 (y : X) : ∃ b : ℝ, ∀ t ∈ Set.Icc r R, |(E t *ᵥ f r) y| ≤ b := by
      obtain ⟨b, hb⟩ := isCompact_Icc.bddAbove_image (hWc y).abs.continuousOn (K := Set.Icc r R)
      exact ⟨b, fun t ht => hb (Set.mem_image_of_mem _ ht)⟩
    choose b hb using h3
    exact ⟨∑ y, |b y|, fun t ht y => (hb y t ht).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun y => |b y|) (fun p _ => abs_nonneg _) (Finset.mem_univ y)))⟩
  have hfi {s : ℝ} (hs : s ∈ Set.Icc r R) (x : X) : IntegrableOn (fun t => ∑ y, A t x y * f t y) (Set.Icc r s) := by
    refine integrable_finsetSum _ fun y _ => ?_
    have h1 : IntegrableOn (fun t => f t y) (Set.Icc r s) :=
      IntegrableOn.mono_set (.of_bound (by simp) (hm y) B ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun t ht => hB t ht y))) (Set.Icc_subset_Icc_right hs.2)
    exact h1.continuousOn_mul (hAe x y).continuousOn isCompact_Icc
  have h6 := nonpos_of_le_integral (D := fun t y => f t y - (E t *ᵥ f r) y) (B := B + B') hAe hA0 (fun y => (hm y).sub (hWc y).aestronglyMeasurable)
    (fun t ht y => (abs_sub _ _).trans (add_le_add (hB t ht y) (hB' t ht y))) (fun s hs x => ?_) ⟨hrR, le_rfl⟩ x
  · exact sub_nonpos.1 h6
  · have h7 := integral_sub (hfi hs x) ((hAW x).integrableOn_Icc (a := r) (b := s))
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h7, hW hs.1 x]
    linarith [h s hs x]

end General

/-- The entries of `α d_t K_t G_t/t` at the length `max r t` are continuous in `t`. -/
theorem continuous_rate {N : ℕ} [NeZero N] {ε lam : ℝ} {g : ℝ≥0∞} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) {r : ℝ} (hr : 0 < r) (x y : TorusSite N) :
    Continuous fun t => chainResponse N ε g lam (max r t) 0 x y / max r t := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hc : 0 < max r t := lt_max_of_lt_left hr
  have h1 := (SourceTangent.continuousOn_response (N := N) (V := fun _ => 0) hε hε1 hg (R := max r t + 1) (by linarith) continuousOn_const).continuousAt (Ioc_mem_nhds hc (lt_add_one _))
  have h2 : ContinuousAt (fun u => chainResponse N ε g lam u 0 x y) (max r t) := (Continuous.matrix_elem continuous_id x y).continuousAt.comp h1
  exact (ContinuousAt.comp (f := fun t => max r t) h2 (by fun_prop)).div (by fun_prop) hc.ne'

/-- **The integral inequality of the chain gives the bound by `Π_{r,R}`.** -/
theorem le_chainPropagator {N : ℕ} [NeZero N] {ε lam : ℝ} {g : ℝ≥0∞} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {f : ℝ → TorusSite N → ℝ} (hm : ∀ y, AEStronglyMeasurable (fun t => f t y) (volume.restrict (Set.Icc r R))) {B : ℝ} (hB : ∀ t ∈ Set.Icc r R, ∀ y, |f t y| ≤ B)
    (h : ∀ s ∈ Set.Icc r R, ∀ x, f s x ≤ f r x + ∫ t in Set.Icc r s, ∑ y, chainResponse N ε g lam t 0 x y / t * f t y) (x : TorusSite N) :
    f R x ≤ (chainPropagator N ε g lam r R *ᵥ f r) x := by
  have hc (t : ℝ) : 0 < max r t := lt_max_of_lt_left hr
  let A : ℝ → Matrix (TorusSite N) (TorusSite N) ℝ := fun t x y => chainResponse N ε g lam (max r t) 0 x y / max r t
  have hA : Continuous A := continuous_pi fun x => continuous_pi fun y => continuous_rate hε hε1 hg hr x y
  have e {t : ℝ} (ht : r ≤ t) (x y : TorusSite N) : A t x y = chainResponse N ε g lam t 0 x y / t := by simp only [A, max_eq_right ht]
  have h1 := gronwall hA (fun t x y => div_nonneg (SourceTangent.response_nonneg hε hε1 hg (hc t) 0 x y) (hc t).le)
    (fun t a x y => by simp only [A, SourceTangent.response_translate]) hrR hm hB (fun s hs x => (h s hs x).trans_eq ?_) x
  · refine h1.trans_eq ?_
    rw [chainPropagator]
    congr 4
    ext x y
    refine intervalIntegral.integral_congr fun t ht => e ?_ x y
    rw [Set.uIcc_of_le hrR] at ht
    exact ht.1
  · congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    simp only [e ht.1]

end Phi44Eps.Proofs.CostBounds
