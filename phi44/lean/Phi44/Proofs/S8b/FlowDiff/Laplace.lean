module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
import Phi44.Proofs.Foundations.Fnd.Cumul.Laplace
import Phi44.Proofs.S7.Entry.Jets
import Phi44.Proofs.S8b.FlowDiff.Moments
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
The joint log-Laplace representation for the energy of the finite chain.
The initial spin integral is that of paper lines 901–902. Each extension of
the measure on histories adds the observation density of line 284.
-/

open Filter MeasureTheory Set Matrix Finset
open scoped Topology Matrix ContDiff ENNReal

namespace Phi44.Proofs

private noncomputable def density {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X) (W : X → ℝ) :
    MeasureTheory.Measure X := μ.withDensity fun x => ENNReal.ofReal (Real.exp (W x))

private theorem density_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {W : X → ℝ} (hW : Measurable W) {F : X → ℝ} :
    Integrable F (density μ W) ↔ Integrable (fun x => Real.exp (W x) * F x) μ := by
  unfold density
  rw [integrable_withDensity_iff_integrable_smul' hW.exp.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

private theorem density_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {W : X → ℝ} (hW : Measurable W) (F : X → ℝ) :
    (∫ x, F x ∂(density μ W)) = ∫ x, Real.exp (W x) * F x ∂μ := by
  unfold density
  rw [integral_withDensity_eq_integral_toReal_smul hW.exp.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

private def HasFlowLaplace {N : ℕ} [NeZero N] (H : ℝ → TorusField N → ℝ) : Prop :=
  ∃ (X : Type) (_mX : MeasurableSpace X) (μ : Measure X), IsFiniteMeasure μ ∧ μ ≠ 0 ∧
    ∃ (S : X → ℝ) (A : X → TorusField N) (J : TorusField N → ℝ),
      Measurable S ∧ (∀ x, 0 ≤ S x) ∧ Measurable A ∧ ContDiff ℝ ∞ J ∧
      (∃ Q : Matrix (TorusSite N) (TorusSite N) ℝ, J = Entry.siteEnergy Q (fun _ => 0)) ∧
      (∀ l u, Integrable (fun x => Real.exp (-l * S x + u ⬝ᵥ A x)) μ ∧
        Real.exp (-H l u) = Real.exp (-J u) * ∫ x, Real.exp (-l * S x + u ⬝ᵥ A x) ∂μ) ∧
      ∀ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ u, (∫ x, Real.exp (-l * S x + u ⬝ᵥ A x) ∂μ) ≤
        Real.exp (C * (1 + ‖u‖ ^ 2))

private theorem initialLaplace (hs : FirstObservationPosterior.site.Stmt)
    (N : ℕ) [NeZero N] {g : ℝ} (hg : 0 < g) :
    HasFlowLaplace (fun l => firstEnergy N l g) := by
  let W (s : TorusField N) := ∑ x, (-32 * s x ^ 2 - g / 4 * s x ^ 4)
  let μ := density volume W
  let S (s : TorusField N) := ∑ x, s x ^ 2 / 2
  let A (s : TorusField N) : TorusField N := fun x => 64 * s x
  let J (u : TorusField N) := 1 / 2 * u ⬝ᵥ ((-laplacian N * (smoothing N)⁻¹) *ᵥ u) + ∑ x, 32 * u x ^ 2
  have hW : Measurable W := by unfold W; fun_prop
  let V (l : ℝ) (u : TorusField N) (x : TorusSite N) (s : ℝ) :=
    -32 * (s - u x) ^ 2 - l / 2 * s ^ 2 - g / 4 * s ^ 4
  have hV (l : ℝ) (u : TorusField N) (x : TorusSite N) :
      Integrable (fun s => Real.exp (V l u x s)) := (hs.1 N l g hg u x).1
  have hVi (l : ℝ) (u : TorusField N) :
      Integrable (fun s : TorusField N => Real.exp (∑ x, V l u x (s x))) := by
    simp_rw [Real.exp_sum]
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun x s => Real.exp (V l u x s)) (hV l u)
  have hWi : Integrable (fun x => Real.exp (W x)) := by
    simpa only [V, Pi.zero_apply, sub_zero, zero_div, zero_mul] using hVi 0 0
  have hfinite : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hWi.2
  have hμ : μ ≠ 0 := by
    intro he
    have hg₀ := density_integral (μ := volume) hW (fun _ => (1 : ℝ))
    change (∫ _ : TorusField N, (1 : ℝ) ∂μ) = _ at hg₀
    rw [he, integral_zero_measure] at hg₀
    simp only [mul_one] at hg₀
    exact (integral_exp_pos hWi).ne' hg₀.symm
  have he (l : ℝ) (u s : TorusField N) :
      Real.exp (W s) * Real.exp (-l * S s + u ⬝ᵥ A s) =
        Real.exp (∑ x, 32 * u x ^ 2) * Real.exp (∑ x, V l u x (s x)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold W S A dotProduct
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    unfold V
    ring
  refine ⟨_, inferInstance, μ, hfinite, hμ, S, A, J,
    by unfold S; fun_prop, fun s => sum_nonneg fun _ _ => by positivity,
    by unfold A; fun_prop, by unfold J mulVec dotProduct; fun_prop, ?_, ?_, ?_⟩
  · refine ⟨-laplacian N * (smoothing N)⁻¹ + (64 : ℝ) • 1, ?_⟩
    funext u
    unfold J Entry.siteEnergy
    simp only [sum_const_zero, add_zero, add_mulVec, smul_mulVec, one_mulVec, dotProduct,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, ← Finset.mul_sum]
    simp only [pow_two]
    have he (x : TorusSite N) : u x * (64 * u x) = 64 * (u x * u x) := by ring
    simp_rw [he, ← Finset.mul_sum]
    ring
  · intro l u
    refine ⟨(density_integrable hW).2 (by simp_rw [he]; exact (hVi l u).const_mul _), ?_⟩
    rw [density_integral hW]
    simp_rw [he]
    rw [integral_const_mul, ← mul_assoc, ← Real.exp_add]
    have hJ : -J u + ∑ x, 32 * u x ^ 2 =
        -(1 / 2 * u ⬝ᵥ ((-laplacian N * (smoothing N)⁻¹) *ᵥ u)) := by unfold J; ring
    rw [hJ, firstEnergy, neg_add, Real.exp_add, ← Finset.sum_neg_distrib, Real.exp_sum]
    congr 1
    simp_rw [Real.exp_sum]
    rw [integral_fintype_prod_volume_eq_prod (fun x s => Real.exp (V l u x s))]
    exact Finset.prod_congr rfl fun x _ => by
      rw [singleSitePotential, neg_neg, Real.exp_log (integral_exp_pos (hV l u x))]
  · intro l
    let B : ℝ := (1 - l / 2) ^ 2 / g
    let q (s : TorusField N) := ∏ x, Real.exp (-(s x) ^ 2)
    have hq : Integrable q := by
      rw [volume_pi]
      exact Integrable.fintype_prod (f := fun _ s => Real.exp (-s ^ 2))
        (fun _ => by simpa only [neg_mul, one_mul] using integrable_exp_neg_mul_sq (b := 1) zero_lt_one)
    let z := ∫ s, q s
    let C : ℝ := Fintype.card (TorusSite N) * (B + 32) + |z|
    have hC : 0 ≤ C := by unfold C B; positivity
    refine ⟨C, hC, fun u => ?_⟩
    let d := Fintype.card (TorusSite N) * (B + 32 * ‖u‖ ^ 2)
    have hu (x : TorusSite N) : u x ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← sq_abs (u x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm u x) 2
    have Hb (s : TorusField N) : Real.exp (W s) * Real.exp (-l * S s + u ⬝ᵥ A s) ≤ Real.exp d * q s := by
      unfold q
      rw [he, ← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      unfold d
      have hh (x : TorusSite N) : 32 * u x ^ 2 + V l u x (s x) ≤ B + 32 * ‖u‖ ^ 2 - s x ^ 2 := by
        have hsq := mul_nonneg (show 0 ≤ g / 4 by positivity)
          (sq_nonneg ((s x) ^ 2 - 2 * (1 - l / 2) / g))
        have hquart : -l / 2 * s x ^ 2 - g / 4 * s x ^ 4 ≤ B - s x ^ 2 := by
          unfold B
          field_simp [hg.ne'] at hsq ⊢
          nlinarith only [hsq]
        unfold V
        nlinarith only [hquart, hu x, sq_nonneg (s x - u x)]
      simpa only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_add,
        sum_neg_distrib, sub_eq_add_neg] using
        (Finset.sum_le_sum (s := (univ : Finset (TorusSite N))) fun x _ => hh x)
    rw [density_integral hW]
    have hi : Integrable (fun x => Real.exp (W x) * Real.exp (-l * S x + u ⬝ᵥ A x)) := by
      simp_rw [he]
      exact (hVi l u).const_mul _
    refine (integral_mono hi (hq.const_mul _) Hb).trans ?_
    rw [integral_const_mul]
    change Real.exp d * z ≤ _
    have hz : z ≤ Real.exp |z| := (le_abs_self z).trans (by
      simpa only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] using
        Real.pow_div_factorial_le_exp |z| (abs_nonneg _) 1)
    refine (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have hB : 0 ≤ B := by unfold B; positivity
    unfold C d
    calc
      _ ≤ Fintype.card (TorusSite N) * ((B + 32) * (1 + ‖u‖ ^ 2)) + |z| * (1 + ‖u‖ ^ 2) := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          nlinarith only [mul_nonneg hB (sq_nonneg ‖u‖)]
        · exact le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
      _ = _ := by ring

private theorem stepLaplace
    (b N : ℕ) [NeZero b] [NeZero N] (H : ℝ → TorusField (b * N) → ℝ)
    (hd : ∀ l, StepDomain b N (H l))
    (hiH : ∀ l, Integrable (fun v => Real.exp (-H l v))) (h : HasFlowLaplace H) :
    HasFlowLaplace (fun l => rgStep b N (H l)) := by
  obtain ⟨X, _, μ, hfin, _, S, A, J, hS, hSn, hA, hJ, _, hrep, _⟩ := h
  let E := TorusField (b * N)
  let T := blockAvg b N
  let W (p : E × X) := -J p.1 + p.1 ⬝ᵥ A p.2 - (1 / 2) * ∑ y, ((T *ᵥ p.1) y) ^ 2
  let μp := (volume : Measure E).prod μ
  let μ' := density μp W
  let J' (u : TorusField N) := (1 / 2) * ∑ y, (u y) ^ 2
  have hW : Measurable W := by
    have hJm := hJ.continuous.measurable
    unfold W mulVec dotProduct
    fun_prop
  let F (l : ℝ) (u : TorusField N) (p : E × X) :=
    Real.exp (W p) * Real.exp (-l * S p.2 + u ⬝ᵥ (T *ᵥ p.1))
  have hFm (l : ℝ) (u : TorusField N) : Measurable (F l u) := by
    unfold F mulVec dotProduct
    fun_prop
  have he (l : ℝ) (u : TorusField N) (v : E) (x : X) :
      F l u (v, x) =
        Real.exp (-J v - (1 / 2) * ∑ y, ((T *ᵥ v) y - u y) ^ 2 + J' u) *
          Real.exp (-l * S x + v ⬝ᵥ A x) := by
    simp only [F, W, J', ← Real.exp_add]
    congr 1
    have hr (y : TorusSite N) :
        (T *ᵥ v) y ^ 2 - 2 * (u y * (T *ᵥ v) y) + u y ^ 2 =
          ((T *ᵥ v) y - u y) ^ 2 := by ring
    simp_rw [← hr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, dotProduct]
    ring
  have hslice (l : ℝ) (u : TorusField N) (v : E) :
      (∫ x, F l u (v, x) ∂μ) = Real.exp (J' u) * stepKernel b N (H l) u v := by
    simp_rw [he]
    rw [integral_const_mul]
    let c := (1 / 2) * ∑ y, ((T *ᵥ v) y - u y) ^ 2
    have hex : -J v - c + J' u = J' u + -c + -J v := by ring
    change Real.exp (-J v - c + J' u) * _ = Real.exp (J' u) * Real.exp (-H l v - c)
    rw [hex, Real.exp_add, Real.exp_add, mul_assoc, mul_assoc, ← (hrep l v).2,
      ← Real.exp_add, add_comm (-c), sub_eq_add_neg]
  have hFi (l : ℝ) (u : TorusField N) : Integrable (F l u) μp := by
    apply (integrable_prod_iff (hFm l u).aestronglyMeasurable).2
    refine ⟨ae_of_all _ fun v => ?_, ?_⟩
    · simp_rw [he]
      exact ((hrep l v).1).const_mul _
    · have hnorm (p : E × X) : ‖F l u p‖ = F l u p :=
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      simp_rw [hnorm, hslice]
      exact (hd l u).const_mul _
  have hWi : Integrable (fun p => Real.exp (W p)) μp := by
    simpa only [F, zero_mul, neg_zero, zero_dotProduct, zero_add, Real.exp_zero, mul_one]
      using hFi 0 0
  have hfin' : IsFiniteMeasure μ' := isFiniteMeasure_withDensity_ofReal hWi.2
  have hZ (l : ℝ) (u : TorusField N) :
      (∫ p : E × X, Real.exp (-l * S p.2 + u ⬝ᵥ (T *ᵥ p.1)) ∂μ') =
        Real.exp (J' u) * ∫ v, stepKernel b N (H l) u v := by
    rw [density_integral hW]
    change (∫ p, F l u p ∂μp) = _
    rw [integral_prod _ (hFi l u)]
    simp_rw [hslice]
    rw [integral_const_mul]
  have hp (l : ℝ) (u : TorusField N) : 0 < ∫ v, stepKernel b N (H l) u v :=
    integral_exp_pos (hd l u)
  have hnz : μ' ≠ 0 := by
    intro h0
    have hz := hZ 0 0
    rw [h0, integral_zero_measure] at hz
    exact (mul_pos (Real.exp_pos _) (hp 0 0)).ne' hz.symm
  refine ⟨_, inferInstance, μ', hfin', hnz, S ∘ Prod.snd, fun p => T *ᵥ p.1, J',
    hS.comp measurable_snd, fun p => hSn p.2, by unfold mulVec dotProduct; fun_prop,
    by unfold J'; fun_prop, ⟨1, ?_⟩, ?_, ?_⟩
  · funext u
    unfold J' Entry.siteEnergy
    simp only [one_mulVec, sum_const_zero, add_zero, dotProduct, pow_two]
    ring
  · intro l u
    refine ⟨(density_integrable hW).2 (hFi l u), ?_⟩
    change Real.exp (-rgStep b N (H l) u) =
      Real.exp (-J' u) * ∫ p : E × X, Real.exp (-l * S p.2 + u ⬝ᵥ (T *ᵥ p.1)) ∂μ'
    rw [hZ, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
      rgStep_eq_neg_log_integral_stepKernel b N (H l) (hd l), neg_neg, Real.exp_log (hp l u)]
  · intro l
    let z := ∫ v, Real.exp (-H l v)
    let C : ℝ := Fintype.card (TorusSite N) / 2 + |z|
    refine ⟨C, by unfold C; positivity, fun u => ?_⟩
    change (∫ p : E × X, Real.exp (-l * S p.2 + u ⬝ᵥ (T *ᵥ p.1)) ∂μ') ≤ _
    rw [hZ]
    have hz : z ≤ Real.exp |z| := (le_abs_self z).trans (by
      simpa only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] using
        Real.pow_div_factorial_le_exp |z| (abs_nonneg _) 1)
    have hk : (∫ v, stepKernel b N (H l) u v) ≤ z := by
      apply integral_mono (hd l u) (hiH l)
      intro v
      rw [stepKernel, Real.exp_le_exp]
      exact sub_le_self _ (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _))
    refine (mul_le_mul_of_nonneg_left (hk.trans hz) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have hJb : J' u ≤ (Fintype.card (TorusSite N) / 2 : ℝ) * ‖u‖ ^ 2 := by
      unfold J'
      have h := Finset.sum_le_sum (s := (univ : Finset (TorusSite N))) (g := fun _ => ‖u‖ ^ 2)
        (f := fun y => u y ^ 2) fun y _ => by
          rw [← sq_abs (u y)]
          exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm u y) 2
      rw [Finset.sum_const, nsmul_eq_mul, card_univ] at h
      linarith only [h]
    unfold C
    nlinarith only [hJb, mul_nonneg (abs_nonneg z) (sq_nonneg ‖u‖),
      show 0 ≤ (Fintype.card (TorusSite N) : ℝ) by positivity]

private theorem flowLaplace (hD : FlowDomain.Stmt) (hs : FirstObservationPosterior.site.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] {g : ℝ} (hg : 0 < g) (m : ℕ) (hm : m ≤ M) :
    HasFlowLaplace (fun l => flowEnergy b Q M l g m) := by
  induction m with
  | zero => exact initialLaplace hs _ hg
  | succ m ih =>
    simp_rw [flowEnergy_succ _ _ _ _ _ _ hm]
    apply stepLaplace _ _ _ (fun l => (hD b Q M l g hg).2.2.2 m hm)
    · intro l
      rw [stepEnergy_eq _ _ _ _ _ _ hm]
      have ht {N N' : ℕ} [NeZero N] [NeZero N'] (e : N = N') (H : TorusField N → ℝ)
          (h : Integrable (fun v => Real.exp (-H v))) :
          Integrable (fun v => Real.exp (-transportEnergy e H v)) := by
        subst e
        exact h
      exact ht _ _ ((hasGibbsDensity_iff_integrable _).mp
        ((hD b Q M l g hg).2.2.1 m (Nat.le_of_succ_le hm)))
    simp_rw [stepEnergy_eq _ _ _ _ _ _ hm]
    have ht {N N' : ℕ} [NeZero N] [NeZero N'] (e : N = N') (H : ℝ → TorusField N → ℝ) (h : HasFlowLaplace H) :
        HasFlowLaplace (fun l => transportEnergy e (H l)) := by
      subst e
      exact h
    exact ht _ _ (ih (Nat.le_of_succ_le hm))

private theorem absoluteExponential_integrable {X I : Type*} [MeasurableSpace X] [Fintype I]
    {μ : Measure X} (Y : I → X → ℝ)
    (hi : ∀ θ : I → ℝ, Integrable (fun x => Real.exp (∑ i, θ i * Y i x)) μ)
    (hy : ∀ i, Measurable (Y i)) (a : ℝ) :
    Integrable (fun x => Real.exp (a * ∑ i, |Y i x|)) μ := by
  classical
  let f (s : I → Bool) (x : X) := Real.exp (∑ i, (if s i then a else -a) * Y i x)
  refine (integrable_finsetSum (univ : Finset (I → Bool)) (f := f)
    (fun s _ => hi (fun i => if s i then a else -a))).mono'
    (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  change Real.exp (a * ∑ i, |Y i x|) ≤ ∑ s, f s x
  let s (i : I) := decide (0 ≤ Y i x)
  have he : f s x = Real.exp (a * ∑ i, |Y i x|) := by
    unfold f
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0 ≤ Y i x
    · simp [s, h, abs_of_nonneg h]
    · simp [s, h, abs_of_neg (lt_of_not_ge h), neg_mul, mul_neg]
  rw [← he]
  exact single_le_sum (fun s _ => (Real.exp_pos _ : 0 < f s x).le) (mem_univ s)

private def laplaceObservable {X : Type} {N : ℕ} (S : X → ℝ) (A : X → TorusField N) :
    Unit ⊕ TorusSite N → X → ℝ := Sum.elim (fun _ x => -S x) (fun i x => A x i)

private theorem laplaceObservable_eval {X : Type} {N : ℕ} [NeZero N]
    (S : X → ℝ) (A : X → TorusField N) (θ : Unit ⊕ TorusSite N → ℝ) (x : X) :
    ∑ i, θ i * laplaceObservable S A i x =
      -θ (.inl ()) * S x + (fun y => θ (.inr y)) ⬝ᵥ A x := by
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, laplaceObservable, Sum.elim_inl,
    Sum.elim_inr, dotProduct, mul_neg, neg_mul]

private theorem laplaceObservable_measurable {X : Type} [MeasurableSpace X] {N : ℕ}
    (S : X → ℝ) (A : X → TorusField N) (hS : Measurable S) (hA : Measurable A)
    (i : Unit ⊕ TorusSite N) : Measurable (laplaceObservable S A i) := by
  cases i with
  | inl i => exact hS.neg
  | inr i => exact (measurable_pi_apply i).comp hA

private theorem historyMoments {X : Type} [MeasurableSpace X] {N : ℕ} [NeZero N]
    {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ]
    (S : X → ℝ) (A : X → TorusField N) (hS : Measurable S) (hA : Measurable A)
    (hSn : ∀ x, 0 ≤ S x)
    (hi : ∀ l u, Integrable (fun x => Real.exp (-l * S x + u ⬝ᵥ A x)) μ)
    (hZ : ∀ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ u, (∫ x, Real.exp (-l * S x + u ⬝ᵥ A x) ∂μ) ≤
      Real.exp (C * (1 + ‖u‖ ^ 2)))
    (l₀ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ l ∈ Icc (l₀ - 1) (l₀ + 1), ∀ u : TorusField N, ∀ n : ℕ,
      let U (x : X) := ∑ i, |laplaceObservable S A i x|
      let η := μ.tilted fun x => -l * S x + u ⬝ᵥ A x
      Integrable (fun x => U x ^ n) η ∧
        (∫ x, U x ^ n ∂η) ≤ (B * (1 + ‖u‖ ^ 2)) ^ n + 2 ^ n * (n.factorial : ℝ) := by
  let I := Unit ⊕ TorusSite N
  let Y : I → X → ℝ := laplaceObservable S A
  let lmin := -|l₀| - 2
  obtain ⟨C, hC, hC'⟩ := hZ lmin
  have hupper (l : ℝ) (hl : lmin ≤ l) (u : TorusField N) :
      (∫ x, Real.exp (-l * S x + u ⬝ᵥ A x) ∂μ) ≤ Real.exp (C * (1 + ‖u‖ ^ 2)) := by
    refine (integral_mono (hi l u) (hi lmin u) (fun x => ?_)).trans (hC' u)
    exact Real.exp_le_exp.mpr (add_le_add_left (mul_le_mul_of_nonneg_right (neg_le_neg hl) (hSn x)) _)
  let c := |Real.log (Fintype.card (I → Bool) / (μ.real univ) ^ 2)|
  refine ⟨12 * C + 2 * c, by dsimp [c]; positivity, fun l hl u n => ?_⟩
  let K := 3 * C * (1 + ‖u‖ ^ 2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let V (x : X) := -l * S x + u ⬝ᵥ A x
  have hV : Measurable V := by unfold V dotProduct; fun_prop
  have hlo : lmin ≤ -l := by
    dsimp [lmin]
    linarith only [hl.2, le_abs_self l₀]
  have hneg (x : X) : -V x = -(-l) * S x + (-u) ⬝ᵥ A x := by
    unfold V
    rw [neg_dotProduct]
    ring
  have hni : Integrable (fun x => Real.exp (-V x)) μ := by
    simp_rw [hneg]
    exact hi (-l) (-u)
  have hnb : ∫ x, Real.exp (-V x) ∂μ ≤ Real.exp K := by
    simp_rw [hneg]
    refine (hupper (-l) hlo (-u)).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_neg]
    unfold K
    nlinarith only [hC, mul_nonneg hC (sq_nonneg ‖u‖)]
  have hs (s : I → Bool) :
      let W := fun x => Real.exp (V x + ∑ i, (if s i then 1 else -1) * Y i x)
      Integrable W μ ∧ (∫ x, W x ∂μ) ≤ Real.exp K := by
    let a (i : I) : ℝ := if s i then 1 else -1
    let u' : TorusField N := fun y => a (.inr y)
    have ha (i : I) : |a i| = 1 := by unfold a; split <;> simp
    have hu : ‖u'‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2
      (fun y => by rw [Real.norm_eq_abs]; exact (ha (.inr y)).le)
    have h' (x : X) : V x + ∑ i, a i * Y i x =
        -(l + a (.inl ())) * S x + (u + u') ⬝ᵥ A x := by
      change V x + ∑ i, a i * laplaceObservable S A i x = _
      rw [laplaceObservable_eval, add_dotProduct]
      unfold V u'
      ring
    change Integrable (fun x => Real.exp (V x + ∑ i, a i * Y i x)) μ ∧
      (∫ x, Real.exp (V x + ∑ i, a i * Y i x) ∂μ) ≤ Real.exp K
    simp_rw [h']
    refine ⟨hi _ _, ?_⟩
    have hamin : -1 ≤ a (.inl ()) := (abs_le.mp ((ha _).le)).1
    apply (hupper (l + a (.inl ())) (by
      dsimp [lmin]
      linarith only [hl.1, hamin, neg_abs_le l₀]) (u + u')).trans
    apply Real.exp_le_exp.mpr
    have hn : ‖u + u'‖ ≤ ‖u‖ + 1 := (norm_add_le _ _).trans (add_le_add_right hu _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hh : 1 + ‖u + u'‖ ^ 2 ≤ 3 * (1 + ‖u‖ ^ 2) := by
      nlinarith only [hsq, sq_nonneg (‖u‖ - 1), sq_nonneg ‖u‖]
    unfold K
    linarith only [mul_le_mul_of_nonneg_left hh hC]
  have hh := flowDiff_tilted_moment_of_box hV Y
    (laplaceObservable_measurable S A hS hA) (hi l u) hni hK hnb hs n
  refine ⟨hh.1, hh.2.trans ?_⟩
  apply add_le_add_left _ _
  apply pow_le_pow_left₀ (by dsimp [K, c]; positivity)
  change 2 * (2 * K + c) ≤ (12 * C + 2 * c) * (1 + ‖u‖ ^ 2)
  unfold K
  have hc : 0 ≤ c := abs_nonneg _
  nlinarith only [mul_nonneg hc (sq_nonneg ‖u‖)]

private theorem cumulant_bound {X I : Type*} [MeasurableSpace X] [Fintype I] [DecidableEq I]
    {η : Measure X} (Y : I → X → ℝ) (hY : ∀ i, Measurable (Y i)) {k : ℕ}
    (j : Fin k → I) {D : ℝ} (hD : 1 ≤ D)
    (hM : ∀ n ≤ k, Integrable (fun x => (∑ i, |Y i x|) ^ n) η ∧
      (∫ x, (∑ i, |Y i x|) ^ n ∂η) ≤ D) :
    |jointCumulant η (fun i => Y (j i))| ≤
      (∑ π : Finpartition (univ : Finset (Fin k)), ((π.parts.card - 1).factorial : ℝ)) * D ^ k := by
  let U (x : X) := ∑ i, |Y i x|
  have hblock (Q : Finset (Fin k)) :
      |∫ x, ∏ i ∈ Q, Y (j i) x ∂η| ≤ D := by
    have hpoint (x : X) : ‖∏ i ∈ Q, Y (j i) x‖ ≤ U x ^ Q.card := by
      rw [Real.norm_eq_abs, abs_prod, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ =>
        single_le_sum (f := fun z => |Y z x|) (fun _ _ => abs_nonneg _) (mem_univ (j i)))
    have hh := hM Q.card (by simpa only [card_univ, Fintype.card_fin] using card_le_univ Q)
    calc
      _ ≤ ∫ x, ‖∏ i ∈ Q, Y (j i) x‖ ∂η := norm_integral_le_integral_norm _
      _ ≤ ∫ x, U x ^ Q.card ∂η := integral_mono
        (hh.1.mono' (by fun_prop) (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact hpoint x)) hh.1 hpoint
      _ ≤ D := hh.2
  unfold jointCumulant
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro π _
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_prod]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ D ^ π.parts.card := by
      rw [← prod_const]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun Q _ => hblock Q)
    _ ≤ D ^ k := pow_le_pow_right₀ hD (by simpa only [card_univ, Fintype.card_fin] using π.card_parts_le_card)

private theorem historyCumulants {X : Type} [MeasurableSpace X] {N : ℕ} [NeZero N]
    {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ]
    (S : X → ℝ) (A : X → TorusField N) (hS : Measurable S) (hA : Measurable A)
    (hSn : ∀ x, 0 ≤ S x)
    (hi : ∀ l u, Integrable (fun x => Real.exp (-l * S x + u ⬝ᵥ A x)) μ)
    (hZ : ∀ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ u, (∫ x, Real.exp (-l * S x + u ⬝ᵥ A x) ∂μ) ≤
      Real.exp (C * (1 + ‖u‖ ^ 2)))
    (l₀ : ℝ) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ l ∈ Icc (l₀ - 1) (l₀ + 1), ∀ u : TorusField N,
      ∀ j : Fin k → Unit ⊕ TorusSite N,
        |jointCumulant (μ.tilted fun x => -l * S x + u ⬝ᵥ A x)
          (fun i => laplaceObservable S A (j i))| ≤ B * (1 + ‖u‖ ^ 2) ^ (k * k) := by
  obtain ⟨B, hB, hh⟩ := historyMoments S A hS hA hSn hi hZ l₀
  let L : ℝ := ∑ π : Finpartition (univ : Finset (Fin k)), ((π.parts.card - 1).factorial : ℝ)
  let A₀ := (1 + B) ^ k + 2 ^ k * (k.factorial : ℝ)
  have hA₀ : 1 ≤ A₀ := by
    unfold A₀
    exact (one_le_pow₀ (le_add_of_nonneg_right hB)).trans (le_add_of_nonneg_right (by positivity))
  refine ⟨L * A₀ ^ k, by unfold L A₀; positivity, fun l hl u j => ?_⟩
  let r := 1 + ‖u‖ ^ 2
  have hr : 1 ≤ r := le_add_of_nonneg_right (sq_nonneg ‖u‖)
  have hD : 1 ≤ A₀ * r ^ k := hA₀.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hr))
  have hb (n : ℕ) (hn : n ≤ k) :
      (B * r) ^ n + 2 ^ n * (n.factorial : ℝ) ≤ A₀ * r ^ k := by
    have h₁ : (B * r) ^ n ≤ ((1 + B) * r) ^ k :=
      (pow_le_pow_left₀ (mul_nonneg hB (by linarith)) (by
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)) _).trans
        (pow_le_pow_right₀ (show 1 ≤ (1 + B) * r from (le_add_of_nonneg_right hB).trans
          (le_mul_of_one_le_right (by linarith) hr)) hn)
    have h₂ : (2 : ℝ) ^ n * (n.factorial : ℝ) ≤ 2 ^ k * (k.factorial : ℝ) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) hn) (by exact_mod_cast Nat.factorial_le hn)
        (Nat.cast_nonneg _) (by positivity)
    rw [mul_pow (1 + B) r] at h₁
    unfold A₀
    rw [add_mul]
    exact add_le_add h₁ (h₂.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr)))
  have hb' := cumulant_bound (laplaceObservable S A) (laplaceObservable_measurable S A hS hA) j hD
    (fun n hn => ⟨(hh l hl u n).1, (hh l hl u n).2.trans (hb n hn)⟩)
  exact hb'.trans_eq (by change L * (A₀ * r ^ k) ^ k = _; rw [mul_pow, ← pow_mul, mul_assoc])

/-- At every finite level the bare mass and the observation field are joint
smooth parameters of the energy. -/
public theorem flowEnergy_mass_field_contDiff (hD : FlowDomain.Stmt) (hs : FirstObservationPosterior.site.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] {g : ℝ} (hg : 0 < g) (m : ℕ) (hm : m ≤ M) :
    ContDiff ℝ ∞ (fun p : ℝ × TorusField (levelSide Q b M m) => flowEnergy b Q M p.1 g m p.2) := by
  let N := levelSide Q b M m
  let I := Unit ⊕ TorusSite N
  obtain ⟨X, _, μ, _, hμ, S, A, J, hS, _, hA, hJ, _, hrep, _⟩ := flowLaplace hD hs b Q M hg m hm
  let Y : I → X → ℝ := laplaceObservable S A
  have hY : ∀ i, Measurable (Y i) := laplaceObservable_measurable S A hS hA
  have he (θ : I → ℝ) (x : X) :
      ∑ i, θ i * Y i x = -θ (.inl ()) * S x + (fun y => θ (.inr y)) ⬝ᵥ A x :=
    laplaceObservable_eval S A θ x
  have hi (θ : I → ℝ) : Integrable (fun x => Real.exp (∑ i, θ i * Y i x)) μ := by
    simp_rw [he]
    exact (hrep _ _).1
  let θ (p : ℝ × TorusField N) : I → ℝ := Sum.elim (fun _ => p.1) p.2
  have hθ : ContDiff ℝ ∞ θ := by
    apply contDiff_pi.mpr
    intro i
    cases i with
    | inl i => exact contDiff_fst
    | inr i => exact (contDiff_apply (𝕜 := ℝ) (n := ∞) ℝ i).comp contDiff_snd
  obtain ⟨hpos, hlog, _⟩ := logLaplaceCumulant X I μ Y hμ hY (absoluteExponential_integrable Y hi hY)
  have hH (p : ℝ × TorusField N) :
      flowEnergy b Q M p.1 g m p.2 = J p.2 - Real.log (∫ x, Real.exp (∑ i, θ p i * Y i x) ∂μ) := by
    have hh := congrArg Real.log (hrep p.1 p.2).2
    have hp := (hpos (θ p)).2
    simp_rw [he] at hp ⊢
    change 0 < ∫ x, Real.exp (-p.1 * S x + p.2 ⬝ᵥ A x) ∂μ at hp
    change flowEnergy b Q M p.1 g m p.2 = J p.2 -
      Real.log (∫ x, Real.exp (-p.1 * S x + p.2 ⬝ᵥ A x) ∂μ)
    rw [Real.log_exp, Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp] at hh
    linarith only [hh]
  simp_rw [hH]
  exact (hJ.comp contDiff_snd).sub (hlog.comp hθ)

/-- The rescaled bare-mass derivative is smooth jointly in the bare mass
and the observation field. -/
public theorem flowEnergy_bareDeriv_contDiff (hD : FlowDomain.Stmt) (hs : FirstObservationPosterior.site.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] {g : ℝ} (hg : 0 < g) (m : ℕ) (hm : m ≤ M) :
    ContDiff ℝ ∞ (fun p : ℝ × TorusField (levelSide Q b M m) =>
      bareDeriv b m (fun l => flowEnergy b Q M l g m) p.1 p.2) := by
  let N := levelSide Q b M m
  let H (p : ℝ × TorusField N) := flowEnergy b Q M p.1 g m p.2
  have hh : ContDiff ℝ ∞ H := flowEnergy_mass_field_contDiff hD hs b Q M hg m hm
  have hderiv (p : ℝ × TorusField N) :
      deriv (fun l => flowEnergy b Q M l g m p.2) p.1 = fderiv ℝ H p (1, 0) := by
    have hc : HasDerivAt (fun l => (l, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (((hh.differentiable (by simp) p).hasFDerivAt).comp_hasDerivAt p.1 hc).deriv
  simp only [bareDeriv, hderiv]
  have hh' : ContDiff ℝ ∞ (fun p => fderiv ℝ H p (1, 0)) :=
    (hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact contDiff_const.mul hh'

/-- At each order at least two, field derivatives of the flow energy and
of its rescaled bare-mass derivative have locally uniform polynomial growth. -/
public theorem flowEnergy_entries_le (hD : FlowDomain.Stmt) (hs : FirstObservationPosterior.site.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] {g : ℝ} (hg : 0 < g) (m : ℕ) (hm : m ≤ M)
    (l₀ : ℝ) (k : ℕ) (hk : 2 ≤ k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ l ∈ Set.Icc (l₀ - 1) (l₀ + 1),
      ∀ (u : TorusField (levelSide Q b M m)) (xs : Fin k → TorusSite (levelSide Q b M m)),
        |derivEntry k (flowEnergy b Q M l g m) u xs| ≤ B * (1 + ‖u‖ ^ 2) ^ ((k + 1) * (k + 1)) ∧
        |derivEntry k (bareDeriv b m (fun a => flowEnergy b Q M a g m) l) u xs| ≤
          B * (1 + ‖u‖ ^ 2) ^ ((k + 1) * (k + 1)) := by
  let N := levelSide Q b M m
  let I := Unit ⊕ TorusSite N
  obtain ⟨X, _, μ, _, hμ, S, A, J, hS, hSn, hA, hJ, ⟨Jm, hJm⟩, hrep, hbound⟩ :=
    flowLaplace hD hs b Q M hg m hm
  let _ : NeZero μ := ⟨hμ⟩
  let Y : I → X → ℝ := laplaceObservable S A
  let K (θ : I → ℝ) := Real.log (∫ x, Real.exp (∑ i, θ i * Y i x) ∂μ)
  let e : I → ℝ := Pi.single (.inl ()) 1
  let L : TorusField N →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi (Sum.elim (fun _ => 0) fun i => ContinuousLinearMap.proj i)
  let θ (l : ℝ) (u : TorusField N) := l • e + L u
  have he (l : ℝ) (u : TorusField N) (x : X) :
      ∑ i, θ l u i * Y i x = -l * S x + u ⬝ᵥ A x := by
    change ∑ i, θ l u i * laplaceObservable S A i x = _
    rw [laplaceObservable_eval]
    simp [θ, L, e]
  have hL (i : TorusSite N) : L (Pi.single i (1 : ℝ)) = Pi.single (.inr i) (1 : ℝ) := by
    funext j
    cases j with
    | inl j => simp [L]
    | inr j =>
      simp only [L, ContinuousLinearMap.pi_apply, Sum.elim_inr, ContinuousLinearMap.proj_apply,
        Pi.single_apply]
      have h : (Sum.inr j : I) = Sum.inr i ↔ j = i := ⟨Sum.inr.inj, congrArg Sum.inr⟩
      split_ifs with h₁ h₂ h₂
      · rfl
      · exact False.elim (h₂ (h.mpr h₁))
      · exact False.elim (h₁ (h.mp h₂))
      · rfl
  have hY := laplaceObservable_measurable S A hS hA
  have hI (p : I → ℝ) : Integrable (fun x => Real.exp (∑ i, p i * Y i x)) μ := by
    change Integrable (fun x => Real.exp (∑ i, p i * laplaceObservable S A i x)) μ
    convert (hrep (p (.inl ())) (fun y => p (.inr y))).1 using 1
    funext x
    rw [laplaceObservable_eval S A p x]
  obtain ⟨hZ, hK, hcum⟩ := logLaplaceCumulant X I μ Y hμ hY (absoluteExponential_integrable Y hI hY)
  have hH (l : ℝ) (u : TorusField N) : flowEnergy b Q M l g m u = J u - K (θ l u) := by
    have hh := congrArg Real.log (hrep l u).2
    have hp := (hZ (θ l u)).2
    simp_rw [he] at hp
    rw [Real.log_exp, Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp] at hh
    unfold K
    simp_rw [he]
    linarith only [hh]
  have hKentry (l : ℝ) (u : TorusField N) (xs : Fin k → TorusSite N) :
      iteratedFDeriv ℝ k (fun v => K (θ l v)) u (fun i => Pi.single (xs i) 1) =
        iteratedFDeriv ℝ k K (θ l u) (fun i => Pi.single (Sum.inr (xs i) : I) 1) := by
    change iteratedFDeriv ℝ k ((fun p => K (l • e + p)) ∘ L) u _ = _
    rw [L.iteratedFDeriv_comp_right (by fun_prop) u (show k ≤ (∞ : ℕ∞ω) by simp)]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hL,
      iteratedFDeriv_comp_add_left]
    rfl
  let K₁ (p : I → ℝ) := (fderiv ℝ K p) e
  have hK' : ContDiff ℝ ∞ (fderiv ℝ K) := hK.fderiv_right (by simp)
  have hK₁ : ContDiff ℝ ∞ K₁ := hK'.clm_apply contDiff_const
  have hmass (l : ℝ) (u : TorusField N) :
      HasDerivAt (fun a => flowEnergy b Q M a g m u) (-K₁ (θ l u)) l := by
    have hθ : HasDerivAt (fun a => θ a u) e l := by
      simpa only [θ, id_eq, one_smul] using ((hasDerivAt_id l).smul_const e).add_const (L u)
    have h := ((hK.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt l hθ
    simp_rw [hH]
    exact h.const_sub (J u)
  have hK₁entry (l : ℝ) (u : TorusField N) (xs : Fin k → TorusSite N) :
      iteratedFDeriv ℝ k (fun v => K₁ (θ l v)) u (fun i => Pi.single (xs i) 1) =
        iteratedFDeriv ℝ (k + 1) K (θ l u)
          (fun i => Pi.single (Fin.snoc (α := fun _ => I) (fun j => Sum.inr (xs j)) (Sum.inl ()) i) 1) := by
    change iteratedFDeriv ℝ k ((fun p => K₁ (l • e + p)) ∘ L) u _ = _
    rw [L.iteratedFDeriv_comp_right (by fun_prop) u (show k ≤ (∞ : ℕ∞ω) by simp)]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hL,
      iteratedFDeriv_comp_add_left]
    rw [iteratedFDeriv_clm_apply_const_apply hK' (by simp)]
    rw [iteratedFDeriv_succ_apply_right]
    congr 2
    · funext i
      simp only [Fin.init, Fin.snoc_castSucc]
    · simp only [Fin.snoc_last, e]
  obtain ⟨C, hC, hcm⟩ := historyCumulants S A hS hA hSn (fun l u => (hrep l u).1) hbound l₀ k
  obtain ⟨D, hD', hdm⟩ := historyCumulants S A hS hA hSn (fun l u => (hrep l u).1) hbound l₀ (k + 1)
  obtain ⟨Jb, hJb⟩ := Entry.siteEnergy_iteratedFDeriv_bound Jm
    (v := fun _ => 0) contDiff_const hk 0 le_rfl (fun z => by
      simp only [show (fun _ : ℝ => (0 : ℝ)) = 0 from rfl, iteratedDeriv_const_zero, abs_zero, le_refl])
  let c : ℝ := -(((b : ℝ) ^ m)⁻¹ ^ 2)
  let A₀ := |Jb| + C
  let B := A₀ + |c| * D
  refine ⟨B, by unfold B A₀; positivity, fun l hl u xs => ⟨?_, ?_⟩⟩
  · let r := 1 + ‖u‖ ^ 2
    have hr : 1 ≤ r := le_add_of_nonneg_right (sq_nonneg _)
    have hJ' : |derivEntry k J u xs| ≤ |Jb| := by
      rw [derivEntry, ← Real.norm_eq_abs]
      refine ((iteratedFDeriv ℝ k J u).le_opNorm _).trans ?_
      have hv : (∏ i : Fin k, ‖(Pi.single (xs i) (1 : ℝ) : TorusField N)‖) = 1 := by
        simp only [Pi.norm_single, norm_one, prod_const_one]
      rw [hv, mul_one, hJm]
      exact (hJb u).trans (le_abs_self _)
    have hval : |iteratedFDeriv ℝ k (fun v => K (θ l v)) u (fun i => Pi.single (xs i) 1)| ≤
        C * r ^ (k * k) := by
      rw [hKentry, (hcum k (θ l u) _ (by omega)).2]
      simp_rw [he]
      exact hcm l hl u _
    have hK' : ContDiffAt ℝ k (fun v => K (θ l v)) u :=
      ((hK.comp (by unfold θ; fun_prop)).of_le (show k ≤ (∞ : ℕ∞ω) by simp)).contDiffAt
    rw [show flowEnergy b Q M l g m = (fun v => J v - K (θ l v)) from funext (hH l)]
    rw [derivEntry, fun_iteratedFDeriv_sub_apply (hJ.of_le (by simp)).contDiffAt hK']
    refine (abs_sub _ _).trans (add_le_add hJ' hval) |>.trans ?_
    have hpow : r ^ (k * k) ≤ r ^ ((k + 1) * (k + 1)) :=
      pow_le_pow_right₀ hr (Nat.mul_le_mul (Nat.le_succ k) (Nat.le_succ k))
    change |Jb| + C * r ^ (k * k) ≤ B * r ^ ((k + 1) * (k + 1))
    unfold B A₀
    rw [add_mul, add_mul]
    exact (add_le_add (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hr))
      (mul_le_mul_of_nonneg_left hpow hC)).trans (le_add_of_nonneg_right (by positivity))
  · have hfun : bareDeriv b m (fun a => flowEnergy b Q M a g m) l =
        fun v => c • K₁ (θ l v) := by
      funext v
      rw [bareDeriv, (hmass l v).deriv, smul_eq_mul]
      unfold c
      ring
    have hv : ContDiffAt ℝ k (fun v => K₁ (θ l v)) u :=
      ((hK₁.comp (by unfold θ; fun_prop)).of_le (show k ≤ (∞ : ℕ∞ω) by simp)).contDiffAt
    rw [hfun, derivEntry, iteratedFDeriv_const_smul_apply' hv, _root_.smul_apply, hK₁entry, smul_eq_mul,
      (hcum (k + 1) (θ l u) _ (by omega)).2, abs_mul]
    simp_rw [he]
    exact (mul_le_mul_of_nonneg_left (hdm l hl u _) (abs_nonneg _)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) hC)) (by positivity))

end Phi44.Proofs
