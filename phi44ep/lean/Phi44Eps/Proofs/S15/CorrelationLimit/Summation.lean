module

public import Phi44Eps.Proofs.S15.CorrelationLimit.Limit
import Phi44Eps.Proofs.S15.CorrelationLimit.Kernel
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The response kernels converge in `ℓ¹`

At every time `t > 0` the sum over the torus of the differences of `-∂ₜ 𝔼[φ(0,0) φ(t,x)]` tends to zero (`IsCorrLimit.tendsto_sum`): the sum over a finite set converges, and the tails are small by e.vol.tangent, uniformly in
the torus. The sum is at most two, so dominated convergence in `t` gives the convergence of the response kernels (`IsCorrLimit.tendsto_response`; `paper/phi44eps.tex`, Steps 2 and 3 of the proof of Lemma 15.7). The paper splits
the integral at a time `T` instead.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.CorrelationLimit

variable {ε m : ℝ} {g : ℝ≥0∞} {C : ∀ q : ℝ × ℕ+, TorusSite q.2 → TorusSite q.2 → ℝ → ℝ} {c : Site → Site → ℝ → ℝ} {l : Filter (ℝ × ℕ+)}

/-- The sum over the torus of the differences at the time `t`. -/
private noncomputable def gap (C : ∀ q : ℝ × ℕ+, TorusSite q.2 → TorusSite q.2 → ℝ → ℝ) (c : Site → Site → ℝ → ℝ) (q : ℝ × ℕ+) (t : ℝ) : ℝ :=
  ∑ x, |-deriv (C q 0 x) t - -deriv (c 0 (torusRep x)) t|

private theorem gap_nonneg (C : ∀ q : ℝ × ℕ+, TorusSite q.2 → TorusSite q.2 → ℝ → ℝ) (c : Site → Site → ℝ → ℝ) (q : ℝ × ℕ+) (t : ℝ) : 0 ≤ gap C c q t :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem sum_rep_le {n : ℕ} [NeZero n] {f : Site → ℝ} {B : ℝ} {p : Site → Prop} [DecidablePred p] (hf : ∀ S : Finset Site, (∀ y ∈ S, p y) → ∑ y ∈ S, f y ≤ B) :
    ∑ x : TorusSite n with p (torusRep x), f (torusRep x) ≤ B := by
  classical
  rw [← Finset.sum_image (f := f) (g := torusRep) fun x _ y _ hxy => FiniteSet.torusRep_injective hxy]
  refine hf _ fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  exact (Finset.mem_filter.1 hx).2

namespace IsCorrLimit

private theorem gap_le [l.NeBot] (h : IsCorrLimit ε g m C c l) (q : ℝ × ℕ+) {t : ℝ} (ht : 0 < t) : gap C c q t ≤ 2 := by
  have h1 := (h.torus q).sum_le 0 t ht
  have h2 := sum_rep_le (n := q.2) (f := fun y => -_root_.deriv (c 0 y) t) (p := fun _ => True) fun S _ => h.sum_le 0 ht S
  rw [Finset.filter_true] at h2
  calc gap C c q t ≤ ∑ x, (-_root_.deriv (C q 0 x) t + -_root_.deriv (c 0 (torusRep x)) t) := Finset.sum_le_sum fun x _ => by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_of_nonneg ((h.torus q).nonneg 0 x t ht), abs_of_nonneg (h.nonneg 0 _ ht)]
    _ ≤ 2 := by
        rw [Finset.sum_add_distrib]
        linarith only [h1, h2]

/-- At every time the derivatives converge in `ℓ¹`. -/
private theorem tendsto_gap [l.NeBot] (h : IsCorrLimit ε g m C c l) (hε : 0 ≤ ε) {t : ℝ} (ht : 0 < t) : Tendsto (fun q => gap C c q t) l (𝓝 0) := by
  classical
  let F : ℝ → ℝ := fun s => Real.exp (-t * s ^ (alphaExp ε / 2))
  have hF : ContinuousOn F (Set.Ici 0) := ((Real.continuous_rpow_const (by unfold alphaExp; positivity)).const_mul (-t)).rexp.continuousOn
  have hker (q : ℝ × ℕ+) (x : TorusSite q.2) : -_root_.deriv (C q 0 x) t ≤ Real.exp (-q.1 * t) * torusLaplaceKernel q.2 F x := by
    have h1 := (h.torus q).le_kernel x 0 t ht
    rwa [(h.torus q).symm, sub_zero] at h1
  have hF0 (n : ℕ+) (x : TorusSite n) : 0 ≤ torusLaplaceKernel n F x :=
    nonneg_of_mul_nonneg_right (((h.torus (0, n)).nonneg 0 x t ht).trans (hker (0, n) x)) (Real.exp_pos _)
  have hs : Summable fun y => -_root_.deriv (c 0 y) t := summable_of_sum_le (fun y => h.nonneg 0 y ht) (h.sum_le 0 ht)
  set E := Real.exp (-m * t) + 1 with hE
  have hE0 : 0 < E := by positivity
  have hmass : ∀ᶠ q in l, Real.exp (-q.1 * t) ≤ E := ((h.mass.neg.mul_const t).rexp.eventually_lt_const (lt_add_one _)).mono fun q hq => hq.le
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun q => ha.trans_le (gap_nonneg C c q t), fun η hη => ?_⟩
  obtain ⟨S₁, hS₁⟩ := exists_tail_le hF hF0 (by positivity : 0 < η / (4 * E))
  obtain ⟨S₂, hS₂⟩ := summable_iff_vanishing_norm.1 hs (η / 4) (by positivity)
  let S := S₁ ∪ S₂
  have hfin : Tendsto (fun q => ∑ y ∈ S, |-_root_.deriv (C q (torusProj q.2 0) (torusProj q.2 y)) t - -_root_.deriv (c 0 y) t|) l (𝓝 0) := by
    have h1 := tendsto_finsetSum S fun y _ => ((h.deriv 0 y ht).2.neg.sub (tendsto_const_nhds (x := -_root_.deriv (c 0 y) t))).abs
    simpa only [sub_self, abs_zero, Finset.sum_const_zero] using h1
  filter_upwards [hmass, h.side.eventually (eventually_cube S), h.side.eventually (hS₁ S Finset.subset_union_left), hfin.eventually_lt_const (by positivity : (0 : ℝ) < η / 4)]
    with q h1 h2 h3 h4
  rw [gap, ← Finset.sum_filter_add_sum_filter_not Finset.univ fun x => torusRep x ∈ S]
  have h5 : ∑ x with torusRep x ∈ S, |-_root_.deriv (C q 0 x) t - -_root_.deriv (c 0 (torusRep x)) t| < η / 4 := by
    rw [sum_rep_mem h2 fun x => |-_root_.deriv (C q 0 x) t - -_root_.deriv (c 0 (torusRep x)) t|]
    refine lt_of_eq_of_lt (Finset.sum_congr rfl fun y hy => ?_) h4
    have h6 : torusRep (torusProj q.2 y) = y := h2 y hy
    rw [h6, FiniteSet.torusProj_zero]
  have h6 : ∑ x with torusRep x ∉ S, |-_root_.deriv (C q 0 x) t - -_root_.deriv (c 0 (torusRep x)) t| ≤ E * (η / (4 * E)) + η / 4 := by
    calc _ ≤ ∑ x with torusRep x ∉ S, (E * torusLaplaceKernel q.2 F x + -_root_.deriv (c 0 (torusRep x)) t) := Finset.sum_le_sum fun x _ => by
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg ((h.torus q).nonneg 0 x t ht), abs_of_nonneg (h.nonneg 0 _ ht)]
          exact add_le_add_left ((hker q x).trans (mul_le_mul_of_nonneg_right h1 (hF0 _ x))) _
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          refine add_le_add (mul_le_mul_of_nonneg_left h3 hE0.le) (sum_rep_le (f := fun y => -_root_.deriv (c 0 y) t) (p := fun y => y ∉ S) fun T hT => ?_)
          exact (le_abs_self _).trans (hS₂ T (Finset.disjoint_left.2 fun y hy hy' => hT y hy (Finset.mem_union_right _ hy'))).le
  have h7 : E * (η / (4 * E)) = η / 4 := by field_simp
  rw [h7] at h6
  linarith only [h5, h6, hη]

theorem measurable_integrand (κ : ℝ) (f : ℝ → ℝ) : Measurable fun t : ℝ => Real.exp (-κ * t) * -_root_.deriv f t :=
  (by fun_prop : Measurable fun t : ℝ => Real.exp (-κ * t)).mul (measurable_deriv _).neg

theorem integrableOn_of_le {κ : ℝ} (hκ : 0 < κ) {f : ℝ → ℝ} (hf : ∀ t, 0 < t → |_root_.deriv f t| ≤ 1) : IntegrableOn (fun t => Real.exp (-κ * t) * -_root_.deriv f t) (Set.Ioi 0) := by
  refine (exp_neg_integrableOn_Ioi 0 hκ).mono' (measurable_integrand κ f).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_))
  rw [norm_mul, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (hf t ht)

theorem le_one [l.NeBot] (h : IsCorrLimit ε g m C c l) (x y : Site) {t : ℝ} (ht : 0 < t) : |_root_.deriv (c x y) t| ≤ 1 := by
  rw [abs_of_nonpos (neg_nonneg.1 (h.nonneg x y ht))]
  simpa using h.sum_le x ht {y}

/-- **The response kernels converge in `ℓ¹`.** -/
theorem tendsto_response [l.NeBot] (h : IsCorrLimit ε g m C c l) (hε : 0 ≤ ε) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun q => ∑ x, |(∫ t in Set.Ioi (0 : ℝ), Real.exp (-κ * t) * -_root_.deriv (C q 0 x) t) - ∫ t in Set.Ioi (0 : ℝ), Real.exp (-κ * t) * -_root_.deriv (c 0 (torusRep x)) t|) l
      (𝓝 0) := by
  obtain ⟨l', hl', hle, h'⟩ := h.exists_countable
  have hne : l'.NeBot := neBot_of_le hle
  refine Tendsto.mono_left ?_ hle
  have hm (q : ℝ × ℕ+) : Measurable fun t => Real.exp (-κ * t) * gap C c q t := by
    refine (by fun_prop : Measurable fun t : ℝ => Real.exp (-κ * t)).mul (Finset.measurable_fun_sum _ fun x _ => ?_)
    exact continuous_abs.measurable.comp ((measurable_deriv _).neg.sub (measurable_deriv _).neg)
  have hexp := (exp_neg_integrableOn_Ioi 0 hκ).mul_const (2 : ℝ)
  have hb (q : ℝ × ℕ+) : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), ‖Real.exp (-κ * t) * gap C c q t‖ ≤ Real.exp (-κ * t) * 2 := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (gap_nonneg C c q t))]
    exact mul_le_mul_of_nonneg_left (h.gap_le q ht) (Real.exp_pos _).le
  have hlim : Tendsto (fun q => ∫ t in Set.Ioi (0 : ℝ), Real.exp (-κ * t) * gap C c q t) l' (𝓝 (∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun q => (hm q).aestronglyMeasurable) (.of_forall hb) hexp ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_))
    simpa only [mul_zero] using (h'.tendsto_gap hε ht).const_mul (Real.exp (-κ * t))
  rw [integral_zero] at hlim
  refine squeeze_zero (fun q => Finset.sum_nonneg fun x _ => abs_nonneg _) (fun q => ?_) hlim
  have h1 (x : TorusSite q.2) := integrableOn_of_le hκ fun t ht => (h.torus q).le_one 0 x ht
  have h2 (x : TorusSite q.2) := integrableOn_of_le hκ fun t ht => h.le_one 0 (torusRep x) ht
  have h3 (x : TorusSite q.2) : IntegrableOn (fun t => |Real.exp (-κ * t) * -_root_.deriv (C q 0 x) t - Real.exp (-κ * t) * -_root_.deriv (c 0 (torusRep x)) t|) (Set.Ioi 0) := ((h1 x).sub (h2 x)).abs
  calc _ ≤ ∑ x : TorusSite q.2, ∫ t in Set.Ioi (0 : ℝ), |Real.exp (-κ * t) * -_root_.deriv (C q 0 x) t - Real.exp (-κ * t) * -_root_.deriv (c 0 (torusRep x)) t| :=
        Finset.sum_le_sum fun x _ => by
          rw [← integral_sub (h1 x) (h2 x)]
          exact abs_integral_le_integral_abs
    _ = _ := by
        rw [← integral_finsetSum _ fun x _ => h3 x]
        refine integral_congr_ae (.of_forall fun t => ?_)
        simp only [gap, Finset.mul_sum, ← mul_sub, abs_mul, Real.abs_exp]

end IsCorrLimit

end Phi44Eps.Proofs.CorrelationLimit
