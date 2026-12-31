module

public import Phi44Eps.Defs.S5.Volume
public import Mathlib.Algebra.MvPolynomial.Eval
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Sources.Box
import Phi44Eps.Proofs.S5.Sources.Local
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Local convergence: polynomials, exponentials with a bounded source, iterated limits

* `expBounded_eval`: a polynomial in finitely many spins grows at most exponentially.
* `eventually_exp_uniform`: under local convergence the means of `e^{⟨t,φ⟩}` converge uniformly for `t` in a bounded set. This replaces the power series in the proof of Lemma 15.1
  (`paper/phi44eps.tex`, line 5474).
* `convergesLocally_curry`: an iterated local limit is a local limit along the iterated filter.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LocalLimits

private theorem isLocal_add {X : Type*} {F G : (X → ℝ) → ℝ} (hF : GrowingSource.IsLocal F) (hG : GrowingSource.IsLocal G) : GrowingSource.IsLocal fun φ => F φ + G φ := by
  classical
  obtain ⟨cF, s, C, dF, hC, bF⟩ := hF
  obtain ⟨cG, t, D, dG, hD, bG⟩ := hG
  refine ⟨cF.add cG, s ∪ t, C + D, fun φ φ' h => ?_, by positivity, fun φ => ?_⟩
  · exact congrArg₂ (· + ·) (dF φ φ' fun x hx => h x (mem_union_left t hx)) (dG φ φ' fun x hx => h x (mem_union_right s hx))
  have h1 : ∑ x ∈ s, |φ x| ≤ ∑ x ∈ s ∪ t, |φ x| := sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => abs_nonneg _
  have h2 : ∑ x ∈ t, |φ x| ≤ ∑ x ∈ s ∪ t, |φ x| := sum_le_sum_of_subset_of_nonneg subset_union_right fun _ _ _ => abs_nonneg _
  have h3 : 0 ≤ ∑ x ∈ s ∪ t, |φ x| := sum_nonneg fun _ _ => abs_nonneg _
  have e1 : Real.exp (C * ∑ x ∈ s, |φ x|) ≤ Real.exp ((C + D) * ∑ x ∈ s ∪ t, |φ x|) :=
    Real.exp_le_exp.2 (mul_le_mul (by linarith) h1 (sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
  have e2 : Real.exp (D * ∑ x ∈ t, |φ x|) ≤ Real.exp ((C + D) * ∑ x ∈ s ∪ t, |φ x|) :=
    Real.exp_le_exp.2 (mul_le_mul (by linarith) h2 (sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
  calc |F φ + G φ| ≤ |F φ| + |G φ| := abs_add_le _ _
    _ ≤ C * Real.exp (C * ∑ x ∈ s, |φ x|) + D * Real.exp (D * ∑ x ∈ t, |φ x|) := add_le_add (bF φ) (bG φ)
    _ ≤ C * Real.exp ((C + D) * ∑ x ∈ s ∪ t, |φ x|) + D * Real.exp ((C + D) * ∑ x ∈ s ∪ t, |φ x|) :=
        add_le_add (mul_le_mul_of_nonneg_left e1 hC) (mul_le_mul_of_nonneg_left e2 hD)
    _ = _ := by ring

/-- A polynomial in finitely many spins is continuous and grows at most exponentially. -/
theorem expBounded_eval {ι : Type*} [Fintype ι] (f : MvPolynomial ι ℝ) : Continuous (fun z : ι → ℝ => MvPolynomial.eval z f) ∧ ExpBounded fun z : ι → ℝ => MvPolynomial.eval z f := by
  have h : GrowingSource.IsLocal fun z : ι → ℝ => MvPolynomial.eval z f := by
    induction f using MvPolynomial.induction_on with
    | C a => simpa only [MvPolynomial.eval_C] using GrowingSource.isLocal_const a
    | add p q hp hq => simpa only [map_add] using isLocal_add hp hq
    | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.mul (GrowingSource.isLocal_apply i)
  exact ⟨h.continuous, h.expBounded⟩

/-! ### Exponentials, uniformly in the source -/

private theorem abs_exp_sub_exp_le (a b : ℝ) : |Real.exp a - Real.exp b| ≤ |a - b| * Real.exp (|a| + |b|) := by
  have key : ∀ a b : ℝ, b ≤ a → |Real.exp a - Real.exp b| ≤ |a - b| * Real.exp (|a| + |b|) := fun a b h => by
    have h1 := Real.add_one_le_exp (b - a)
    have h2 : Real.exp b = Real.exp a * Real.exp (b - a) := by rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp a ≤ Real.exp (|a| + |b|) := Real.exp_le_exp.2 (by linarith [le_abs_self a, abs_nonneg b])
    rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    calc Real.exp a - Real.exp b ≤ (a - b) * Real.exp a := by rw [h2]; nlinarith only [h1, Real.exp_pos a]
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 h)
  rcases le_total b a with h | h
  · exact key a b h
  · rw [abs_sub_comm, abs_sub_comm a, add_comm]
    exact key b a h

private theorem abs_linear_le {ι : Type*} [Fintype ι] {t : ι → ℝ} {K : ℝ} (ht : ∀ i, |t i| ≤ K) (z : ι → ℝ) : |∑ i, t i * z i| ≤ K * ∑ i, |z i| := by
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (ht i) (abs_nonneg _)

private theorem abs_exp_linear_sub_le {ι : Type*} [Fintype ι] {t u : ι → ℝ} {K δ : ℝ} (ht : ∀ i, |t i| ≤ K) (hu : ∀ i, |u i| ≤ K) (hδ : 0 ≤ δ)
    (h : ∀ i, |t i - u i| ≤ δ) (z : ι → ℝ) :
    |Real.exp (∑ i, t i * z i) - Real.exp (∑ i, u i * z i)| ≤ δ * Real.exp ((2 * K + 1) * ∑ i, |z i|) := by
  set S := ∑ i, |z i|
  have hS : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  have h1 : |∑ i, t i * z i - ∑ i, u i * z i| ≤ δ * S := by
    rw [← sum_sub_distrib]
    simpa only [← sub_mul] using abs_linear_le h z
  calc _ ≤ |∑ i, t i * z i - ∑ i, u i * z i| * Real.exp (|∑ i, t i * z i| + |∑ i, u i * z i|) := abs_exp_sub_exp_le _ _
    _ ≤ δ * Real.exp S * Real.exp (2 * K * S) := by
        refine mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp S]) hδ)) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
        linarith [abs_linear_le ht z, abs_linear_le hu z]
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- **Uniform convergence of the exponential moments** for sources in a bounded set. -/
theorem eventually_exp_uniform {ι : Type*} {l : Filter ι} {μ : ι → Measure Field} {ν : Measure Field} (h : ConvergesLocally μ l ν) (s : Finset Site) (M : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ∀ t : s → ℝ, (∀ x, |t x| ≤ M) → Integrable (fun φ => Real.exp (∑ x, t x * restrictTo s φ x)) (μ i) ∧
      |∫ φ, Real.exp (∑ x, t x * restrictTo s φ x) ∂μ i - ∫ φ, Real.exp (∑ x, t x * restrictTo s φ x) ∂ν| ≤ η := by
  set K := |M|
  let E : (s → ℝ) → ℝ := fun z => Real.exp ((2 * K + 1) * ∑ x, |z x|)
  obtain ⟨hE1, hE2, hE3⟩ := h s E (by fun_prop) (Sources.expBounded_exp_abs _)
  set A := ∫ φ, E (restrictTo s φ) ∂ν
  have hA : 0 ≤ A := integral_nonneg fun _ => (Real.exp_pos _).le
  have hlin (t : s → ℝ) : Continuous (fun z : s → ℝ => Real.exp (∑ x, t x * z x)) := by fun_prop
  have hbd {t : s → ℝ} (ht : ∀ x, |t x| ≤ M) (z : s → ℝ) : ‖Real.exp (∑ x, t x * z x)‖ ≤ E z := by
    have hS : 0 ≤ ∑ x, |z x| := sum_nonneg fun _ _ => abs_nonneg _
    rw [Real.norm_eq_abs, Real.abs_exp]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ((abs_linear_le (fun x => (ht x).trans (le_abs_self M)) z).trans (mul_le_mul_of_nonneg_right ?_ hS)))
    linarith [abs_nonneg M]
  have hint {ρ : Measure Field} (hρ : Integrable (fun φ => E (restrictTo s φ)) ρ) {t : s → ℝ} (ht : ∀ x, |t x| ≤ M) :
      Integrable (fun φ => Real.exp (∑ x, t x * restrictTo s φ x)) ρ :=
    hρ.mono' ((hlin t).comp (Sources.continuous_restrictTo s)).measurable.aestronglyMeasurable (ae_of_all _ fun φ => hbd ht _)
  -- a finite net of the bounded set
  set δ := η / (3 * (A + 1))
  have hδ : 0 < δ := by positivity
  let T : Set (s → ℝ) := {t | ∀ x, |t x| ≤ M}
  have hT : IsCompact T := by
    have he : T = Set.univ.pi fun _ => Set.Icc (-M) M := by
      ext t
      simp only [T, Set.mem_ofPred_eq, abs_le, Set.mem_univ_pi, Set.mem_Icc]
    rw [he]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨N, hNT, hNf, hN⟩ := hT.finite_cover_balls hδ
  have hstep {ρ : Measure Field} (hρ : Integrable (fun φ => E (restrictTo s φ)) ρ) (hρA : ∫ φ, E (restrictTo s φ) ∂ρ ≤ A + 1) {t u : s → ℝ} (ht : t ∈ T) (hu : u ∈ T)
      (htu : t ∈ Metric.ball u δ) :
      |∫ φ, Real.exp (∑ x, t x * restrictTo s φ x) ∂ρ - ∫ φ, Real.exp (∑ x, u x * restrictTo s φ x) ∂ρ| ≤ η / 3 := by
    rw [← integral_sub (hint hρ ht) (hint hρ hu), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hρ.const_mul δ) (ae_of_all _ fun φ => ?_)).trans ?_
    · refine abs_exp_linear_sub_le (fun x => (ht x).trans (le_abs_self M)) (fun x => (hu x).trans (le_abs_self M)) hδ.le (fun x => ?_) _
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist t u x).trans (Metric.mem_ball.1 htu).le
    · rw [integral_const_mul]
      calc δ * ∫ φ, E (restrictTo s φ) ∂ρ ≤ δ * (A + 1) := mul_le_mul_of_nonneg_left hρA hδ.le
        _ = η / 3 := by simp only [δ]; field_simp
  have hnet : ∀ᶠ i in l, ∀ u ∈ N, |∫ φ, Real.exp (∑ x, u x * restrictTo s φ x) ∂μ i - ∫ φ, Real.exp (∑ x, u x * restrictTo s φ x) ∂ν| ≤ η / 3 := by
    refine (hNf.eventually_all).2 fun u _ => ?_
    filter_upwards [Metric.tendsto_nhds.1 (h s _ (hlin u) (Sources.expBounded_exp_linear u)).2.2 (η / 3) (by positivity)] with i hi
    exact hi.le
  filter_upwards [hE2, hE3.eventually_le_const (lt_add_one A), hnet] with i h1 h2 h3 t ht
  refine ⟨hint h1 ht, ?_⟩
  obtain ⟨u, hu, htu⟩ := Set.mem_iUnion₂.1 (hN ht)
  have e1 := abs_le.1 (hstep h1 h2 ht (hNT hu) htu)
  have e2 := abs_le.1 (hstep hE1 (lt_add_one A).le ht (hNT hu) htu)
  have e3 := abs_le.1 (h3 u hu)
  rw [abs_le]
  constructor <;> linarith only [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

/-! ### Iterated limits -/

theorem tendsto_curry {α β : Type*} {l : Filter α} {l' : Filter β} {f : α × β → ℝ} {a : α → ℝ} {b : ℝ} (h : ∀ᶠ x in l, Tendsto (fun y => f (x, y)) l' (𝓝 (a x)))
    (ha : Tendsto a l (𝓝 b)) : Tendsto f (l.curry l') (𝓝 b) := by
  refine Metric.tendsto_nhds.2 fun η hη => eventually_curry_iff.2 ?_
  filter_upwards [h, Metric.tendsto_nhds.1 ha (η / 2) (half_pos hη)] with x hx hx'
  filter_upwards [Metric.tendsto_nhds.1 hx (η / 2) (half_pos hη)] with y hy
  exact (dist_triangle _ (a x) _).trans_lt (by linarith)

/-- An iterated local limit is a local limit along the iterated filter. -/
theorem convergesLocally_curry {α β : Type*} {l : Filter α} {l' : Filter β} {μ : α × β → Measure Field} {ν : α → Measure Field} {ν' : Measure Field}
    (h : ∀ᶠ x in l, ConvergesLocally (fun y => μ (x, y)) l' (ν x)) (h' : ConvergesLocally ν l ν') : ConvergesLocally μ (l.curry l') ν' := by
  intro s F hF hb
  refine ⟨(h' s F hF hb).1, eventually_curry_iff.2 (h.mono fun x hx => (hx s F hF hb).2.1), ?_⟩
  exact tendsto_curry (h.mono fun x hx => (hx s F hF hb).2.2) (h' s F hF hb).2.2

end Phi44Eps.Proofs.LocalLimits
