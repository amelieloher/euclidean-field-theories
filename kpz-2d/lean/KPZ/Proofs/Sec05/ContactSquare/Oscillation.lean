module

public import KPZ.Statements.Sec05.Contacts
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Oscillation for limits of finite sums of contact solutions

For the cylinder in Step 2 of the proof of Proposition 5.13, one may apply the two-contact
estimate to finite sums of lifted kernels, then take the pointwise limit.
Nonnegative summands allow a bound for the full sum to control each finite sum.
-/

open Filter Laplacian
open scoped Topology

namespace KPZ.ContactSquare

private theorem update_smooth {k : ℕ} (y : Fin k → Plane) (j : Fin k) :
    ContDiff ℝ 2 (Function.update y j) := by
  refine contDiff_pi.mpr fun i => ?_
  by_cases h : i = j
  · subst i
    simp only [Function.update_self]
    exact contDiff_id
  · simpa only [Function.update_of_ne h] using
      (contDiff_const : ContDiff ℝ 2 (fun _ : Plane => y i))

private theorem contactOperator_add {η : Mollifier} {d v : ℝ} {k i : ℕ}
    {G H : ℝ × (Fin k → Plane) × Plane × Plane → ℝ} {t : ℝ}
    (p : (Fin k → Plane) × Plane × Plane)
    (hG : ContDiff ℝ 2 fun x => G (t, x)) (hH : ContDiff ℝ 2 fun x => H (t, x)) :
    contactOperator η d v i (G + H) t p =
      contactOperator η d v i G t p + contactOperator η d v i H t p := by
  have hY (j : Fin k) : ContDiff ℝ 2 (fun y : Plane => (Function.update p.1 j y, p.2)) :=
    (update_smooth p.1 j).prodMk contDiff_const
  have hz : ContDiff ℝ 2 (fun z : Plane => (p.1, z, p.2.2)) :=
    contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  have hz' : ContDiff ℝ 2 (fun z' : Plane => (p.1, p.2.1, z')) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have h (f : Plane → (Fin k → Plane) × Plane × Plane) (hf : ContDiff ℝ 2 f) (x : Plane) :
      Δ (fun u => (G + H) (t, f u)) x =
        Δ (fun u => G (t, f u)) x + Δ (fun u => H (t, f u)) x :=
    (hG.comp hf).contDiffAt.laplacian_add (hH.comp hf).contDiffAt
  have h₁ (j : Fin k) := h (fun y => (Function.update p.1 j y, p.2)) (hY j) (p.1 j)
  have h₂ := h (fun z => (p.1, z, p.2.2)) hz p.2.1
  have h₃ := h (fun z => (p.1, p.2.1, z)) hz' p.2.2
  simp only [Pi.add_apply] at h₁ h₂ h₃
  simp only [contactOperator, Pi.add_apply, h₁, h₂, h₃, mul_add, Finset.sum_add_distrib]
  ring

private theorem contactOperator_sum {η : Mollifier} {d v : ℝ} {k i : ℕ}
    {ι : Type*} (F : ι → ℝ × (Fin k → Plane) × Plane × Plane → ℝ)
    (s : Finset ι) {t : ℝ} (p : (Fin k → Plane) × Plane × Plane)
    (hF : ∀ a ∈ s, ContDiff ℝ 2 fun x => F a (t, x)) :
    contactOperator η d v i (fun q => ∑ a ∈ s, F a q) t p =
      ∑ a ∈ s, contactOperator η d v i (F a) t p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contactOperator, InnerProductSpace.laplacian_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [show (fun q => F a q + ∑ b ∈ s, F b q) =
      F a + (fun q => ∑ b ∈ s, F b q) from rfl, contactOperator_add, ih]
    · exact fun b hb => hF b (Finset.mem_insert_of_mem hb)
    · exact hF a (Finset.mem_insert_self _ _)
    · exact ContDiff.sum fun b hb => hF b (Finset.mem_insert_of_mem hb)

private theorem bounded_image_of_abs {E : Type*} {K : Set E} {f : E → ℝ} {M : ℝ}
    (hf : ∀ x ∈ K, |f x| ≤ M) : Bornology.IsBounded (f '' K) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simpa only [Real.norm_eq_abs] using hf x hx

/-- A pointwise sum of nonnegative classical solutions inherits the two-contact oscillation
estimate when the full sum and its profile quotient are bounded on the larger cylinder. -/
public theorem tsum_contact_oscillation
    (hcontacts : TwoContacts.Stmt) (η : Mollifier) (k : ℕ) :
    ∃ u₀ ω C : ℝ, 0 < u₀ ∧ 0 < ω ∧ 0 ≤ C ∧
    ∀ d v : ℝ, WeakCoupling η u₀ d v → ∀ χ : Plane → ℝ, IsDiskProfile η d v χ →
    ∀ s r : ℝ, 0 < s → s ≤ r → r ≤ 1 / 16 → ∀ i : ℕ, i ≤ k → ∀ y₀ : Fin k → Plane,
    ∀ (ι : Type) (F : ι → ℝ × (Fin k → Plane) × Plane × Plane → ℝ),
    (∀ a, ContinuousOn (F a) (contactCylinder r y₀)) →
    (∀ a t, t ∈ Set.Ioo (-r ^ 2) 0 →
      ContDiff ℝ 2 (fun p => F a (t, p))) →
    (∀ a t, t ∈ Set.Ioo (-r ^ 2) 0 → ∀ p ∈ contactBalls r y₀,
      HasDerivAt (fun t' => F a (t', p)) (contactOperator η d v i (F a) t p) t) →
    ∀ B M : ℝ, 0 ≤ M →
    (∀ q ∈ contactCylinder r y₀, Summable (fun a => F a q) ∧
      (∀ a, 0 ≤ F a q) ∧ (∑' a, F a q) ≤ B ∧
      0 < χ q.2.2.1 * χ q.2.2.2 ∧ (∑' a, F a q) / (χ q.2.2.1 * χ q.2.2.2) ≤ M) →
    let U := fun q : ℝ × (Fin k → Plane) × Plane × Plane =>
      (∑' a, F a q) / (χ q.2.2.1 * χ q.2.2.2)
    ∀ q ∈ contactCylinder s y₀, ∀ q' ∈ contactCylinder s y₀,
      |U q - U q'| ≤ C * (s / r) ^ ω * (2 * M) := by
  obtain ⟨u₀, ω, C, hu₀, hω, hcontact⟩ := hcontacts η k
  refine ⟨u₀, ω, max C 0, hu₀, hω, le_max_right _ _, ?_⟩
  intro d v hw χ hχ s r hs hsr hr i hi y₀ ι F hcont hspace htime B M hM hbound U q hq q' hq'
  classical
  have hr₀ := hs.trans_le hsr
  have hsub : contactCylinder s y₀ ⊆ contactCylinder r y₀ := by
    intro x hx
    refine ⟨⟨?_, hx.1.2⟩, ?_, ?_, ?_⟩
    · exact (neg_le_neg (pow_le_pow_left₀ hs.le hsr 2)).trans_lt hx.1.1
    · exact fun j hj => Metric.ball_subset_ball hsr (hx.2.1 j hj)
    · exact Metric.ball_subset_ball hsr hx.2.2.1
    · exact Metric.ball_subset_ball hsr hx.2.2.2
  let G (A : Finset ι) (x : ℝ × (Fin k → Plane) × Plane × Plane) := ∑ a ∈ A, F a x
  let W (A : Finset ι) (x : ℝ × (Fin k → Plane) × Plane × Plane) :=
    G A x / (χ x.2.2.1 * χ x.2.2.2)
  have hG (A : Finset ι) (x) (hx : x ∈ contactCylinder r y₀) :
      0 ≤ G A x ∧ G A x ≤ ∑' a, F a x := by
    obtain ⟨hsum, hpos, _, _, _⟩ := hbound x hx
    exact ⟨Finset.sum_nonneg fun a _ => hpos a, hsum.sum_le_tsum A (fun a _ => hpos a)⟩
  have hW (A : Finset ι) (x) (hx : x ∈ contactCylinder r y₀) : |W A x| ≤ M := by
    have hpos := (hbound x hx).2.2.2.1
    calc
      |W A x| = W A x := abs_of_nonneg (div_nonneg (hG A x hx).1 hpos.le)
      _ ≤ U x := div_le_div_of_nonneg_right (hG A x hx).2 hpos.le
      _ ≤ M := (hbound x hx).2.2.2.2
  have hfinite (A : Finset ι) : |W A q - W A q'| ≤ max C 0 * (s / r) ^ ω * (2 * M) := by
    have hb := bounded_image_of_abs (fun x hx =>
      (abs_of_nonneg (hG A x hx).1).trans_le ((hG A x hx).2.trans (hbound x hx).2.2.1))
    have hc : ContinuousOn (G A) (contactCylinder r y₀) :=
      continuousOn_finsetSum A fun a _ => hcont a
    have hsp t (ht : t ∈ Set.Ioo (-r ^ 2) 0) : ContDiffOn ℝ 2 (fun p => G A (t, p)) (contactBalls r y₀) :=
      (ContDiff.sum fun a (_ : a ∈ A) => hspace a t ht).contDiffOn
    have htm t (ht : t ∈ Set.Ioo (-r ^ 2) 0) p (hp : p ∈ contactBalls r y₀) : HasDerivAt (fun t' => G A (t', p))
        (contactOperator η d v i (G A) t p) t := by
      rw [contactOperator_sum F A p (fun a _ => hspace a t ht)]
      exact HasDerivAt.fun_sum fun a (_ : a ∈ A) => htime a t ht p hp
    have ho := hcontact d v hw χ hχ s r hs hsr hr i hi y₀ (G A) hb hc hsp htm
    have hdiam : Metric.diam (W A '' contactCylinder r y₀) ≤ 2 * M := by
      apply Metric.diam_le_of_forall_dist_le (by positivity)
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [Real.dist_eq]
      have ht := abs_sub_le (W A x) (0 : ℝ) (W A y)
      rw [sub_zero, zero_sub, abs_neg] at ht
      exact ht.trans ((add_le_add (hW A x hx) (hW A y hy)).trans_eq (two_mul M).symm)
    have hbsmall := bounded_image_of_abs fun x hx => hW A x (hsub hx)
    calc
      _ ≤ Metric.diam (W A '' contactCylinder s y₀) := by
        rw [← Real.dist_eq]
        exact Metric.dist_le_diam_of_mem hbsmall ⟨q, hq, rfl⟩ ⟨q', hq', rfl⟩
      _ ≤ C * (s / r) ^ ω * Metric.diam (W A '' contactCylinder r y₀) := ho
      _ ≤ max C 0 * (s / r) ^ ω * (2 * M) := by
        calc
          _ ≤ max C 0 * (s / r) ^ ω * Metric.diam (W A '' contactCylinder r y₀) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) Metric.diam_nonneg
          _ ≤ _ := mul_le_mul_of_nonneg_left hdiam (by positivity)
  have hlim (x) (hx : x ∈ contactCylinder s y₀) :
      Tendsto (fun A : Finset ι => W A x) atTop (𝓝 (U x)) :=
    Tendsto.div_const (hbound x (hsub hx)).1.hasSum _
  exact le_of_tendsto ((hlim q hq).sub (hlim q' hq')).abs (Eventually.of_forall hfinite)

end KPZ.ContactSquare
