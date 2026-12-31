module

public import KPZ.Proofs.Sec05.ContactSquare.Cylinder
public import KPZ.Statements.Sec05.Contacts
import KPZ.Proofs.Sec05.ContactSquare.Oscillation
import KPZ.Proofs.Sec05.ContactSquare.Separation
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Oscillation of the periodized attracted kernel

On the good center configurations from Step 2 of the proof of Proposition 5.13, apply the
two-contact estimate to all finite sums of lifted Feynman–Kac densities.
The stated pointwise majorants control those sums and their quotients.
-/

open Filter Metric Set
open scoped ENNReal

namespace KPZ.ContactSquare

/-- The kernel in contact coordinates, at elapsed time `q.1 + T`. -/
@[expose] public noncomputable def contactKernel (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞)
    {m n : ℕ} (e : ContactLabels m ≃ Fin n) (Z : Fin n → Plane) (T : ℝ)
    (q : ℝ × (Fin (2 + m) → Plane) × Plane × Plane) : ℝ≥0∞ :=
  attractedKernel η d v l (q.1 + T) Z (contactPositions e q.2.1 ![q.2.2.1, q.2.2.2])

/-- The profile quotient of the periodized attracted kernel satisfies the two-contact
oscillation estimate on a cylinder with separated center coordinates. -/
public theorem contactKernel_oscillation_of
    (hFK : Foundations.FeynmanKacRegularity.Stmt) (h₂ : TwoContacts.Stmt)
    (η : Mollifier) (m : ℕ) :
    ∃ u₀ ω C : ℝ, 0 < u₀ ∧ 0 < ω ∧ 0 ≤ C ∧
    ∀ d v, WeakCoupling η u₀ d v → ∀ χ, IsDiskProfile η d v χ →
    ∀ {l : ℝ≥0∞}, 1 ≤ l → l < ⊤ → ∀ {n : ℕ} (e : ContactLabels m ≃ Fin n),
    (∀ j : Fin 2, e (.inl j) < e (.inr (.inl j))) →
    ∀ (Z : Fin n → Plane) (T s r : ℝ), 0 < s → s ≤ r → r ≤ 1 / 16 → r ^ 2 ≤ T → d ≤ r →
    ∀ y₀ : Fin (2 + m) → Plane, (∀ i j, i ≠ j → 10 * r < torusNorm l (y₀ i - y₀ j)) →
    ∀ B M : ℝ, 0 ≤ M →
    (∀ q ∈ contactCylinder r y₀,
      let K := contactKernel η d v l e Z T q
      K < ⊤ ∧ K.toReal ≤ B ∧ 0 < χ q.2.2.1 * χ q.2.2.2 ∧
        K.toReal / (χ q.2.2.1 * χ q.2.2.2) ≤ M) →
    let U := fun q : ℝ × (Fin (2 + m) → Plane) × Plane × Plane =>
      (contactKernel η d v l e Z T q).toReal / (χ q.2.2.1 * χ q.2.2.2)
    ∀ q ∈ contactCylinder s y₀, ∀ q' ∈ contactCylinder s y₀,
      |U q - U q'| ≤ C * (s / r) ^ ω * (2 * M) := by
  obtain ⟨u₀, ω, C, hu₀, hω, hC, hos⟩ := tsum_contact_oscillation h₂ η (2 + m)
  refine ⟨u₀, ω, C, hu₀, hω, hC, ?_⟩
  intro d v hw χ hχ l hl hlt n e he Z T s r hs hsr hr hT hdr y₀ hsep B M hM hbound U q hq q' hq'
  have hl₀ := zero_lt_one.trans_le hl
  have hL : 1 ≤ l.toReal := by exact_mod_cast ENNReal.toReal_mono hlt.ne hl
  let F := fun β => liftedContactKernel η d v l e Z β T
  have hclass (β : Fin n → lattice l) :=
    lifted_contact_equation hFK (η := η) (v := v) hw.d_pos hl₀ hlt e (he 0) (he 1) Z β T
  have htime (t : ℝ) (ht : -r ^ 2 < t) : 0 < t + T := by linarith
  have hcont (β : Fin n → lattice l) : ContinuousOn (F β) (contactCylinder r y₀) :=
    (hclass β).1.mono fun _ h => ⟨htime _ h.1.1, mem_univ _⟩
  have hspace (β : Fin n → lattice l) t (ht : t ∈ Ioo (-r ^ 2) 0) :
      ContDiff ℝ 2 (fun p => F β (t, p)) := ((hclass β).2 t (htime t ht.1)).1
  have hder (β : Fin n → lattice l) t (ht : t ∈ Ioo (-r ^ 2) 0)
      p (hp : p ∈ contactBalls r y₀) :
      HasDerivAt (fun t' => F β (t', p)) (contactOperator η d v 2 (F β) t p) t := by
    have hz : ‖p.2.1‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hp.2.1
    have hz' : ‖p.2.2‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hp.2.2
    have hy (i) : ‖p.1 i - y₀ i‖ < r := by
      exact mem_ball.mp (hp.1 i (mem_univ i))
    have hzvec (i : Fin 2) : ‖(![p.2.1, p.2.2] : Fin 2 → Plane) i‖ < r := by
      fin_cases i
      · exact hz
      · exact hz'
    exact ((hclass β).2 t (htime t ht.1)).2 p (by linarith) (by linarith)
      fun i j hij hp₀ hp₁ =>
        (show d / 4 ≤ r by linarith [hw.d_pos]).trans_lt
          (contact_cylinder_separated e he l (hs.trans_le hsr) hy hzvec hsep hij hp₀ hp₁)
  have hsum (x) (hx : x ∈ contactCylinder r y₀) :
      Summable (fun β => F β x) ∧ (∑' β, F β x) = (contactKernel η d v l e Z T x).toReal := by
    let V := pairSumPotential η d v l (n := n)
    let K (β : Fin n → lattice l) := feynmanKacKernel V 0 (x.1 + T) Z
      (contactPositions e x.2.1 ![x.2.2.1, x.2.2.2] + fun i => (β i : Plane))
    have hK : (∑' β, K β) < ⊤ := (hbound x hx).1
    have hβ (β) := (ENNReal.le_tsum (f := K) β).trans_lt hK
    change Summable (fun β => (K β).toReal) ∧ (∑' β, (K β).toReal) = (∑' β, K β).toReal
    exact ⟨ENNReal.summable_toReal hK.ne, (ENNReal.tsum_toReal_eq (fun β => (hβ β).ne)).symm⟩
  have hfull (x) (hx : x ∈ contactCylinder r y₀) :
      Summable (fun β => F β x) ∧ (∀ β, 0 ≤ F β x) ∧ (∑' β, F β x) ≤ B ∧
      0 < χ x.2.2.1 * χ x.2.2.2 ∧ (∑' β, F β x) / (χ x.2.2.1 * χ x.2.2.2) ≤ M := by
    obtain ⟨hsum', heq⟩ := hsum x hx
    obtain ⟨_, hb, hpos, hm⟩ := hbound x hx
    rw [heq]
    exact ⟨hsum', fun _ => ENNReal.toReal_nonneg, hb, hpos, hm⟩
  have hsub : contactCylinder s y₀ ⊆ contactCylinder r y₀ := by
    intro x hx
    refine ⟨⟨?_, hx.1.2⟩, ?_, ?_, ?_⟩
    · exact (neg_le_neg (pow_le_pow_left₀ hs.le hsr 2)).trans_lt hx.1.1
    · exact fun j hj => Metric.ball_subset_ball hsr (hx.2.1 j hj)
    · exact Metric.ball_subset_ball hsr hx.2.2.1
    · exact Metric.ball_subset_ball hsr hx.2.2.2
  have H := hos d v hw χ hχ s r hs hsr hr 2 (by omega) y₀
    (Fin n → lattice l) F hcont hspace hder B M hM hfull q hq q' hq'
  simpa only [(hsum q (hsub hq)).2, (hsum q' (hsub hq')).2] using H

end KPZ.ContactSquare
