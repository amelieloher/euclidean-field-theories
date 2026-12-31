module

public import SigmaModel.Proofs.Lift.InverseSource.ClosedAngle
public import SigmaModel.Proofs.Lift.InverseSource.Iteration
public import SigmaModel.Defs.Lift.Gaussian

/-! L3958–L3967. A finite inverse series inherits within smoothness
from the source, covariance and perturbation score. -/

public section

namespace SigmaModel.LiftInverseSource

open Bg LiftFlatScore Set MeasureTheory ProbabilityTheory Finset

noncomputable section

variable {I E : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Iteration in the joint parameter space agrees with iteration at fixed parameter.
The proof follows SigmaModel/Proofs/Lift/InverseError/Parameter.lean. -/
theorem param_iterate_slice (P : E → Matrix I I ℝ) (m : E → I → ℝ)
    (W f : E × (I → ℝ) → ℝ) (J : ℕ) (w : E) :
    let G := fun (g : E × (I → ℝ) → ℝ) (p : E × (I → ℝ)) i =>
      gaussianG0 (P p.1) (m p.1) (fun z => g (p.1,z)) p.2 i
    let T := fun g p => -(∑ i, coordDeriv i (fun z => W (p.1,z)) p.2 * G g p i)
    (fun z => (T^[J] f) (w,z)) =
      (spinInverseStep (P w) (m w) (fun z => W (w,z)))^[J] (fun z => f (w,z)) := by
  intro G T
  induction J with
  | zero => rfl
  | succ J ih =>
    funext z
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change -(∑ i, coordDeriv i (fun z => W (w,z)) z *
      gaussianG0 (P w) (m w) (fun z => (T^[J] f) (w,z)) z i) = _
    rw [ih]
    rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The joint expression for the scalar inverse equals the finite sum of joint iterates. -/
theorem param_series (P : E → Matrix I I ℝ) (m : E → I → ℝ)
    (W f : E × (I → ℝ) → ℝ) (J : ℕ) (p : E × (I → ℝ)) (i : I) :
    let G := fun (g : E × (I → ℝ) → ℝ) (p : E × (I → ℝ)) i =>
      gaussianG0 (P p.1) (m p.1) (fun z => g (p.1,z)) p.2 i
    let T := fun g p => -(∑ i, coordDeriv i (fun z => W (p.1,z)) p.2 * G g p i)
    liftInverseScalar (P p.1) (m p.1) (fun z => W (p.1,z)) (fun z => f (p.1,z)) J p.2 i =
      ∑ k ∈ Finset.range (J + 1), G (T^[k] f) p i := by
  intro G T
  unfold liftInverseScalar spinInverse
  apply Finset.sum_congr rfl
  intro k _
  rw [show G (T^[k] f) p i =
    gaussianG0 (P p.1) (m p.1) (fun z => (T^[k] f) (p.1,z)) p.2 i from rfl]
  rw [param_iterate_slice P m W f k p.1]

/-- At the boundary of the output strip, the finite inverse is smooth within
the strip. Its interior growth bounds suffice for all differentiated integrals. -/
theorem inverse_contDiffOn_closed {r d : ℕ}
    (S : Set E) (hS : IsClosed S) (hc : Convex ℝ S) (hne : (interior S).Nonempty)
    (Q T B : ℝ) (hT : 1 ≤ T) (hB : 0 ≤ B) (hQ : ∀ w ∈ S, ‖w‖ ≤ Q)
    (P : E → Matrix I I ℝ) (m : E → I → ℝ)
    (R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ)) (W f : E × (I → ℝ) → ℝ)
    (hLaw : ∀ w ∈ S, (stdGaussian (EuclideanSpace ℝ I)).map (R w) = gaussianCoords 0 (P w))
    (hm : ContDiffOn ℝ r m S) (hR : ContDiffOn ℝ r R S)
    (hmj : ∀ w ∈ interior S, JetAt r m w T) (hRj : ∀ w ∈ interior S, JetAt r R w T)
    (hf : ContDiffOn ℝ r f (S ×ˢ Set.univ))
    (hfj : ∀ w ∈ interior S, ∀ z, JetAt r f (w, z) (B * (1 + ‖z‖) ^ d))
    (hs : ∀ i, ContDiffOn ℝ r
      (fun p => coordDeriv i (fun z => W (p.1,z)) p.2) (S ×ˢ Set.univ))
    {L H ε step radius : ℝ}
    (hb : AngleIterationBounds r d (interior S)
      (fun f p i => gaussianG0 (P p.1) (m p.1) (fun z => f (p.1,z)) p.2 i)
      (fun p i => coordDeriv i (fun z => W (p.1,z)) p.2) L H ε step radius)
    (J : ℕ) (i : I) :
    ContDiffOn ℝ r (fun p => liftInverseScalar (P p.1) (m p.1)
      (fun z => W (p.1,z)) (fun z => f (p.1,z)) J p.2 i) (S ×ˢ Set.univ) := by
  let G := fun (g : E × (I → ℝ) → ℝ) (p : E × (I → ℝ)) i =>
    gaussianG0 (P p.1) (m p.1) (fun z => g (p.1,z)) p.2 i
  let score := fun (p : E × (I → ℝ)) i => coordDeriv i (fun z => W (p.1,z)) p.2
  let T₀ := fun g p => -(∑ i, score p i * G g p i)
  let q := (Fintype.card I : ℝ) * (2 ^ r * H * L)
  have hq : 0 ≤ q := by dsimp [q]; obtain ⟨hl, hh, _⟩ := hb.nonneg; positivity
  have hiter (k : ℕ) : ContDiffOn ℝ r (T₀^[k] f) (S ×ˢ Set.univ) ∧
      ∀ p : E × (I → ℝ), p.1 ∈ interior S →
        JetAt r (T₀^[k] f) p (B * q ^ k * (1 + ‖p.2‖) ^ d) := by
    induction k with
    | zero =>
      exact ⟨by simpa using hf, fun p hp => by simpa using hfj p.1 hp p.2⟩
    | succ k ih =>
      have hangle (j : I) : ContDiffOn ℝ r (fun y => G (T₀^[k] f) y j)
          (S ×ˢ Set.univ) :=
        angle_contDiffOn_closed r S hS hc hne Q T (B * q ^ k) hT (by positivity)
          hQ d P m R (T₀^[k] f) hLaw hm hR hmj hRj ih.1
          (fun w hw z => ih.2 (w,z) hw) j
      refine ⟨?_, ?_⟩
      · simp only [Function.iterate_succ_apply', T₀]
        exact (ContDiffOn.sum fun j _ => (hs j).mul (hangle j)).neg
      · intro p hp
        have hi := hb.global_le (T₀^[k] f) (B * q ^ k) (by positivity) ih.2 p hp
        have hj := (JetAt.sum univ fun j _ => (hb.score_le p hp j).mul (hi j)).smul (-1)
        simp only [norm_neg, norm_one, one_mul, smul_eq_mul, neg_mul, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul] at hj
        rw [Function.iterate_succ_apply']
        refine hj.mono ?_
        dsimp [q]
        rw [pow_succ]
        ring_nf
        exact le_rfl
  have hangle (k : ℕ) : ContDiffOn ℝ r (fun y => G (T₀^[k] f) y i) (S ×ˢ Set.univ) :=
    angle_contDiffOn_closed r S hS hc hne Q T (B * q ^ k) hT (by positivity) hQ d
      P m R (T₀^[k] f) hLaw hm hR hmj hRj (hiter k).1
      (fun w hw z => (hiter k).2 (w,z) hw) i
  have hh := ContDiffOn.sum (s := Finset.range (J+1)) (fun k _ => hangle k)
  exact hh.congr fun p _ => param_series P m W f J p i

end

end SigmaModel.LiftInverseSource


