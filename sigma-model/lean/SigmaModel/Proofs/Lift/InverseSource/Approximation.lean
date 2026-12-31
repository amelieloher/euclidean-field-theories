module

public import SigmaModel.Proofs.Lift.InverseSource.InverseEstimate
public import SigmaModel.Proofs.Lift.InverseSource.ClosedSeries
public import SigmaModel.Proofs.Lift.InverseSource.LinearAngle

/-! L4036–L4040. The two polynomial angle terms, the local remainder
and the positive perturbation terms comprise the finite inverse. -/

public section

namespace SigmaModel.LiftInverseSource

open Bg LiftFlatScore Finset Filter Set
open scoped Topology

noncomputable section

variable {I E : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Pointwise identity separating all contributions to the approximation error. -/
theorem inverse_error_sum (P P₀ : E → Matrix I I ℝ) (m m₀ : E → I → ℝ)
    (W f f₀ f₁ : Joint E I → ℝ) (g : ℝ) (J : ℕ) (p : Joint E I) (i : I)
    (hP : (P p.1).PosDef) (hf : HasPolynomialJets (fun z => f (p.1,z)))
    (hf₀ : HasPolynomialJets (fun z => f₀ (p.1,z)))
    (hf₁ : HasPolynomialJets (fun z => f₁ (p.1,z))) :
    let G := fun (h : Joint E I → ℝ) (p : Joint E I) i =>
      gaussianG0 (P p.1) (m p.1) (fun z => h (p.1,z)) p.2 i
    let G₀ := fun (h : Joint E I → ℝ) (p : Joint E I) i =>
      gaussianG0 (P₀ p.1) (m₀ p.1) (fun z => h (p.1,z)) p.2 i
    let T := fun h p => -(∑ i, coordDeriv i (fun z => W (p.1,z)) p.2 * G h p i)
    let rem := fun p => f p - f₀ p - g * f₁ p
    liftInverseScalar (P p.1) (m p.1) (fun z => W (p.1,z)) (fun z => f (p.1,z)) J p.2 i -
      G₀ f₀ p i - g * G₀ f₁ p i =
      (G rem p i + ∑ k ∈ Icc 1 J, G (T^[k] f) p i) +
        (G f₀ p i - G₀ f₀ p i) + g * (G f₁ p i - G₀ f₁ p i) := by
  intro G G₀ T rem
  rw [param_series P m W f J p i]
  have hset : Finset.range (J + 1) = insert 0 (Finset.Icc 1 J) := by
    ext k
    simp
    omega
  rw [hset, Finset.sum_insert (by simp)]
  simp only [Function.iterate_zero, id_eq]
  have he := angle_decompose (P p.1) (m p.1) hP hf hf₀ hf₁ g p.2 i
  change G f p i = G rem p i + G f₀ p i + g * G f₁ p i at he
  change G f p i + (∑ k ∈ Icc 1 J, G (T^[k] f) p i) - G₀ f₀ p i -
    g * G₀ f₁ p i = _
  rw [he]
  ring

/-- The finite inverse error has the local residual budget plus two
Gaussian-parameter comparison budgets. -/
theorem inverse_approximation_jet {r d : ℕ} {S : Set E} (hS : IsOpen S)
    (P P₀ : E → Matrix I I ℝ) (m m₀ : E → I → ℝ)
    (W f f₀ f₁ : Joint E I → ℝ) (g : ℝ) (hg : |g| ≤ 1)
    (hP : ∀ w ∈ S, (P w).PosDef)
    (hfpoly : ∀ w ∈ S, HasPolynomialJets (fun z => f (w,z)))
    (hf₀poly : ∀ w ∈ S, HasPolynomialJets (fun z => f₀ (w,z)))
    (hf₁poly : ∀ w ∈ S, HasPolynomialJets (fun z => f₁ (w,z)))
    {L H ε step Q R₀ : ℝ}
    (h : AngleIterationBounds r d S
      (fun f p i => gaussianG0 (P p.1) (m p.1) (fun z => f (p.1,z)) p.2 i)
      (fun p i => coordDeriv i (fun z => W (p.1,z)) p.2) L H ε step R₀)
    (hstep : 0 ≤ step) (hQ : (Fintype.card I : ℝ) * (2 ^ r * H * L) ≤ Q) (hQ₁ : Q ≤ 1)
    {B V U R Kcmp : ℝ} (hB : 0 ≤ B) (hV : 0 ≤ V) (hU : 0 ≤ U)
    (hf : ∀ p : Joint E I, p.1 ∈ S → JetAt r f p (B * (1 + ‖p.2‖) ^ d))
    (hf' : ∀ p : Joint E I, p.1 ∈ S → ‖p.2‖ ≤ R₀ → JetAt r f p V)
    (hr : ∀ p : Joint E I, p.1 ∈ S →
      JetAt r (fun p => f p - f₀ p - g * f₁ p) p (B * (1 + ‖p.2‖) ^ d))
    (hr' : ∀ p : Joint E I, p.1 ∈ S → ‖p.2‖ ≤ R₀ →
      JetAt r (fun p => f p - f₀ p - g * f₁ p) p U)
    (J : ℕ) (hR : R + (J + 1) * step ≤ R₀) (p : Joint E I) (hp : p.1 ∈ S)
    (hz : ‖p.2‖ ≤ R) (i : I)
    (hcmp : ∀ F ∈ ({f₀, f₁} : Set (Joint E I → ℝ)),
      JetAt r (fun y => gaussianG0 (P y.1) (m y.1) (fun z => F (y.1,z)) y.2 i -
        gaussianG0 (P₀ y.1) (m₀ y.1) (fun z => F (y.1,z)) y.2 i) p Kcmp) :
    JetAt r (fun y =>
      liftInverseScalar (P y.1) (m y.1) (fun z => W (y.1,z)) (fun z => f (y.1,z)) J y.2 i -
      gaussianG0 (P₀ y.1) (m₀ y.1) (fun z => f₀ (y.1,z)) y.2 i -
      g * gaussianG0 (P₀ y.1) (m₀ y.1) (fun z => f₁ (y.1,z)) y.2 i) p
      (L * (U + B * ε) + J * L * Q * (V + (J + 1) * B * ε) + 2 * Kcmp) := by
  let G := fun (f : Joint E I → ℝ) (p : Joint E I) i =>
    gaussianG0 (P p.1) (m p.1) (fun z => f (p.1,z)) p.2 i
  let G₀ := fun (f : Joint E I → ℝ) (p : Joint E I) i =>
    gaussianG0 (P₀ p.1) (m₀ p.1) (fun z => f (p.1,z)) p.2 i
  let T := fun f p => -(∑ i, coordDeriv i (fun z => W (p.1,z)) p.2 * G f p i)
  let rem := fun p => f p - f₀ p - g * f₁ p
  have hi := inverse_remainder_jet h hstep hQ hQ₁ hB hV hU hf hf' hr hr' J hR p hp hz i
  have h₀ := hcmp f₀ (by simp)
  have h₁ := hcmp f₁ (by simp)
  have hh := (hi.add h₀).add ((h₁.smul g).mono (mul_le_of_le_one_left h₁.nonneg hg))
  refine (hh.congr ?_).mono (by linarith)
  filter_upwards [(hS.preimage continuous_fst).mem_nhds hp] with y hy
  exact inverse_error_sum P P₀ m m₀ W f f₀ f₁ g J y i
    (hP y.1 hy) (hfpoly y.1 hy) (hf₀poly y.1 hy) (hf₁poly y.1 hy)

end

end SigmaModel.LiftInverseSource
