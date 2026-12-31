module

public import SigmaModel.Proofs.Exp.WeightFactor.LinearJets
public import SigmaModel.Defs.Obs.Tangent

/-! # Finite projected Gaussian mean perturbation (L7073–L7078).
The tangent estimate is the pointwise jet algebra also used in the law comparison.
-/

public section

namespace SigmaModel.WeightFactor

open LiftFlatScore

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}

/-- Projection onto a common moving tangent plane preserves a linear difference budget. -/
theorem tang_jet {r : ℕ} {x : P} {T v : P → Amb n} {A B : ℝ}
    (hT : JetAt r T x A) (hv : JetAt r v x B) :
    JetAt r (fun p => tang (T p) (v p)) x ((1+(2:ℝ)^(2*r)*A^2)*B) := by
  have h := hv.sub ((hT.inner hv).smul_fun hT)
  unfold tang
  convert h using 1
  rw [show 2*r = r+r by omega, pow_add]
  ring

theorem tang_difference_jet {r : ℕ} {x : P} {T v v' : P → Amb n} {A B : ℝ}
    (hT : JetAt r T x A) (hv : JetAt r (fun p => v p - v' p) x B) :
    JetAt r (fun p => tang (T p) (v p) - tang (T p) (v' p)) x
      ((1+(2:ℝ)^(2*r)*A^2)*B) := by
  have he : (fun p => tang (T p) (v p) - tang (T p) (v' p)) =
      fun p => tang (T p) (v p-v' p) := by
    funext p
    simp only [tang, inner_sub_right, sub_smul]
    abel
  rw [he]
  exact tang_jet hT hv

/-- The affine Gaussian mean depends Lipschitz continuously on the constant matrix entries
and the affine source jets, with the spin poles common. -/
theorem tangentMean_difference {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ι]
    (r : ℕ) (A B : ℝ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (x : P) (T : P → ι → Sph n) (F F' : P → ρ → Amb n)
      (D D' : Matrix ρ ι ℝ) (C C' : Matrix ι ι ℝ) (t : ℝ), 0 ≤ t →
      (∀ i, JetAt r (fun z => (T z i : Amb n)) x A) →
      (∀ h, JetAt r (fun z => F z h) x B) →
      (∀ h, JetAt r (fun z => F z h - F' z h) x t) →
      (∀ h i, ‖D h i‖ ≤ B ∧ ‖D' h i‖ ≤ B ∧ ‖D h i - D' h i‖ ≤ t) →
      (∀ i j, ‖C i j‖ ≤ B ∧ ‖C' i j‖ ≤ B ∧ ‖C i j - C' i j‖ ≤ t) →
      ∀ i, JetAt r (fun z => tangentMean D C (T z) (F z) i -
        tangentMean D' C' (T z) (F' z) i) x (K*t) := by
  let J := 1+(2:ℝ)^(2*r)*A^2
  let N := (Fintype.card ρ : ℝ) * (B * B)
  let N' := (Fintype.card ρ : ℝ) * (2*B)
  let K := 1+J*(Fintype.card ι : ℝ)*(J*N+B*J*N')
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hN' : 0 ≤ N' := by dsimp [N']; positivity
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro x T F F' D D' C C' t ht hT hF hFF hD hC i
  let f := fun y z => ∑ h, D h y • F z h
  let f' := fun y z => ∑ h, D' h y • F' z h
  have hf (y : ι) : JetAt r (f y) x N := by
    simpa only [N, Finset.card_univ] using
      weighted_jet Finset.univ hB (fun h _ => (hD h y).1) (fun h _ => hF h)
  have hff (y : ι) : JetAt r (fun z => f y z - f' y z) x (N'*t) := by
    have hh := weighted_jet_difference Finset.univ hB ht
      (fun h _ => (hD h y).2.1) (fun h _ => (hD h y).2.2)
      (fun h _ => hF h) (fun h _ => hFF h)
    convert hh using 1
    dsimp [N']
    ring
  let q := fun y z => tang (T z y : Amb n) (f y z)
  let q' := fun y z => tang (T z y : Amb n) (f' y z)
  have hq (y : ι) : JetAt r (q y) x (J*N) := tang_jet (hT y) (hf y)
  have hqq (y : ι) : JetAt r (fun z => q y z-q' y z) x (J*(N'*t)) :=
    tang_difference_jet (hT y) (hff y)
  have hsum := weighted_jet_difference Finset.univ (mul_nonneg hJ hN)
    (mul_nonneg hJ (mul_nonneg hN' ht)) (fun y _ => (hC i y).2.1)
    (fun y _ => (hC i y).2.2) (fun y _ => hq y) (fun y _ => hqq y)
  have hjet := tang_difference_jet (hT i) hsum
  have hneg := hjet.smul (-1)
  have he : (fun z => tangentMean D C (T z) (F z) i -
      tangentMean D' C' (T z) (F' z) i) = fun z => (-1:ℝ) •
      (tang (T z i : Amb n) (∑ y, C i y • q y z) -
        tang (T z i : Amb n) (∑ y, C' i y • q' y z)) := by
    funext z
    dsimp [tangentMean,q,q',f,f']
    rw [neg_one_smul]
    abel
  rw [he]
  refine hneg.mono ?_
  simp only [Real.norm_eq_abs, abs_neg, abs_one, one_mul, Finset.card_univ]
  change J*((Fintype.card ι : ℝ)*(t*(J*N)+B*(J*(N'*t)))) ≤ K*t
  dsimp [K]
  nlinarith

end SigmaModel.WeightFactor
