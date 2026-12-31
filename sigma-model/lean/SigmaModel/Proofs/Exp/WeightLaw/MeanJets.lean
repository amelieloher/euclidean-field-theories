module

public import SigmaModel.Defs.Obs.Tangent
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-! # Uniform differences of the affine Gaussian mean and its jets (L7073–L7085). -/

public section

namespace SigmaModel.WeightLaw

open LiftFlatScore

variable {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A finite linear combination of parameter jets has the sum of the scalar-weight budgets. -/
theorem weighted_sum_jet {ι : Type*} [Fintype ι] {r : ℕ} {x : P}
    {a : ι → ℝ} {f : ι → P → W} {A B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ i, ‖a i‖ ≤ A) (hf : ∀ i, JetAt r (f i) x B) :
    JetAt r (fun z => ∑ i, a i • f i z) x ((Fintype.card ι : ℝ)*A*B) := by
  have h := JetAt.sum Finset.univ (fun i _ => ((hf i).smul (a i)).mono
    (mul_le_mul_of_nonneg_right (ha i) hB))
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using h

/-- Changes of coefficients and of the vectors in a finite linear combination. -/
theorem weighted_sum_difference_jet {ι : Type*} [Fintype ι] {r : ℕ} {x : P}
    {a a' : ι → ℝ} {f f' : ι → P → W} {A B t u : ℝ}
    (hB : 0 ≤ B) (hu : 0 ≤ u)
    (ha' : ∀ i, ‖a' i‖ ≤ A) (ha : ∀ i, ‖a i - a' i‖ ≤ t)
    (hf : ∀ i, JetAt r (f i) x B)
    (hff' : ∀ i, JetAt r (fun z => f i z - f' i z) x u) :
    JetAt r (fun z => (∑ i, a i • f i z) - ∑ i, a' i • f' i z) x
      ((Fintype.card ι : ℝ)*(t*B+A*u)) := by
  have h1 := weighted_sum_jet (r := r) (x := x) hB ha hf
  have h2 := weighted_sum_jet (r := r) (x := x) hu ha' hff'
  have h := h1.add h2
  have he : (fun z => (∑ i, a i • f i z) - ∑ i, a' i • f' i z) =
      fun z => (∑ i, (a i - a' i) • f i z) + ∑ i, a' i • (f i z - f' i z) := by
    funext z
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [sub_smul, smul_sub]
    abel
  rw [he]
  convert h using 1
  ring

variable {n : ℕ}

/-- Tangent projection by a smooth moving pole preserves a bound for the vector jet. -/
theorem tang_jet {r : ℕ} {x : P} {T z : P → Amb n} {A B : ℝ}
    (hT : JetAt r T x A) (hz : JetAt r z x B) :
    JetAt r (fun p => tang (T p) (z p)) x ((1+(2:ℝ)^(2*r)*A^2)*B) := by
  have h := hz.sub ((hT.inner hz).smul_fun hT)
  unfold tang
  convert h using 1
  rw [show 2*r = r+r by omega, pow_add]
  ring

/-- The same tangent projection acts on a difference of two vector jets. -/
theorem tang_difference_jet {r : ℕ} {x : P} {T z z' : P → Amb n} {A B : ℝ}
    (hT : JetAt r T x A) (hz : JetAt r (fun p => z p - z' p) x B) :
    JetAt r (fun p => tang (T p) (z p) - tang (T p) (z' p)) x
      ((1+(2:ℝ)^(2*r)*A^2)*B) := by
  have he : (fun p => tang (T p) (z p) - tang (T p) (z' p)) =
      fun p => tang (T p) (z p-z' p) := by
    funext p
    simp only [tang, inner_sub_right, sub_smul]
    abel
  rw [he]
  exact tang_jet hT hz

/-- Uniform comparison of affine Gaussian mean jets. The matrices are constant in the output
parameter. The pole field is shared by the two means. -/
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
  let N := (Fintype.card ρ : ℝ) * B * B
  let N' := (Fintype.card ρ : ℝ) * (2*B)
  let K := 1+J*(Fintype.card ι : ℝ)*(J*N+B*J*N')
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hN' : 0 ≤ N' := by dsimp [N']; positivity
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro x T F F' D D' C C' t ht hT hF hFF hD hC i
  let f := fun y z => ∑ h, D h y • F z h
  let f' := fun y z => ∑ h, D' h y • F' z h
  have hf (y : ι) : JetAt r (f y) x N :=
    weighted_sum_jet hB (fun h => (hD h y).1) hF
  have hff (y : ι) : JetAt r (fun z => f y z - f' y z) x (N'*t) := by
    have hh := weighted_sum_difference_jet hB ht (fun h => (hD h y).2.1)
      (fun h => (hD h y).2.2) hF hFF
    convert hh using 1
    dsimp [N']
    ring
  let q := fun y z => tang (T z y : Amb n) (f y z)
  let q' := fun y z => tang (T z y : Amb n) (f' y z)
  have hq (y : ι) : JetAt r (q y) x (J*N) := tang_jet (hT y) (hf y)
  have hqq (y : ι) : JetAt r (fun z => q y z-q' y z) x (J*(N'*t)) :=
    tang_difference_jet (hT y) (hff y)
  have hsum := weighted_sum_difference_jet (mul_nonneg hJ hN)
    (mul_nonneg hJ (mul_nonneg hN' ht)) (fun y => (hC i y).2.1)
    (fun y => (hC i y).2.2) hq hqq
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
  simp only [Real.norm_eq_abs, abs_neg, abs_one, one_mul]
  change J*((Fintype.card ι : ℝ)*(t*(J*N)+B*(J*(N'*t)))) ≤ K*t
  dsimp [K]
  nlinarith

end SigmaModel.WeightLaw
