module

public import SigmaModel.Proofs.Exp.WeightLaw.MeanJets

/-! # Finite affine mean jets at nearby coefficient tables (L1324–L1328, L7073). -/

public section

namespace SigmaModel.WeightLaw

open LiftFlatScore

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {I R J : Type} [Fintype I] [Fintype R] [Fintype J] [DecidableEq I] {n : ℕ}

/-- The affine source is the sum of a physical vector and the row applied to the
common fixed-spin chart vectors. -/
@[expose] noncomputable def affineSource (D : Matrix R J ℝ) (v : R → Amb n) (q : J → Amb n)
    (h : R) : Amb n :=
  v h + ∑ i, D h i • q i

/-- The finite mean's value and its jets have a common bound, and its difference is
proportional to the coefficient and physical-vector differences. -/
theorem affine_mean_jets (r : ℕ) (A B : ℝ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : P) (T : P → I → Sph n)
      (v v' : P → R → Amb n) (q : P → J → Amb n)
      (D D' : Matrix R I ℝ) (C C' : Matrix I I ℝ) (L L' : Matrix R J ℝ)
      (t : ℝ), 0 ≤ t →
      (∀ i, JetAt r (fun z => (T z i : Amb n)) x A) →
      (∀ h, JetAt r (fun z => v z h) x B ∧
        JetAt r (fun z => v z h-v' z h) x t) →
      (∀ j, JetAt r (fun z => q z j) x B) →
      (∀ h i, ‖D h i‖ ≤ B ∧ ‖D' h i‖ ≤ B ∧ ‖D h i-D' h i‖ ≤ t) →
      (∀ i j, ‖C i j‖ ≤ B ∧ ‖C' i j‖ ≤ B ∧ ‖C i j-C' i j‖ ≤ t) →
      (∀ h j, ‖L h j‖ ≤ B ∧ ‖L' h j‖ ≤ B ∧ ‖L h j-L' h j‖ ≤ t) →
      ∀ i, JetAt r (fun z => tangentMean D C (T z) (affineSource L (v z) (q z)) i) x K ∧
        JetAt r (fun z =>
          tangentMean D C (T z) (affineSource L (v z) (q z)) i -
          tangentMean D' C' (T z) (affineSource L' (v' z) (q z)) i) x (K*t) := by
  let B₁ := B + (Fintype.card J : ℝ)*B*B
  let D₁ := 1 + (Fintype.card J : ℝ)*B
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hD₁ : 1 ≤ D₁ := by
    dsimp [D₁]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hB)
  let H := max B B₁
  have hH : 0 ≤ H := hB.trans (le_max_left _ _)
  obtain ⟨K₀,hK₀,hmean⟩ := tangentMean_difference (P := P) (n := n) (ι := I) (ρ := R) r A H hH
  let K := K₀*(1+H+D₁)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro x T v v' q D D' C C' L L' t ht hT hv hq hD hC hL i
  let F := fun z => affineSource L (v z) (q z)
  let F' := fun z => affineSource L' (v' z) (q z)
  have hF (h : R) : JetAt r (fun z => F z h) x B₁ :=
    (hv h).1.add (weighted_sum_jet hB (fun j => (hL h j).1) hq)
  have hFF (h : R) : JetAt r (fun z => F z h-F' z h) x (D₁*t) := by
    have he : (fun z => F z h-F' z h) = fun z =>
        (v z h-v' z h) + ∑ j, (L h j-L' h j) • q z j := by
      funext z
      simp only [F,F',affineSource,sub_smul,Finset.sum_sub_distrib]
      abel
    rw [he]
    have hh := (hv h).2.add (weighted_sum_jet hB (fun j => (hL h j).2.2) hq)
    convert hh using 1
    dsimp [D₁]
    ring
  have hH_D : ∀ h i, ‖D h i‖ ≤ H := fun h i => (hD h i).1.trans (le_max_left _ _)
  have hH_C : ∀ i j, ‖C i j‖ ≤ H := fun i j => (hC i j).1.trans (le_max_left _ _)
  have hF' h := (hF h).mono (le_max_right B B₁)
  have hBound := hmean x T F (fun _ _ => 0) D 0 C 0 H hH hT hF'
    (fun h => by simpa using hF' h)
    (fun h i => ⟨hH_D h i, by simpa using hH, by simpa using hH_D h i⟩)
    (fun i j => ⟨hH_C i j, by simpa using hH, by simpa using hH_C i j⟩) i
  constructor
  · have he : (fun z => tangentMean D C (T z) (F z) i -
        tangentMean (0 : Matrix R I ℝ) (0 : Matrix I I ℝ) (T z) (fun _ => 0) i) =
        fun z => tangentMean D C (T z) (F z) i := by
      funext z
      simp [tangentMean, tang]
    rw [he] at hBound
    refine hBound.mono ?_
    dsimp [K]
    nlinarith [hK₀.le]
  · have ht' : t ≤ D₁*t := le_mul_of_one_le_left ht hD₁
    have hnear := hmean x T F F' D D' C C' (D₁*t) (by positivity)
      hT hF' hFF
      (fun h i => ⟨hH_D h i, (hD h i).2.1.trans (le_max_left _ _),
        (hD h i).2.2.trans ht'⟩)
      (fun i j => ⟨hH_C i j, (hC i j).2.1.trans (le_max_left _ _),
        (hC i j).2.2.trans ht'⟩) i
    refine hnear.mono ?_
    dsimp [K]
    nlinarith [mul_nonneg hK₀.le ht, mul_nonneg hH (mul_nonneg hK₀.le ht)]

end SigmaModel.WeightLaw
