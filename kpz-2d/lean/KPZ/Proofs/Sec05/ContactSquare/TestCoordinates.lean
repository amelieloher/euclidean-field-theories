module

public import KPZ.Proofs.Sec05.ContactSquare.Multiplier
public import KPZ.Proofs.Sec05.ContactSquare.ChangeVariables
public import KPZ.Proofs.Sec05.ContactSquare.KernelBound
import KPZ.Proofs.Sec05.ContactSquare.PeriodicPotential
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.Analysis.Calculus.MeanValue
import KPZ.Proofs.Common.Lattice

/-!
# The two designated pairs in the tensor square

The first pair is in the first copy of the test and the second pair is in
the second copy, as in Step 2 of the proof of Proposition 5.13.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.ContactSquare

/-- The order of the contact pairs in the tensor square. -/
@[expose] public def tensorContactLabels (n : ℕ) :
    ContactLabels (n + n) ≃ Fin ((n + 2) + (n + 2)) :=
  let h : Fin 2 ⊕ Fin n ≃ Fin (n + 2) := finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))
  (Equiv.swap (.inl 1) (.inr (.inl 0))).trans
    ((Equiv.sumAssoc (Fin 2) (Fin 2) (Fin (n + n))).symm.trans
      (((Equiv.refl (Fin 2 ⊕ Fin 2)).sumCongr finSumFinEquiv.symm).trans
        ((Equiv.sumSumSumComm (Fin 2) (Fin 2) (Fin n) (Fin n)).trans
          ((h.sumCongr h).trans finSumFinEquiv))))

private theorem tensorContactLabels_first_left (n : ℕ) :
    tensorContactLabels n (.inl 0) = Fin.castAdd (n + 2) (0 : Fin (n + 2)) := by
  apply Fin.ext
  simp [tensorContactLabels, Equiv.sumAssoc, Equiv.sumSumSumComm,
    Equiv.swap_apply_of_ne_of_ne, finSumFinEquiv_apply_left]

private theorem tensorContactLabels_first_right (n : ℕ) :
    tensorContactLabels n (.inr (.inl 0)) = Fin.castAdd (n + 2) (1 : Fin (n + 2)) := by
  apply Fin.ext
  simp [tensorContactLabels, Equiv.sumAssoc, Equiv.sumSumSumComm,
    finSumFinEquiv_apply_left]

private theorem tensorContactLabels_second_left (n : ℕ) :
    tensorContactLabels n (.inl 1) = Fin.natAdd (n + 2) (0 : Fin (n + 2)) := by
  apply Fin.ext
  simp [tensorContactLabels, Equiv.sumAssoc, Equiv.sumSumSumComm,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

private theorem tensorContactLabels_second_right (n : ℕ) :
    tensorContactLabels n (.inr (.inl 1)) = Fin.natAdd (n + 2) (1 : Fin (n + 2)) := by
  apply Fin.ext
  simp [tensorContactLabels, Equiv.sumAssoc, Equiv.sumSumSumComm,
    Equiv.swap_apply_of_ne_of_ne, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

public theorem tensorContactLabels_ordered (n : ℕ) (j : Fin 2) :
    tensorContactLabels n (.inl j) < tensorContactLabels n (.inr (.inl j)) := by
  fin_cases j
  · change tensorContactLabels n (.inl 0) < tensorContactLabels n (.inr (.inl 0))
    rw [tensorContactLabels_first_left, tensorContactLabels_first_right]
    change (0 : ℕ) < 1
    decide
  · change tensorContactLabels n (.inl 1) < tensorContactLabels n (.inr (.inl 1))
    rw [tensorContactLabels_second_left, tensorContactLabels_second_right]
    change n + 2 + 0 < n + 2 + 1
    omega

public theorem tensor_multiplier_in_contact_coordinates (η : Mollifier) {d v D : ℝ} {l : ℝ≥0∞}
    (hl : 0 < l) (hlt : l < ⊤) (hd : 0 < d) (hdD : 2 * d ≤ D) (hD : 2 * (9 / 8 * D) < l.toReal)
    {n : ℕ} (g : (Fin (n + 2) → Plane) → ℝ)
    (y : Fin (2 + (n + n)) → Plane) (z : Fin 2 → Plane) (hz : z ∈ cellPi l 2) :
    let X := contactPositions (tensorContactLabels n) y z
    tensorSquare (multiplierChange η d v l D g) X =
      tensorSquare g X * (planarDelta η d v D (z 0) * planarDelta η d v D (z 1)) := by
  intro X
  have hh (j : Fin 2) : X (tensorContactLabels n (.inl j)) -
      X (tensorContactLabels n (.inr (.inl j))) = z j := by
    simp only [X, contactPositions, Equiv.symm_apply_apply]
    module
  have h₀ := hh 0
  have h₁ := hh 1
  rw [tensorContactLabels_first_left, tensorContactLabels_first_right] at h₀
  rw [tensorContactLabels_second_left, tensorContactLabels_second_right] at h₁
  unfold tensorSquare multiplierChange
  simp only [h₀, h₁, periodized_delta_eq_on_cell η hl hlt hd hdD hD (hz _ (mem_univ _))]
  ring

public theorem tensor_multiplier_periodic (η : Mollifier) (d v D : ℝ) (l : ℝ≥0∞)
    {n : ℕ} {g : (Fin (n + 2) → Plane) → ℝ} (hg : IsPeriodicTest l g) :
    IsPeriodicTest l (tensorSquare (multiplierChange η d v l D g)) := by
  have hφ : IsPeriodicTest l (multiplierChange η d v l D g) := by
    intro β hβ X
    have H : β 0 - β 1 ∈ lattice l := by
      rw [sub_eq_add_neg]
      exact KPZ.add_mem_lattice (hβ 0) (WeightAux.neg_mem_lattice (hβ 1))
    unfold multiplierChange torusPotential
    rw [hg β hβ X]
    simp only [Pi.add_apply, add_sub_add_comm]
    rw [WeightAux.periodize_add_lattice l _ _ H, WeightAux.periodize_add_lattice l _ _ H]
  intro β hβ X
  unfold tensorSquare
  rw [show (fun i => (X + β) (Fin.castAdd (n + 2) i)) =
    (fun i => X (Fin.castAdd (n + 2) i)) + (fun i => β (Fin.castAdd (n + 2) i)) from rfl,
    show (fun i => (X + β) (Fin.natAdd (n + 2) i)) =
    (fun i => X (Fin.natAdd (n + 2) i)) + (fun i => β (Fin.natAdd (n + 2) i)) from rfl,
    hφ _ (fun i => hβ (Fin.castAdd (n + 2) i)), hφ _ (fun i => hβ (Fin.natAdd (n + 2) i))]

public theorem weightedKernel_periodic_end (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞) {n : ℕ}
    (S t : ℝ) (Z : Fin n → Plane) : IsPeriodicTest l (weightedKernel η d v l S t Z) := by
  intro β hβ X
  unfold weightedKernel
  rw [attractedKernel_periodic_end η d v l t Z β hβ X]
  have h : torusHeat l (S - t) (X + β) = torusHeat l (S - t) X := by
    unfold torusHeat
    exact Finset.prod_congr rfl fun i _ => WeightAux.periodize_add_lattice _ _ _ (hβ i)
  rw [h]

public theorem tensorSquare_abs_le {k : ℕ} {g : (Fin k → Plane) → ℝ}
    (hg : ∀ X, |g X| ≤ 1) (X : Fin (k + k) → Plane) : |tensorSquare g X| ≤ 1 := by
  rw [tensorSquare, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hg _)).trans (hg _)

public theorem tensorSquare_lipschitz {k : ℕ} {g : (Fin k → Plane) → ℝ} {L : ℝ}
    (hg : ContDiff ℝ 1 g) (hg₀ : ∀ X, |g X| ≤ 1) (hL : ∀ X, ‖fderiv ℝ g X‖ ≤ L)
    (X Y : Fin (k + k) → Plane) : |tensorSquare g X - tensorSquare g Y| ≤ 2 * L * ‖X - Y‖ := by
  have hL₀ := (norm_nonneg _).trans (hL 0)
  have hh (U V : Fin k → Plane) : |g U - g V| ≤ L * ‖U - V‖ :=
    (convex_univ : Convex ℝ (univ : Set (Fin k → Plane))).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => hg.differentiable (by norm_num) p) (fun p _ => hL p) (mem_univ _) (mem_univ _)
  have hp (f : Fin k → Fin (k + k)) : (‖(fun i => X (f i)) - (fun i => Y (f i))‖ : ℝ) ≤ ‖X - Y‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm (X - Y) (f i)
  let A (P : Fin (k + k) → Plane) := g (fun i => P (Fin.castAdd k i))
  let B (P : Fin (k + k) → Plane) := g (fun i => P (Fin.natAdd k i))
  have hA := (hh _ _).trans (mul_le_mul_of_nonneg_left (hp (Fin.castAdd k)) hL₀)
  have hB := (hh _ _).trans (mul_le_mul_of_nonneg_left (hp (Fin.natAdd k)) hL₀)
  change |A X * B X - A Y * B Y| ≤ _
  rw [show A X * B X - A Y * B Y =
    (A X - A Y) * B X + A Y * (B X - B Y) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  have ha := mul_le_mul hA (hg₀ (fun i => X (Fin.natAdd k i))) (abs_nonneg _) (by positivity)
  have hb := mul_le_mul (hg₀ (fun i => Y (Fin.castAdd k i))) hB (abs_nonneg _) zero_le_one
  linarith

end KPZ.ContactSquare
