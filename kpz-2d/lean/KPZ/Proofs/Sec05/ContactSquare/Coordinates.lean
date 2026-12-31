module

public import KPZ.Statements.Sec05.Contacts
import KPZ.Proofs.Sec05.ContactSquare.Diffusion
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Coordinates for two prescribed contacts

The two pairs in Step 2 of the proof of Proposition 5.13 have positions
(y_i+z_i/2,y_i-z_i/2). The other positions have no difference coordinate.
-/

open InnerProductSpace Laplacian

namespace KPZ.ContactSquare

/-- Label the first members of the two contacts, their second members, and the other positions. -/
public abbrev ContactLabels (m : ℕ) := Fin 2 ⊕ Fin 2 ⊕ Fin m

/-- Reconstruct the positions from the two centers, the remaining positions, and the differences. -/
@[expose] public noncomputable def contactPositions {m n : ℕ} (e : ContactLabels m ≃ Fin n)
    (y : Fin (2 + m) → Plane) (z : Fin 2 → Plane) : Fin n → Plane :=
  fun i => match e.symm i with
  | .inl j => y (Fin.castAdd m j) + (1 / 2 : ℝ) • z j
  | .inr (.inl j) => y (Fin.castAdd m j) - (1 / 2 : ℝ) • z j
  | .inr (.inr j) => y (Fin.natAdd 2 j)

private theorem positions_apply_left {m n : ℕ} (e : ContactLabels m ≃ Fin n)
    (y : Fin (2 + m) → Plane) (z : Fin 2 → Plane) (j : Fin 2) :
    contactPositions e y z (e (.inl j)) = y (Fin.castAdd m j) + (1 / 2 : ℝ) • z j := by
  simp only [contactPositions, Equiv.symm_apply_apply]

private theorem positions_apply_right {m n : ℕ} (e : ContactLabels m ≃ Fin n)
    (y : Fin (2 + m) → Plane) (z : Fin 2 → Plane) (j : Fin 2) :
    contactPositions e y z (e (.inr (.inl j))) = y (Fin.castAdd m j) - (1 / 2 : ℝ) • z j := by
  simp only [contactPositions, Equiv.symm_apply_apply]

private theorem positions_apply_other {m n : ℕ} (e : ContactLabels m ≃ Fin n)
    (y : Fin (2 + m) → Plane) (z : Fin 2 → Plane) (j : Fin m) :
    contactPositions e y z (e (.inr (.inr j))) = y (Fin.natAdd 2 j) := by
  simp only [contactPositions, Equiv.symm_apply_apply]

/-- The transformation to the two contact differences and the centers is smooth. -/
public theorem contactPositions_contDiff {m n : ℕ} (e : ContactLabels m ≃ Fin n)
    {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : (Fin (2 + m) → Plane) × (Fin 2 → Plane) =>
      contactPositions e p.1 p.2) := by
  refine contDiff_pi.mpr fun i => ?_
  cases hi : e.symm i with
  | inl j =>
    simp only [contactPositions, hi]
    exact ((contDiff_apply ℝ Plane _).comp contDiff_fst).add
      (((contDiff_apply ℝ Plane _).comp contDiff_snd).const_smul _)
  | inr j =>
    cases j with
    | inl j =>
      simp only [contactPositions, hi]
      exact ((contDiff_apply ℝ Plane _).comp contDiff_fst).sub
        (((contDiff_apply ℝ Plane _).comp contDiff_snd).const_smul _)
    | inr j =>
      simp only [contactPositions, hi]
      exact (contDiff_apply ℝ Plane _).comp contDiff_fst

private theorem update_eq_add_single {n : ℕ} (x : Fin n → Plane) (i : Fin n) (u : Plane) :
    Function.update x i (x i + u) = x + Pi.single i u := by
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [hj]

private theorem positions_update_center {m n : ℕ} (e : ContactLabels m ≃ Fin n)
    (y : Fin (2 + m) → Plane) (z : Fin 2 → Plane) (j : Fin 2) (u : Plane) :
    contactPositions e (Function.update y (Fin.castAdd m j) (y (Fin.castAdd m j) + u)) z =
      contactPositions e y z + Pi.single (e (.inl j)) u + Pi.single (e (.inr (.inl j))) u := by
  funext a
  obtain ⟨a, rfl⟩ := e.surjective a
  cases a with
  | inl k =>
    by_cases h : k = j
    · subst k
      simp only [positions_apply_left, Function.update_self, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (show e (.inl j) ≠ e (.inr (.inl j)) by simp), add_zero]
      abel
    · simp [positions_apply_left, Function.update_of_ne (show Fin.castAdd m k ≠ Fin.castAdd m j
        from fun hh => h (Fin.castAdd_injective m 2 hh)), Pi.single_eq_of_ne, h]
  | inr a =>
    cases a with
    | inl k =>
      by_cases h : k = j
      · subst k
        simp only [positions_apply_right, Function.update_self, Pi.add_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (show e (.inr (.inl j)) ≠ e (.inl j) by simp), add_zero]
        abel
      · simp [positions_apply_right, Function.update_of_ne (show Fin.castAdd m k ≠ Fin.castAdd m j
          from fun hh => h (Fin.castAdd_injective m 2 hh)), Pi.single_eq_of_ne, h]
    | inr k =>
      simp [positions_apply_other, Function.update_of_ne (show Fin.natAdd 2 k ≠ Fin.castAdd m j
        from fun hh => by
          have h := congrArg Fin.val hh
          have := j.isLt
          simp only [Fin.val_natAdd, Fin.val_castAdd] at h
          omega), Pi.single_eq_of_ne]

private theorem positions_update_difference {m n : ℕ} (e : ContactLabels m ≃ Fin n)
    (y : Fin (2 + m) → Plane) (z : Fin 2 → Plane) (j : Fin 2) (u : Plane) :
    contactPositions e y (Function.update z j (z j + u)) =
      contactPositions e y z + (1 / 2 : ℝ) •
        (Pi.single (e (.inl j)) u - Pi.single (e (.inr (.inl j))) u) := by
  funext a
  obtain ⟨a, rfl⟩ := e.surjective a
  cases a with
  | inl k =>
    by_cases h : k = j
    · subst k
      simp only [positions_apply_left, Function.update_self, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne
          (show e (.inl j) ≠ e (.inr (.inl j)) by simp), sub_zero, smul_add]
      abel
    · simp [positions_apply_left, Pi.single_eq_of_ne, h]
  | inr a =>
    cases a with
    | inl k =>
      by_cases h : k = j
      · subst k
        simp only [positions_apply_right, Function.update_self, Pi.add_apply, Pi.smul_apply,
          Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne
            (show e (.inr (.inl j)) ≠ e (.inl j) by simp), zero_sub, smul_add, smul_neg]
        abel
      · simp [positions_apply_right, Pi.single_eq_of_ne, h]
    | inr k =>
      simp [positions_apply_other, Pi.single_eq_of_ne]

private theorem positions_update_other {m n : ℕ} (e : ContactLabels m ≃ Fin n)
    (y : Fin (2 + m) → Plane) (z : Fin 2 → Plane) (j : Fin m) (u : Plane) :
    contactPositions e (Function.update y (Fin.natAdd 2 j) (y (Fin.natAdd 2 j) + u)) z =
      contactPositions e y z + Pi.single (e (.inr (.inr j))) u := by
  have hre (k : Fin 2) : Fin.castAdd m k ≠ Fin.natAdd 2 j := by
    intro hh
    have h := congrArg Fin.val hh
    have := k.isLt
    simp only [Fin.val_natAdd, Fin.val_castAdd] at h
    omega
  funext a
  obtain ⟨a, rfl⟩ := e.surjective a
  cases a with
  | inl k => simp [positions_apply_left, Function.update_of_ne (hre k), Pi.single_eq_of_ne]
  | inr a =>
    cases a with
    | inl k => simp [positions_apply_right, Function.update_of_ne (hre k), Pi.single_eq_of_ne]
    | inr k =>
      by_cases h : k = j
      · subst k
        simp [positions_apply_other]
      · simp [positions_apply_other, Function.update_of_ne (show Fin.natAdd 2 k ≠ Fin.natAdd 2 j
          from fun hh => h (Fin.natAdd_injective 2 m hh)), Pi.single_eq_of_ne, h]

private theorem laplacian_shift (f : Plane → ℝ) (x : Plane) :
    Δ (fun u => f (x + u)) 0 = Δ f x := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_add_left, add_zero]

/-- In contact coordinates the operator (rac12sum_jDelta_{x_j}) has coefficients
(1/4) for the centers, (1/2) for the untouched positions and (1) for each difference. -/
public theorem contactPositions_diffusion {m n : ℕ} (e : ContactLabels m ≃ Fin n)
    (f : (Fin n → Plane) → ℝ) (hf : ContDiff ℝ 2 f)
    (y : Fin (2 + m) → Plane) (z : Fin 2 → Plane) :
    let X := contactPositions e y z
    (∑ i, Δ (fun u => f (Function.update X i u)) (X i)) / 2 =
      (∑ j : Fin 2, (1 / 4 : ℝ) *
        Δ (fun u => f (contactPositions e (Function.update y (Fin.castAdd m j) u) z))
          (y (Fin.castAdd m j))) +
      (∑ j : Fin m, (1 / 2 : ℝ) *
        Δ (fun u => f (contactPositions e (Function.update y (Fin.natAdd 2 j) u) z))
          (y (Fin.natAdd 2 j))) +
      ∑ j : Fin 2, Δ (fun u => f (contactPositions e y (Function.update z j u))) (z j) := by
  intro X
  let L (i : Fin n) := ContinuousLinearMap.single ℝ (fun _ : Fin n => Plane) i
  have hX (i : Fin n) : Δ (fun u => f (Function.update X i u)) (X i) =
      Δ (fun u => f (X + L i u)) 0 := by
    rw [← laplacian_shift (fun u => f (Function.update X i u)) (X i)]
    simp_rw [update_eq_add_single]
    rfl
  have hC (j : Fin 2) :
      Δ (fun u => f (contactPositions e (Function.update y (Fin.castAdd m j) u) z))
          (y (Fin.castAdd m j)) =
        Δ (fun u => f (X + (L (e (.inl j)) + L (e (.inr (.inl j)))) u)) 0 := by
    rw [← laplacian_shift]
    simp_rw [positions_update_center]
    simp only [L, add_apply, ContinuousLinearMap.single_apply, add_assoc, X]
  have hD (j : Fin 2) :
      Δ (fun u => f (contactPositions e y (Function.update z j u))) (z j) =
        Δ (fun u => f (X + ((1 / 2 : ℝ) • (L (e (.inl j)) - L (e (.inr (.inl j))))) u)) 0 := by
    rw [← laplacian_shift]
    simp_rw [positions_update_difference]
    rfl
  have hO (j : Fin m) :
      Δ (fun u => f (contactPositions e (Function.update y (Fin.natAdd 2 j) u) z))
          (y (Fin.natAdd 2 j)) = Δ (fun u => f (X + L (e (.inr (.inr j))) u)) 0 := by
    rw [← laplacian_shift]
    simp_rw [positions_update_other]
    rfl
  have hpair (j : Fin 2) :=
    split_contact_diffusion hf X (L (e (.inl j))) (L (e (.inr (.inl j))))
  simp_rw [hX, hC, hD, hO]
  rw [← e.sum_comp (fun i => Δ (fun u => f (X + L i u)) 0)]
  simp only [Fintype.sum_sum_type]
  rw [show ∀ a b c : ℝ, (a + (b + c)) / 2 = (a + b) / 2 + (1 / 2 : ℝ) * c by
    intros; ring, ← Finset.sum_add_distrib, Finset.sum_div]
  simp_rw [hpair]
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  ring

end KPZ.ContactSquare
