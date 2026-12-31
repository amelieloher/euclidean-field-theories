module

public import Phi44.Proofs.S7b.Cumul.Local

/-!
# Index positions of the local pieces

An indexed factor uses its existing sites. A scalar factor uses one site
for its coordinate difference. The numbering of all contracted indices
is the equivalence in the statements.
-/

open Finset
open scoped Matrix

namespace Phi44.Proofs

variable {M M' : ℕ} [NeZero M] {l k : ℕ}

/-- A scalar factor contributes one position, and each other factor contributes
one position per tensor index. -/
public abbrev cumulantSlots (n : ℕ) : Type := Fin (max 1 n)

@[expose] public def cumulantFirst (n : ℕ) : cumulantSlots n :=
  ⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 n)⟩

@[expose] public def cumulantIndex {n : ℕ} (i : Fin n) : cumulantSlots n :=
  Fin.castLE (le_max_right 1 n) i

/-- The extra slot for a scalar factor adds at most one position per factor. -/
public theorem cumulant_slots_card (n : Fin l → ℕ) (e : (Σ j, Fin (n j)) ≃ Fin k) :
    Fintype.card (Σ j, cumulantSlots (n j)) ≤ k + l := by
  have he := Fintype.card_congr e
  simp only [Fintype.card_sigma, Fintype.card_fin] at he
  rw [Fintype.card_sigma]
  simp only [cumulantSlots, Fintype.card_fin]
  calc
    _ ≤ ∑ j, (n j + 1) := sum_le_sum fun j _ => max_le (by omega) (by omega)
    _ = _ := by rw [sum_add_distrib, he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_id]

private theorem index_equiv {n : ℕ} (hn : 0 < n) :
    Function.Bijective (cumulantIndex : Fin n → cumulantSlots n) := by
  have h : max 1 n = n := max_eq_right hn
  exact (finCongr h.symm).bijective

private theorem index_first {n : ℕ} (hn : 0 < n) :
    cumulantIndex (⟨0, hn⟩ : Fin n) = cumulantFirst n := rfl

/-- The local part associated with an assignment of fine sites to the slots. -/
@[expose] public noncomputable def cumulantPiece {n : ℕ}
    (F : TorusField M → (Fin n → TorusSite M) → ℝ)
    (X : cumulantSlots n → TorusSite M) (φ : TorusField M) : ℝ :=
  if n = 0 then
    cumulantScalarPiece (fun ψ => F ψ (fun i => X (cumulantIndex i)))
      (cumulantEarlier (X (cumulantFirst n))) (X (cumulantFirst n)) φ
  else F φ (fun i => X (cumulantIndex i))

/-- The scalar part of a factor without indices. -/
@[expose] public def cumulantConstant {n : ℕ}
    (F : TorusField M → (Fin n → TorusSite M) → ℝ) : ℝ :=
  if n = 0 then F 0 (fun _ => 0) else 0

/-- The sum of distances from the first site among the slots of one factor. -/
@[expose] public noncomputable def cumulantPieceRadius {n : ℕ} (X : cumulantSlots n → TorusSite M) : ℝ :=
  ∑ i, torusDist (X (cumulantFirst n)) (X i)

/-- The coefficient of a local part in the contracted factor. -/
@[expose] public def cumulantPieceCoeff {n : Fin l → ℕ} (e : (Σ j, Fin (n j)) ≃ Fin k)
    (A : Fin k → Matrix (TorusSite M) (TorusSite M') ℝ) (y : Fin k → TorusSite M')
    (j : Fin l) (X : cumulantSlots (n j) → TorusSite M) : ℝ :=
  ∏ i : Fin (n j), A (e ⟨j, i⟩) (X (cumulantIndex i)) (y (e ⟨j, i⟩))

private abbrev scalarSlotsUnique : Unique (cumulantSlots 0) :=
  ⟨⟨cumulantFirst 0⟩, fun i => Fin.ext (by have hi := i.isLt; omega)⟩

private theorem sum_scalar_slots (f : TorusSite M → ℝ) :
    ∑ X : cumulantSlots 0 → TorusSite M, f (X (cumulantFirst 0)) = ∑ u, f u := by
  let _ := scalarSlotsUnique
  apply Fintype.sum_equiv (Equiv.funUnique _ _)
  intro X
  rfl

/-- Expanding the contraction in slots gives exactly one constant and one finite sum. -/
public theorem cumulant_contracted_expand {n : Fin l → ℕ} (e : (Σ j, Fin (n j)) ≃ Fin k)
    (A : Fin k → Matrix (TorusSite M) (TorusSite M') ℝ) (y : Fin k → TorusSite M')
    (F : (j : Fin l) → TorusField M → (Fin (n j) → TorusSite M) → ℝ)
    (j : Fin l) (φ : TorusField M) :
    contractedFactor e A y F j φ =
      (∑ X, cumulantPieceCoeff e A y j X * cumulantPiece (F j) X φ) + cumulantConstant (F j) := by
  classical
  by_cases hn : n j = 0
  · have haux {s : ℕ} (hs : s = 0) (B : Fin s → TorusSite M → ℝ)
        (G : TorusField M → (Fin s → TorusSite M) → ℝ) :
        (∑ v : Fin s → TorusSite M, G φ v * ∏ i, B i (v i)) =
          (∑ X : cumulantSlots s → TorusSite M,
            (∏ i : Fin s, B i (X (cumulantIndex i))) * cumulantPiece G X φ) +
            cumulantConstant G := by
      subst s
      simp only [cumulantPiece, cumulantConstant, ite_eq_left True.intro,
        Fin.prod_univ_zero, one_mul, mul_one]
      have hX (X : cumulantSlots 0 → TorusSite M) :
          (fun i : Fin 0 => X (cumulantIndex i)) = Fin.elim0 := Subsingleton.elim _ _
      simp only [hX]
      rw [sum_scalar_slots (fun u => cumulantScalarPiece (fun ψ => G ψ Fin.elim0)
        (cumulantEarlier u) u φ), cumulant_scalar_sum]
      have hZ : (fun _ : Fin 0 => (0 : TorusSite M)) = Fin.elim0 := Subsingleton.elim _ _
      rw [hZ, sub_add_cancel]
      exact Fintype.sum_unique _
    exact haux hn (fun i x => A (e ⟨j, i⟩) x (y (e ⟨j, i⟩))) (F j)
  · have hnj : 0 < n j := Nat.pos_of_ne_zero hn
    let eqv : Fin (n j) ≃ cumulantSlots (n j) := Equiv.ofBijective cumulantIndex (index_equiv hnj)
    unfold contractedFactor contract cumulantPieceCoeff cumulantPiece cumulantConstant
    rw [ite_eq_right hn, add_zero]
    simp only [ite_eq_right hn]
    apply Fintype.sum_equiv (Equiv.arrowCongr eqv (Equiv.refl _))
    intro X
    have hX (i : Fin (n j)) :
        Equiv.arrowCongr eqv (Equiv.refl (TorusSite M)) X (cumulantIndex i) = X i :=
      congrArg X (eqv.symm_apply_apply i)
    simp only [hX, mul_comm]

/-- Every part of the expansion satisfies the same local bound. -/
public theorem cumulant_piece_local {n k : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    {r N s : ℝ} (hr : 0 < r) (hN : 1 ≤ N) {w : TorusField M} (hw : ∀ a, 0 ≤ w a)
    {F : TorusField M → (Fin n → TorusSite M) → ℝ} (hF : IsLocalFactor r N s w F)
    (X : cumulantSlots n → TorusSite M) :
    let q := r / (16 * (k + 1))
    let u := X (cumulantFirst n)
    IsLocalFunction q N u
      ((1 + convexExpMass q) * (1 + convexExpMass (r / 2)) * s *
        Real.exp (-q * cumulantPieceRadius X) * cumulantWeightAt r w u)
      (cumulantPiece F X) := by
  dsimp only
  by_cases hn₀ : n = 0
  · subst n
    let _ := scalarSlotsUnique
    have hX : (fun i : Fin 0 => X (cumulantIndex i)) = Fin.elim0 := Subsingleton.elim _ _
    have hD : cumulantPieceRadius X = 0 := by
      unfold cumulantPieceRadius
      rw [Fintype.sum_unique]
      have he : (default : cumulantSlots 0) = cumulantFirst 0 := Subsingleton.elim _ _
      rw [he]
      simp only [torusDist, cdist, sub_self, ZMod.val_zero, min_self, Nat.cast_zero, zero_pow,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, sum_const_zero, Real.sqrt_zero]
    change IsLocalFunction _ _ _ _ (fun φ => cumulantPiece F X φ)
    simpa only [cumulantPiece, ite_eq_left True.intro, hX, hD, mul_zero, Real.exp_zero, mul_one] using
      cumulant_scalar_local hk hr hN hw hF _ _ (cumulant_notMem_earlier (X (cumulantFirst 0)))
  · have hn' : 0 < n := Nat.pos_of_ne_zero hn₀
    let i : Fin n := ⟨0, hn'⟩
    let Z (j : Fin n) := X (cumulantIndex j)
    have hD : (∑ j, torusDist (Z i) (Z j)) = cumulantPieceRadius X := by
      apply Fintype.sum_equiv (Equiv.ofBijective cumulantIndex (index_equiv hn'))
      intro j
      rfl
    have h := cumulant_indexed_local hk hn hr hN hw hF Z i
    dsimp only at h
    rw [hD] at h
    have hi : Z i = X (cumulantFirst n) := congrArg X (index_first hn')
    simp only [hi] at h
    change IsLocalFunction _ _ _ _ (fun φ => cumulantPiece F X φ)
    simpa only [cumulantPiece, ite_eq_right hn₀] using h

omit [NeZero M] in
/-- The local constants are absent at order one because there is a contracted index. -/
public theorem cumulant_constants_zero_or {n : Fin l → ℕ} (e : (Σ j, Fin (n j)) ≃ Fin k)
    (hk : 1 ≤ k) (F : (j : Fin l) → TorusField M → (Fin (n j) → TorusSite M) → ℝ) :
    1 < l ∨ ∀ j, cumulantConstant (F j) = 0 := by
  by_cases hl : 1 < l
  · exact Or.inl hl
  · right
    intro j
    let z := e.symm ⟨0, hk⟩
    have hz : z.1 = j := Fin.ext (by have := z.1.isLt; have := j.isLt; omega)
    have hn : n j ≠ 0 := by rw [← hz]; exact Nat.ne_of_gt (Nat.zero_lt_of_lt z.2.isLt)
    exact ite_eq_right hn

end Phi44.Proofs
