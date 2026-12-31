module

public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import Mathlib.Analysis.Real.Sqrt

/-! Nested constant samples for the tile telescope of L6320–L6339. -/

public section

namespace SigmaModel.MassTestResidual

open CostTuples

noncomputable section

/-- Summation over the embedded child squares of a square. -/
theorem sum_child_tiles {R s m : ℕ} (hs : 0 < s) (hR : s * m ≤ R)
    (o : Site R R) (f : Site R R → ℝ) :
    (∑ x ∈ square o (s * m), f x) =
      ∑ p : Fin m × Fin m, ∑ x ∈ square (childSquareCorner o s p) s, f x := by
  classical
  let E (p : Fin m × Fin m) := square (childSquareCorner o s p) s
  obtain ⟨hsub, hdis, hcover⟩ := child_squares hR hs o
  have he : Finset.univ.biUnion E = square o (s * m) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨p, hp⟩ => (hsub p).1 hp, hcover x⟩
  rw [← he, Finset.sum_biUnion]
  intro p _ q _ hne
  exact hdis p q hne

/-- The sum of square roots of the local energies has a cardinality factor. -/
theorem sum_sqrt_le {ι : Type*} [Fintype ι] (e : ι → ℝ) (he : ∀ p, 0 ≤ e p) :
    (∑ p, √(e p)) ≤ √(Fintype.card ι) * √(∑ p, e p) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : ι => (1 : ℝ))
    (fun p => √(e p))
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Real.sq_sqrt (he _)] using h

/-- A finite collection of charges, energies and rotation coefficients. -/
structure TileCharges {R : ℕ} (L j M : ℕ) (X : Finset (Site R R)) where
  charge : Site R R → ℝ
  energy : Site R R → ℝ
  profile : Site R R → ℝ
  cost : ℕ → ℝ
  lip : ℝ
  energy_nonneg : ∀ x, 0 ≤ energy x
  cost_nonneg : ∀ i, 0 ≤ cost i
  lip_nonneg : 0 ≤ lip
  tile : ∀ i ≤ j, ∀ a : Site R R, square a (L ^ i) ⊆ X →
    |∑ x ∈ square a (L ^ i), charge x| ≤
      (L : ℝ) ^ i * cost i * √(∑ x ∈ square a (L ^ i), energy x)
  profile_bound : ∀ x ∈ X, |profile x| ≤ 1
  diff : ∀ x ∈ X, ∀ u v : ℕ, u < M → v < M → squareCorner x u v ∈ X →
    |profile (squareCorner x u v) - profile x| ≤ lip * (max u v : ℕ)

namespace TileCharges

variable {R L j M : ℕ} {X : Finset (Site R R)} (T : TileCharges L j M X)

@[expose] def variation (i : ℕ) : ℝ :=
  ∑ m ∈ Finset.range i, T.lip * (L : ℝ) ^ (m + 1) * T.cost m

theorem variation_nonneg (i : ℕ) : 0 ≤ T.variation i :=
  Finset.sum_nonneg fun m _ => by
    exact mul_nonneg (mul_nonneg T.lip_nonneg (by positivity)) (T.cost_nonneg m)

private theorem energy_sum_nonneg (a : Site R R) (s : ℕ) :
    0 ≤ ∑ x ∈ square a s, T.energy x :=
  Finset.sum_nonneg fun x _ => T.energy_nonneg x

private theorem child_diff {i : ℕ} (hL : 0 < L) (hM : L ^ (i + 1) ≤ M)
    (a : Site R R) (ha : square a (L ^ (i + 1)) ⊆ X)
    (p : Fin L × Fin L) :
    |T.profile (childSquareCorner a (L ^ i) p) - T.profile a| ≤
      T.lip * (L : ℝ) ^ (i + 1) := by
  have hpos : 0 < L ^ i := pow_pos hL _
  have h₁ : L ^ i * p.1.val < L ^ (i + 1) := by
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_left p.1.isLt hpos
  have h₂ : L ^ i * p.2.val < L ^ (i + 1) := by
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_pos_left p.2.isLt hpos
  have hcorner (u v : ℕ) (hu : u < L ^ (i + 1)) (hv : v < L ^ (i + 1)) :
      squareCorner a u v ∈ X := ha (mem_square_coords.mpr ⟨u, hu, v, hv, rfl⟩)
  have ha' : a ∈ X := by
    simpa [squareCorner, show ((0 : ZMod R), (0 : ZMod R)) = 0 from rfl] using
      hcorner 0 0 (pow_pos hL _) (pow_pos hL _)
  refine (T.diff a ha' _ _ (h₁.trans_le hM) (h₂.trans_le hM)
    (hcorner _ _ h₁ h₂)).trans ?_
  apply mul_le_mul_of_nonneg_left _ T.lip_nonneg
  exact_mod_cast max_le h₁.le h₂.le

private theorem combine_children {s m : ℕ} (hs : 0 < s) (hR : s * m ≤ R)
    (a : Site R R) (f : Site R R → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hchild : ∀ p : Fin m × Fin m,
      |∑ x ∈ square (childSquareCorner a s p) s, f x| ≤
        C * √(∑ x ∈ square (childSquareCorner a s p) s, T.energy x)) :
    |∑ x ∈ square a (s * m), f x| ≤
      C * m * √(∑ x ∈ square a (s * m), T.energy x) := by
  rw [sum_child_tiles hs hR a f]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun p _ => hchild p)).trans ?_
  rw [← Finset.mul_sum]
  have h := sum_sqrt_le (fun p : Fin m × Fin m =>
    ∑ x ∈ square (childSquareCorner a s p) s, T.energy x)
    (fun p => T.energy_sum_nonneg _ _)
  rw [← sum_child_tiles hs hR a T.energy] at h
  simp only [Fintype.card_prod, Fintype.card_fin, ← pow_two, Nat.cast_pow,
    Real.sqrt_sq (Nat.cast_nonneg m)] at h
  calc
    _ ≤ C * (m * √(∑ x ∈ square a (s * m), T.energy x)) :=
      mul_le_mul_of_nonneg_left h hC
    _ = _ := by ring

/-- The weighted pairing after removing the anchor value, by induction on the tile scale. -/
theorem variation_bound (hL : 0 < L) (hM : M ≤ R) :
    ∀ i ≤ j, L ^ i ≤ M → ∀ a : Site R R, square a (L ^ i) ⊆ X →
      |∑ x ∈ square a (L ^ i), (T.profile x - T.profile a) * T.charge x| ≤
        (L : ℝ) ^ i * T.variation i * √(∑ x ∈ square a (L ^ i), T.energy x) := by
  intro i
  induction i with
  | zero =>
    intro _ _ a _
    have he : square a 1 = {a} := by
      ext x
      simp [mem_square_coords, squareCorner, show ((0 : ZMod R), (0 : ZMod R)) = 0 from rfl]
    simp [he, variation]
  | succ i ih =>
    intro hij hiM a ha
    have hs : 0 < L ^ i := pow_pos hL _
    have hR : L ^ i * L ≤ R := by rw [← pow_succ]; exact hiM.trans hM
    have hiM' : L ^ i ≤ M := by
      apply le_trans _ hiM
      rw [pow_succ]
      exact Nat.le_mul_of_pos_right _ hL
    let f (x : Site R R) := (T.profile x - T.profile a) * T.charge x
    obtain ⟨hsub, _, _⟩ := child_squares hR hs a
    have hchild (p : Fin L × Fin L) :
        |∑ x ∈ square (childSquareCorner a (L ^ i) p) (L ^ i), f x| ≤
          (L : ℝ) ^ i * T.variation (i + 1) *
            √(∑ x ∈ square (childSquareCorner a (L ^ i) p) (L ^ i), T.energy x) := by
      let b := childSquareCorner a (L ^ i) p
      let Q := square b (L ^ i)
      have hQ : Q ⊆ X := (hsub p).1.trans (by simpa only [pow_succ] using ha)
      have hv := ih (by omega) hiM' b hQ
      have ht := T.tile i (by omega) b hQ
      have hd := T.child_diff hL hiM a ha p
      have he : (∑ x ∈ Q, f x) =
          (∑ x ∈ Q, (T.profile x - T.profile b) * T.charge x) +
            (T.profile b - T.profile a) * (∑ x ∈ Q, T.charge x) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by dsimp [f]; ring
      change |∑ x ∈ Q, f x| ≤ _
      rw [he]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      refine (add_le_add hv (mul_le_mul hd ht (abs_nonneg _)
        (mul_nonneg T.lip_nonneg (by positivity)))).trans_eq ?_
      have hvar : T.variation (i + 1) = T.variation i + T.lip * (L : ℝ) ^ (i + 1) *
          T.cost i := Finset.sum_range_succ _ _
      rw [hvar]
      dsimp only [b]
      ring
    have h := T.combine_children hs hR a f ((L : ℝ) ^ i * T.variation (i + 1))
      (mul_nonneg (by positivity) (T.variation_nonneg _)) hchild
    rw [← pow_succ] at h
    convert h using 1
    rw [pow_succ]
    ring

/-- Restore the anchor value at the top tile scale. -/
theorem tile_profile (hL : 0 < L) (hM : M ≤ R) (hjM : L ^ j ≤ M)
    (a : Site R R) (ha : square a (L ^ j) ⊆ X) :
    |∑ x ∈ square a (L ^ j), T.profile x * T.charge x| ≤
      (L : ℝ) ^ j * (T.variation j + T.cost j) *
        √(∑ x ∈ square a (L ^ j), T.energy x) := by
  have ha' : a ∈ X := ha (mem_square_coords.mpr ⟨0, pow_pos hL _, 0, pow_pos hL _, by
    simp [squareCorner]⟩)
  have he : (∑ x ∈ square a (L ^ j), T.profile x * T.charge x) =
      (∑ x ∈ square a (L ^ j), (T.profile x - T.profile a) * T.charge x) +
        T.profile a * (∑ x ∈ square a (L ^ j), T.charge x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add (T.variation_bound hL hM j le_rfl hjM a ha)
    ((mul_le_of_le_one_left (abs_nonneg _) (T.profile_bound a ha')).trans
      (T.tile j le_rfl a ha))).trans_eq ?_
  ring

/-- Combine all top-scale tiles in the box. -/
theorem box_profile (hL : 0 < L) (k : ℕ) (hM : M = L ^ k * L ^ j) (hR : M ≤ R)
    (a : Site R R) (hX : X = square a M) :
    |∑ x ∈ X, T.profile x * T.charge x| ≤
      M * (T.variation j + T.cost j) * √(∑ x ∈ X, T.energy x) := by
  have hs : 0 < L ^ j := pow_pos hL _
  have he : L ^ j * L ^ k = M := by rw [hM, mul_comm]
  have hsize : L ^ j ≤ M := by
    rw [← he]
    exact Nat.le_mul_of_pos_right _ (pow_pos hL _)
  have hr : L ^ j * L ^ k ≤ R := he ▸ hR
  obtain ⟨hsub, _, _⟩ := child_squares hr hs a
  have h := T.combine_children hs hr a (fun x => T.profile x * T.charge x)
    ((L : ℝ) ^ j * (T.variation j + T.cost j))
    (mul_nonneg (by positivity) (add_nonneg (T.variation_nonneg _) (T.cost_nonneg _)))
    (fun p => T.tile_profile hL hR hsize _ ((hsub p).1.trans (by rw [he, ← hX])))
  rw [he, ← hX] at h
  convert h using 1
  have he' : (M : ℝ) = (L : ℝ) ^ j * (L : ℝ) ^ k := by exact_mod_cast he.symm
  push_cast
  rw [he']
  ring

end TileCharges

end

end SigmaModel.MassTestResidual
