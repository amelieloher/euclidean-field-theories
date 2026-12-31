module

public import SigmaModel.Defs.Reflection.Periods

/-!
# Identities for period lattices (x.s16.periods; L6644, L7046, L7110, L7122, L7174–L7185, L7258)

Proved lemmas for the users of `quotientPartition`: diagonal periods give the rectangle, a change of basis or an
exchange of the axes changes nothing. No condition on the periods is needed.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace SigmaModel

/-- L7046, L7110: the diagonal matrix gives the periods of the rectangle. -/
theorem periodLattice_diagonal (t w : ℕ) :
    Bg.periodLattice !![(t : ℤ), 0; 0, w] = (Bg.reduceSite t w).ker := by
  ext x
  rw [AddMonoidHom.mem_ker]
  change (∃ z, Matrix.toLin' _ z = x) ↔ ((x 0 : ZMod t), (x 1 : ZMod w)) = 0
  rw [Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨⟨z 0, by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩,
      ⟨z 1, by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨![a, b], ?_⟩
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha, hb]

/-- L6644, L7110: a unimodular change of the columns leaves the period lattice alone. -/
theorem periodLattice_mul (D U : Matrix (Fin 2) (Fin 2) ℤ) (hU : IsUnit U.det) :
    Bg.periodLattice (D * U) = Bg.periodLattice D := by
  ext x
  change (∃ z, Matrix.toLin' _ z = x) ↔ ∃ z, Matrix.toLin' _ z = x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨U *ᵥ z, by simp⟩
  · rintro ⟨z, rfl⟩
    refine ⟨U⁻¹ *ᵥ z, ?_⟩
    simp [Matrix.mul_nonsing_inv U hU]

/-- Equal period lattices have the same partition function, whatever the finiteness instances. -/
theorem quotientPartition_eq {Γ Γ' : AddSubgroup Bg.Lattice} (h : Γ = Γ')
    [Finite (Bg.Lattice ⧸ Γ)] [Finite (Bg.Lattice ⧸ Γ')] (n : ℕ) (β : ℝ) :
    quotientPartition Γ n β = quotientPartition Γ' n β := by
  subst h; rfl

/-- `Z_β(t, w)` of the paper as a value of `Z_β(D)` (L6644). -/
theorem quotientPartition_diagonal (t w : ℕ) [NeZero t] [NeZero w]
    [Finite (Bg.Lattice ⧸ Bg.periodLattice !![(t : ℤ), 0; 0, w])] (n : ℕ) (β : ℝ) :
    quotientPartition (Bg.periodLattice !![(t : ℤ), 0; 0, w]) n β = partitionFn β t w n := by
  rw [quotientPartition_eq (periodLattice_diagonal t w), (quotientPeriod_rectangle n t w β).1]

/-- A signed permutation of the steps does not change the energy on the same finite group. -/
theorem periodEnergy_signed {G : Type*} [AddCommGroup G] [Fintype G] (π : Bg.Lattice →+ G)
    (e : Bg.Lattice →+ Bg.Lattice) (σ : Equiv.Perm (Fin 2))
    (he : ∀ i, e (Bg.latticeStep i) = Bg.latticeStep (σ i) ∨
      e (Bg.latticeStep i) = -Bg.latticeStep (σ i)) {n : ℕ} (β : ℝ) (q : Config G n) :
    periodEnergy (π.comp e) β q = periodEnergy π β q := by
  unfold periodEnergy
  refine Eq.trans ?_ (Equiv.sum_comp σ fun j => ∑ x : G,
    β / 2 * ‖(q x : Amb n) - q (x + π (Bg.latticeStep j))‖ ^ 2)
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases he i with h | h
  · simp only [AddMonoidHom.comp_apply, h]
  · simp only [AddMonoidHom.comp_apply, h, map_neg]
    rw [← Equiv.sum_comp (Equiv.addRight (π (Bg.latticeStep (σ i))))]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight, add_neg_cancel_right]
    rw [norm_sub_rev]

/-- Exchange of the axes. -/
def swapLattice : Bg.Lattice ≃+ Bg.Lattice where
  toFun x := ![x 1, x 0]
  invFun x := ![x 1, x 0]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl

/-- Two presentations which differ by the exchange of the axes have the same partition function. -/
theorem periodPartition_swap {G G' : Type*} [AddCommGroup G] [AddCommGroup G'] [Fintype G]
    [Fintype G'] (π : Bg.Lattice →+ G) (π' : Bg.Lattice →+ G') (e : G ≃+ G')
    (he : ∀ x, e (π x) = π' (swapLattice x)) (n : ℕ) (β : ℝ) :
    periodPartition π n β = periodPartition π' n β := by
  have hσ (i : Fin 2) : swapLattice.toAddMonoidHom (Bg.latticeStep i) =
      Bg.latticeStep (Equiv.swap 0 1 i) ∨
      swapLattice.toAddMonoidHom (Bg.latticeStep i) = -Bg.latticeStep (Equiv.swap 0 1 i) := by
    left
    funext j
    fin_cases i <;> fin_cases j <;> simp [swapLattice, Bg.latticeStep]
  rw [(period_congr π (π'.comp swapLattice.toAddMonoidHom) e he n β).1]
  simp only [periodPartition, periodEnergy_signed _ _ _ hσ]

/-- L7174–L7181: the second basis and transfer along the second axis. `w = c y`, `c = 625 m`. -/
theorem quotientPartition_secondAxis (t y c : ℕ) (n : ℕ) (β : ℝ)
    [Finite (Bg.Lattice ⧸ Bg.periodLattice !![(t : ℤ), 0; y, c * y])]
    [Finite (Bg.Lattice ⧸ Bg.periodLattice !![(y : ℤ), 0; t, c * t])] :
    quotientPartition (Bg.periodLattice !![(t : ℤ), 0; y, c * y]) n β =
      quotientPartition (Bg.periodLattice !![(y : ℤ), 0; t, c * t]) n β := by
  have hmap : (Bg.periodLattice !![(t : ℤ), 0; y, c * y]).map swapLattice.toAddMonoidHom =
      Bg.periodLattice !![(y : ℤ), 0; t, c * t] := by
    have h1 : !![(t : ℤ), 0; y, c * y] * !![1, (c : ℤ); 0, -1] = !![(t : ℤ), c * t; y, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [← periodLattice_mul _ !![1, (c : ℤ); 0, -1] (by simp [Matrix.det_fin_two]), h1]
    ext x
    rw [AddSubgroup.mem_map]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      refine ⟨z, ?_⟩
      funext i
      fin_cases i <;> simp [swapLattice, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rintro ⟨z, rfl⟩
      refine ⟨_, ⟨z, rfl⟩, ?_⟩
      funext i
      fin_cases i <;> simp [swapLattice, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  let _ := Fintype.ofFinite (Bg.Lattice ⧸ Bg.periodLattice !![(t : ℤ), 0; y, c * y])
  let _ := Fintype.ofFinite (Bg.Lattice ⧸ Bg.periodLattice !![(y : ℤ), 0; t, c * t])
  exact periodPartition_swap _ _ (QuotientAddGroup.congr _ _ swapLattice hmap) (fun _ => rfl) n β

/-- L2779, L7122, L7258: exchange of the sides of a rectangle, all sides at least one. -/
theorem partitionFn_swap (n t w : ℕ) [NeZero t] [NeZero w] (β : ℝ) :
    partitionFn β t w n = partitionFn β w t n := by
  rw [← periodPartition_reduceSite, ← periodPartition_reduceSite]
  exact periodPartition_swap _ _ (AddEquiv.prodComm : Site t w ≃+ Site w t)
    (fun x => by simp [Bg.reduceSite, swapLattice]) n β

end SigmaModel
