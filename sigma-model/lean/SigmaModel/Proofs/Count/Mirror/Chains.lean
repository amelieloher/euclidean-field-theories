module

public import SigmaModel.Statements.Count.Chain
public import SigmaModel.Defs.Reflection.PeriodLemmas

/-! # Compatible reflected square prefixes (L6944) -/

@[expose] public section

open scoped Matrix

namespace SigmaModel

namespace CountMirror

/-- Prepend one period presentation to a chain of tori. -/
def prepend {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)
    (X : TorusChain) : TorusChain where
  Grp := fun | 0 => G | i + 1 => X.Grp i
  group := fun | 0 => inferInstance | i + 1 => X.group i
  fintype := fun | 0 => inferInstance | i + 1 => X.fintype i
  per := fun | 0 => T | i + 1 => X.per i

/-- Reflect the projection and the section of a torus presentation. -/
def reflectPeriods {G : Type} [AddCommGroup G] (T : Periods G) : Periods G where
  proj := T.proj.comp swapLattice.toAddMonoidHom
  lift x := swapAxes (T.lift x)
  proj_lift x := by
    change T.proj (swapAxes (swapAxes (T.lift x))) = x
    rw [swapAxes_swapAxes, T.proj_lift]

/-- The reflection relates the kernels of both fine and coarse projections. -/
theorem coarse_swap {G G' H H' : Type} [AddCommGroup G] [AddCommGroup G']
    [AddCommGroup H] [AddCommGroup H'] {g : StepGrid}
    {T : Periods G} {T' : Periods G'} {U : Periods H} {U' : Periods H'}
    (e : G ≃+ H) (e' : G' ≃+ H')
    (he : ∀ x, e (T.proj x) = U.proj (swapAxes x))
    (he' : ∀ x, e' (T'.proj x) = U'.proj (swapAxes x))
    (h : Periods.IsCoarse g T T') : Periods.IsCoarse g.swapGrid U U' := by
  intro x
  have hzero (z : Lattice) : U.proj (swapAxes z) = 0 ↔ T.proj z = 0 := by
    rw [← he, map_eq_zero_iff e e.injective]
  have hzero' (z : Lattice) : U'.proj (swapAxes z) = 0 ↔ T'.proj z = 0 := by
    rw [← he', map_eq_zero_iff e' e'.injective]
  rw [← swapAxes_swapAxes x, hzero, h]
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ⟨swapAxes y, (hzero' y).mpr hy, by rw [g.swapGrid_mulVec, ← hxy]⟩
  · rintro ⟨y, hy, hxy⟩
    refine ⟨swapAxes y, (hzero' _).mp (by rwa [swapAxes_swapAxes]), ?_⟩
    apply swapAxes_injective
    rw [swapAxes_swapAxes, ← g.swapGrid_mulVec, swapAxes_swapAxes]
    simpa only [swapAxes_swapAxes] using hxy

theorem long_swap {G H : Type} [AddCommGroup G] [AddCommGroup H]
    {T : Periods G} {U : Periods H} (e : G ≃+ H)
    (he : ∀ x, e (T.proj x) = U.proj (swapAxes x))
    {w : ℝ} (h : T.Long w) : U.Long w := by
  intro z hz hp
  have h0 : T.proj (swapAxes z) = 0 := by
    apply e.injective
    rw [he, swapAxes_swapAxes, hp, map_zero]
  simpa only [euclNorm_swap] using h (swapAxes z) (swapAxes_eq_zero.not.mpr hz) h0

theorem grid_swap (φ : ℝ → ℝ) (L i : ℕ) :
    ((CountGridKind.plus).grid φ L i).swapGrid = (CountGridKind.minus).grid φ L i := by
  cases i with
  | zero => rfl
  | succ i =>
    apply StepGrid.swapGrid_of_isReflective
    change (ordinaryGrid φ L).IsReflective
    simp [StepGrid.IsReflective, ordinaryGrid]

def firstMatrix (φ : ℝ → ℝ) (L t : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  (inclinedGrid φ L).mat * !![(t : ℤ), 0; 0, t]

theorem firstMatrix_det (φ : ℝ → ℝ) {L t : ℕ} (hL : 0 < L) (ht : 0 < t) :
    (firstMatrix φ L t).det ≠ 0 := by
  unfold firstMatrix
  rw [Matrix.det_mul]
  apply mul_ne_zero (countGridMat_det_ne_zero .plus φ hL)
  simp [Matrix.det_fin_two, ht.ne']

noncomputable def finePeriods (φ : ℝ → ℝ) (L t : ℕ) :
    Periods (Lattice ⧸ Bg.periodLattice (firstMatrix φ L t)) :=
  Periods.ofSubgroup _

theorem fine_coarse (φ : ℝ → ℝ) (L t : ℕ) :
    Periods.IsCoarse (inclinedGrid φ L) (finePeriods φ L t) (Periods.square t t) := by
  intro x
  change ((x : Lattice ⧸ Bg.periodLattice (firstMatrix φ L t)) = 0) ↔ _
  rw [QuotientAddGroup.eq_zero_iff, firstMatrix, mem_periodLattice_mul,
    periodLattice_diagonal]
  rfl

/-- The inclined first grid followed by the ordinary square prefix. -/
noncomputable def chain (φ : ℝ → ℝ) (L w j : ℕ) [NeZero L] [NeZero w]
    (reflected : Bool) : TorusChain :=
  let t := towerSide L w j 0
  letI := countPeriodFinite _ (firstMatrix_det φ (Nat.pos_of_ne_zero (NeZero.ne L))
    (Nat.pos_of_ne_zero (NeZero.ne t)))
  letI := Fintype.ofFinite (Lattice ⧸ Bg.periodLattice (firstMatrix φ L t))
  prepend (if reflected then reflectPeriods (finePeriods φ L t) else finePeriods φ L t)
    (rectChain (towerSide L w j) (towerSide L w j))

noncomputable def chainEquiv (φ : ℝ → ℝ) (L w j : ℕ) [NeZero L] [NeZero w] :
    (i : ℕ) → (chain φ L w j false).Grp i ≃+ (chain φ L w j true).Grp i
  | 0 => AddEquiv.refl _
  | _ + 1 => AddEquiv.prodComm

theorem chain_proj (φ : ℝ → ℝ) (L w j : ℕ) [NeZero L] [NeZero w]
    (i : ℕ) (x : Lattice) :
    chainEquiv φ L w j i (((chain φ L w j false).per i).proj x) =
      ((chain φ L w j true).per i).proj (swapAxes x) := by
  cases i with
  | zero =>
    change (finePeriods φ L (towerSide L w j 0)).proj x =
      (finePeriods φ L (towerSide L w j 0)).proj (swapAxes (swapAxes x))
    rw [swapAxes_swapAxes]
  | succ i => rfl

theorem chain_compatible (φ : ℝ → ℝ) (L w j : ℕ) [NeZero L] [NeZero w] :
    (chain φ L w j false).IsCompatible (CountGridKind.plus.grid φ L) (j + 1) := by
  intro i hi
  cases i with
  | zero => exact fine_coarse φ L _
  | succ i =>
    exact rectChain_isCompatible φ L (towerSide L w j) (towerSide L w j) j
      (fun _ hk => towerSide_eq_mul L w hk) (fun _ hk => towerSide_eq_mul L w hk) i
      (by omega)

theorem chain_compatible_reflected (φ : ℝ → ℝ) (L w j : ℕ) [NeZero L] [NeZero w] :
    (chain φ L w j true).IsCompatible (CountGridKind.minus.grid φ L) (j + 1) := by
  intro i hi
  rw [← grid_swap]
  exact coarse_swap (chainEquiv φ L w j i) (chainEquiv φ L w j (i + 1))
    (chain_proj φ L w j i) (chain_proj φ L w j (i + 1))
    (chain_compatible φ L w j i hi)

theorem chain_long (φ : ℝ → ℝ) {L w j : ℕ} [NeZero L] [NeZero w]
    (hL : 2 ≤ L) (hg : (inclinedGrid φ L).IsLawful) (i : ℕ) :
    ((chain φ L w j false).per i).Long w := by
  have hsides (k : ℕ) : (w : ℝ) ≤ towerSide L w j k := by
    have h : w ≤ towerSide L w j k :=
      Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
    exact_mod_cast h
  cases i with
  | zero =>
    change (finePeriods φ L (towerSide L w j 0)).Long w
    have h := (Periods.IsCoarse.long_iff (fine_coarse φ L (towerSide L w j 0)) hg w).mpr
      (Periods.long_square _ _ _ (hsides 0) (hsides 0))
    have hs : (1 : ℝ) ≤ (inclinedGrid φ L).side := by exact_mod_cast hg.side_pos
    exact h.mono (by nlinarith [show (0 : ℝ) ≤ w by positivity])
  | succ i =>
    change (Periods.square (towerSide L w j i) (towerSide L w j i)).Long w
    exact Periods.long_square _ _ _ (hsides i) (hsides i)

end CountMirror
end SigmaModel
