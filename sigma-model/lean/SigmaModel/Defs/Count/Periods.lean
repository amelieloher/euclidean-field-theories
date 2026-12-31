module

public import SigmaModel.Defs.Obs.Class
public import SigmaModel.Defs.Obs.Mirror
public import SigmaModel.Defs.Reflection.Periods
public import SigmaModel.Defs.Scales

/-!
# x.s16.blockmap and p.count.rotation (L6644–L6655, L7043–L7050, L7110)

The minus grid is the reflection of the existing inclined grid. Period matrices use the existing
`Bg.periodLattice` interface and the scale `L ^ gridTop n L H β` of the paper.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-- The reflection of the inclined first grid in the diagonal through its block centre. -/
abbrev reflectedInclinedGrid (φ : ℝ → ℝ) (L : ℕ) : StepGrid :=
  (inclinedGrid φ L).swapGrid

/-- The orthogonal columns used in L7110, in terminal units. -/
def countComparisonMatrix (k m : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![4 * (k : ℤ), 504 * m * k; -3 * (k : ℤ), 672 * m * k]

/-- The shifted rectangle in L7046, in microscopic units. -/
def countShiftMatrix (b m : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![24 * (b : ℤ), 0; 7 * (b : ℤ), 4375 * m * b]

/-- The periods at level `i`, with `g` the first grid and `D` the terminal matrix (L6652).
For the fine torus the factor is `g.mat * L^(N-1)`. This is used for `1 ≤ N`. -/
def countPeriodMatrix (g : StepGrid) (L N : ℕ) (D : Matrix (Fin 2) (Fin 2) ℤ) :
    ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => g.mat * (((L : ℤ) ^ (N - 1)) • D)
  | i + 1 => ((L : ℤ) ^ (N - (i + 1))) • D

/-- The finite quotient instance for the existing matrix period lattice. -/
theorem countPeriodFinite (D : Matrix (Fin 2) (Fin 2) ℤ) (hD : D.det ≠ 0) :
    Finite (Lattice ⧸ Bg.periodLattice D) := by
  have hinj : Function.Injective (Matrix.toLin' D) := by
    rw [← LinearMap.ker_eq_bot, Matrix.ker_toLin'_eq_bot_iff]
    intro v hv
    exact Matrix.eq_zero_of_mulVec_eq_zero hD hv
  let bN : Module.Basis (Fin 2) ℤ (LinearMap.range (Matrix.toLin' D)) :=
    (Pi.basisFun ℤ (Fin 2)).map (LinearEquiv.ofInjective _ hinj)
  have h := AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ (Fin 2)) (Bg.periodLattice D) bN
  have hdet : (Pi.basisFun ℤ (Fin 2)).det (fun i => (bN i : Fin 2 → ℤ)) = D.det := by
    rw [Module.Basis.det_apply]
    congr 1
    ext i j
    simp [bN, Module.Basis.toMatrix_apply]
  apply Nat.finite_of_card_ne_zero
  have hcard : Nat.card (Bg.Lattice ⧸ Bg.periodLattice D) = D.det.natAbs :=
    h.trans (congrArg Int.natAbs hdet)
  rw [hcard]
  exact Int.natAbs_ne_zero.2 hD

theorem countShiftMatrix_det (b m : ℕ) (hb : 0 < b) (hm : 0 < m) :
    (countShiftMatrix b m).det ≠ 0 := by
  simp [countShiftMatrix, Matrix.det_fin_two, hb.ne', hm.ne']

/-- The exact shifted partition function of L7046 on legal sides. -/
noncomputable def countShiftPartition (n : ℕ) (β : ℝ) (b m : ℕ) (hb : 0 < b) (hm : 0 < m) : ℝ :=
  letI := countPeriodFinite _ (countShiftMatrix_det b m hb hm)
  quotientPartition (Bg.periodLattice (countShiftMatrix b m)) n β

/-- The three calculations use the same ordinary grid after their first step (L6652, L6751). -/
inductive CountGridKind
  | ordinary
  | plus
  | minus
  deriving DecidableEq

/-- The grids of the three calculations, using `inclinedGrid` for the plus grid. -/
def CountGridKind.grid (g : CountGridKind) (φ : ℝ → ℝ) (L : ℕ) : ℕ → StepGrid
  | 0 =>
    match g with
    | .ordinary => ordinaryGrid φ L
    | .plus => inclinedGrid φ L
    | .minus => reflectedInclinedGrid φ L
  | _ + 1 => ordinaryGrid φ L

/-- The ordinary run has the full square symmetry, as in the stiffness proof. -/
def CountGridKind.sym (g : CountGridKind) : Finset (Bool × Bool × Bool) :=
  match g with
  | .ordinary => Finset.univ
  | .plus | .minus => turnCodes

theorem countGridMat_det_ne_zero (g : CountGridKind) (φ : ℝ → ℝ) {h : ℕ} (hh : 0 < h) :
    ((g.grid φ h 0).mat).det ≠ 0 := by
  have hh' : (0 : ℤ) < h := by exact_mod_cast hh
  cases g <;> simp [CountGridKind.grid, inclinedGrid, reflectedInclinedGrid, ordinaryGrid,
    StepGrid.swapGrid, StepGrid.mat, Matrix.det_fin_two] <;> positivity

/-- The partition function of the rotated fine period of L6650. -/
noncomputable def countInclinedPartition (g : CountGridKind) (n : ℕ) (β : ℝ) (h : ℕ)
    (D : Matrix (Fin 2) (Fin 2) ℤ) (hh : 0 < h) (hD : D.det ≠ 0) : ℝ :=
  let E := (g.grid (fun _ => 0) h 0).mat * D
  have hE : E.det ≠ 0 := by
    rw [show E = _ * D from rfl, Matrix.det_mul]
    exact mul_ne_zero (countGridMat_det_ne_zero g _ hh) hD
  letI := countPeriodFinite E hE
  quotientPartition (Bg.periodLattice E) n β

theorem countComparisonMatrix_det (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    (countComparisonMatrix k m).det ≠ 0 := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have h : (countComparisonMatrix k m).det = 4200 * (m : ℤ) * (k : ℤ) ^ 2 := by
    simp [countComparisonMatrix, Matrix.det_fin_two]
    ring
  rw [h]
  positivity

/-- The period matrices at all levels are nonsingular as soon as the terminal
matrix and the first block matrix are nonsingular. -/
theorem countPeriodMatrix_det (g : StepGrid) {L : ℕ} (N : ℕ)
    (D : Matrix (Fin 2) (Fin 2) ℤ) (hL : 0 < L) (hg : g.mat.det ≠ 0)
    (hD : D.det ≠ 0) (i : ℕ) : (countPeriodMatrix g L N D i).det ≠ 0 := by
  have hL' : (L : ℤ) ≠ 0 := by exact_mod_cast hL.ne'
  have hscale (j : ℕ) : (((L : ℤ) ^ j) • D).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hL')) hD
  cases i with
  | zero =>
    rw [countPeriodMatrix, Matrix.det_mul]
    exact mul_ne_zero hg (hscale _)
  | succ i => exact hscale _

end SigmaModel
