module

public import SigmaModel.Defs.Count.Periods
public import SigmaModel.Defs.Obs.Tower
public import SigmaModel.Defs.Step.FormalStep

/-!
# x.s16.c4 and x.s16.families (L6751–L6760, L6823–L6857)

A tower holds the pre-existing formal step data together with the quadratic forms and roots
which specify its kernels. The polynomial families are `FormalTower.poly`, including the
first step from the zero families.
-/

@[expose] public section

namespace SigmaModel

/-- The free and formal data of one calculation, fixed before the cutoffs and periods. -/
structure CountTower where
  formal : FormalTower
  form : ℕ → Lattice → ℝ
  root : ℕ → EdgeCoef

/-- The facts of the shared free tower and the initial data for the formal tower. -/
def CountTower.IsRegular (T : CountTower) (g : CountGridKind) (φ : ℝ → ℝ) (n L : ℕ)
    (𝒞 : StepClass) : Prop :=
  T.formal.n = n ∧ T.formal.grid = g.grid φ L ∧ T.formal.sym = g.sym ∧
    T.formal.IsRegular 𝒞 T.form (fun i => (T.formal.ops i).cov) T.root

/-- The shared rule book used by `StepRules.HasPrefix`. -/
noncomputable def CountTower.rules (T : CountTower) (𝒞 : StepClass) : StepRules :=
  T.formal.rules 𝒞.d 𝒞.R T.root

/-- The forms, roots and kernels of two calculations differ by at most `t` at level `i`, in the
exponential norms of Section 4 (`StepOps.DistLe`), at the rate `a` (L6773-L6821). -/
structure CountTower.DiffLe (T U : CountTower) (g : StepGrid) (i : ℕ) (a t : ℝ) : Prop where
  /-- `K_i` -/
  form : FormDistLe (T.form i) (U.form i) a t
  /-- `𝖤_i` -/
  root : (T.root i).DistLe (U.root i) a t
  /-- `C, P, 𝖬, 𝖭` -/
  ops : (T.formal.ops i).DistLe (U.formal.ops i) g a t

/-- The actual chain on the three grids. The finite quotient instances come from the
same nonsingularity hypothesis as the period matrix (L6644–L6652). -/
noncomputable def countLatticeChain (g : CountGridKind) (φ : ℝ → ℝ) (L N : ℕ)
    (D : Matrix (Fin 2) (Fin 2) ℤ) (hL : 0 < L) (hD : D.det ≠ 0) : TorusChain :=
  let E := countPeriodMatrix (g.grid φ L 0) L N D
  letI (i : ℕ) : Finite (Lattice ⧸ Bg.periodLattice (E i)) :=
    countPeriodFinite _ (countPeriodMatrix_det _ N D hL (countGridMat_det_ne_zero g φ hL) hD i)
  latticeChain (fun i => Bg.periodLattice (E i))

end SigmaModel
