module

public import YMFlow.M456.Statements.Typical
public import YMFlow.M456.Statements.Restrict

/-!
# The roots of M5 and M6 and their composers

`RootM5.Stmt` is Theorem D as printed (01:176-182), `RootM6.Stmt` Theorem E as printed (01:194-200): the
predicates `Construction.TypicalAt`, `Construction.CubeEnergyAt` at `51/121`, in the modular form
`M2.ModularPart` which `coreMain_of_M2` (M2 Common) reads (M2 Common: "The modular form in which M5 and M6 are to deliver
Theorems D and E"). Each is composed from its θ-node and the root of M3 (`51/121` is the two-loop number). The
root of M4 is the node c.matrix itself (`CgmMatrix.Stmt`).
-/

@[expose] public section

noncomputable section

namespace YMFlow

variable {N : ℕ} {ε : ℝ}

namespace M456

/-- **The root of M5** (`YMFlow.M456.RootM5.Stmt`, shape `N ε K`): Theorem D (t.typical, 01:176-182) as printed. -/
def RootM5.Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop := M2.ModularPart K K.TypicalAt

/-- **The root of M6** (`YMFlow.M456.RootM6.Stmt`, shape `N ε K`): Theorem E (t.cubeenergy, 01:194-200) as
printed. -/
def RootM6.Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop := M2.ModularPart K K.CubeEnergyAt

/-- The composer of the root of M5: Theorem D in the θ-form and the root of M3. -/
theorem rootM5_of (K : Construction N ε) (hD : TheoremD.Stmt N ε K) (h3 : M3.Root.Stmt N ε K) :
    RootM5.Stmt N ε K :=
  modularPart_of_th K (fun θ => K.TypicalAtTh θ) K.TypicalAt (K.typicalAtTh_51) hD h3

/-- The composer of the root of M6: Theorem E in the θ-form and the root of M3. -/
theorem rootM6_of (K : Construction N ε) (hE : TheoremE.Stmt N ε K) (h3 : M3.Root.Stmt N ε K) :
    RootM6.Stmt N ε K :=
  modularPart_of_th K (fun θ => K.CubeEnergyAtTh θ) K.CubeEnergyAt (K.cubeEnergyAtTh_51) hE h3

/-- **The joint main statement from the roots**: the roots of M2, M3, M5 and M6 give the Core's `CoreMain`
(Paper/Defs/Main.lean) by M2's `coreMain_of_M2`. -/
theorem coreMain_of_roots (K : Construction N ε) (h2 : M2.Root.Stmt N ε K) (h3 : M3.Root.Stmt N ε K)
    (h5 : RootM5.Stmt N ε K) (h6 : RootM6.Stmt N ε K) : CoreMain K :=
  coreMain_of_M2 K h2 h3 h5 h6

end M456

end YMFlow
