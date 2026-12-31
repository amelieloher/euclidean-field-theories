module

public import KPZ.Proofs.SHF.Main.TheoremA
public import KPZ.Proofs.SHF.Stationary.Proposition.Regularity
public import KPZ.Proofs.SHF.Main.TheoremB
public import KPZ.Proofs.SHF.Main.TheoremBData
public import KPZ.Proofs.SHF.TwoFutures
public import KPZ.Proofs.SHF.Fluctuations.TheoremC
public import KPZ.Proofs.SHF.Main.TheoremD
public import KPZ.Proofs.SHF.Main.Polymer
public import KPZ.Proofs.SHF.TheoremE
public import KPZ.Proofs.SHF.StrongLimits.TheoremF

/-!
# The main results of the SHF paper

`paper-shf/sections/01-introduction.tex`. All are proved without conditions; the names are in the namespace `KPZ.SHF`.
The statements of Theorems A–F are in `KPZ/Frozen/SHF/`, under the names `theoremA`, …; the proofs collected
here are their implementations, named after the statements.

* Theorem A (a stationary measure, `t.A`, line 90): `TheoremA.proof : TheoremA.Stmt`, from Proposition 4.1 (`stationary`);
  its last sentence (regularity) is `Stationary.partRegularity.proof : Stationary.partRegularity.Stmt`.
* Theorem B (weak and strong coupling, `t.B`, line 137): `TheoremB.proof : TheoremB.Stmt`, from Proposition 5.3
  (`measurementLimits`). It is stated for the limit data of two futures, which Corollary 4.2 (`twoFutures :
  TwoFutures.Stmt`) provides: at every θ such data exist (`theoremB_hypotheses`).
* Theorem C (fluctuations of the flow, `t.C`, line 191): `TheoremC.proof : TheoremC.Stmt`.
* Theorem D (free energy of the flow, `t.D`, line 232): `TheoremD.proof : TheoremD.Stmt`.
* Corollary 1.2 (large disks, `c.BCT`, line 259): `largeDisks : LargeDisks.Stmt`.
* Theorem E (the continuum polymer, `t.pol`, line 282): `TheoremE.proof : TheoremE.Stmt`. The polymer exists and is unique
  at every limit point: `polymerExists : PolymerExists.Stmt`.
* Theorem F (limits at large times are strong limits, `t.lim`, line 300): `TheoremF.proof : TheoremF.Stmt`.
* Theorem D, with the convergence of the mollified flows (`TsaiFacts`, an explicit hypothesis): `γ₀` does not depend on
  the mollifier (`Tsai.mollifierIndependence.proof : Tsai.mollifierIndependence.Stmt`).
-/
