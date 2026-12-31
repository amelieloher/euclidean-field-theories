module

public import Phi44Eps.Defs.S7.Shapes
public import Phi44Eps.Proofs.S10.Compare.Degree
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals

/-!
# The data of a late law at one length, up to the errors of the lattice

Paper `paper/phi44eps.tex`, lines 3646–3690. `LateData` contains the numbers `y, χ̄, g, ρ, gσ, β, e` and the measures `P, K_R, η, μ₂, μ₃, μ₄, E₄, F₄, E₆, F₆` of a law at a length `R`, in units of the length, and the derivatives `Ṗ, Ė₄, Ė₆`.
`IsLate C e s a b t L` says that they have the sizes of Lemma 10.4 and satisfy the equations of Section 7 with the kernel `K` of `ℝ³`, up to errors `C e² s`. Here `a = α`, `χ̄ = b y` and `t = ε`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Compare

/-! ### The leading terms -/

/-- Four points with independent displacements. -/
noncomputable def star4 (η : Fin 4 → SignedMeasure Space) : SignedMeasure (Fin 4 → Space) := treeMeasure (fun i : Fin 4 => {i}) η

/-- `Π`. -/
noncomputable def quarticT (P : SignedMeasure Space) : SignedMeasure (Fin 4 → Space) := star4 fun _ => P

/-- `Π[η]`. -/
noncomputable def quarticD (P η : SignedMeasure Space) : SignedMeasure (Fin 4 → Space) := ∑ j, star4 (Function.update (fun _ => P) j η)

/-- Six points around two centres; the first edge joins the centres. -/
noncomputable def pair6 (B : Finset (Fin 6)) (η₀ : SignedMeasure Space) (η : Fin 6 → SignedMeasure Space) : SignedMeasure (Fin 6 → Space) :=
  treeMeasure (Fin.cons (α := fun _ => Finset (Fin 6)) Bᶜ fun i => {i}) (Fin.cons (α := fun _ => SignedMeasure Space) η₀ η)

/-- `Π^B`. -/
noncomputable def sexticT (P : SignedMeasure Space) (B : Finset (Fin 6)) : SignedMeasure (Fin 6 → Space) := pair6 B P fun _ => P

/-- `Π^B[η]`. -/
noncomputable def sexticD (P η : SignedMeasure Space) (B : Finset (Fin 6)) : SignedMeasure (Fin 6 → Space) :=
  pair6 B η (fun _ => P) + ∑ j, pair6 B P (Function.update (fun _ => P) j η)

/-- `∫ k dP^{*3}`, as the mass of the contact of the points `0` and `v₁ + v₂ + v₃`. -/
noncomputable def loop3 (P : SignedMeasure Space) : ℝ := contact (m := 1) (treeMeasure (fun _ : Fin 3 => ({2} : Finset (Fin 3))) fun _ => P) Set.univ

/-- `j ∑_i (μ^{(i)} - μ)` for jumps with the law `Q`. -/
noncomputable def jumps {m : ℕ} (Q : SignedMeasure Space) (j : ℝ) (μ : SignedMeasure (Fin m → Space)) : SignedMeasure (Fin m → Space) :=
  j • ∑ i, (signedConv μ (Q.map (edgeShift {i})) - μ)

/-! ### The data -/

/-- The numbers and the measures of a law at one length. -/
structure LateData where
  y : ℝ
  x : ℝ
  g : ℝ
  rho : ℝ
  tau : ℝ
  beta : ℝ
  er : ℝ
  P : SignedMeasure Space
  K : SignedMeasure Space
  eta : SignedMeasure Space
  Pdot : SignedMeasure Space
  M2 : SignedMeasure (Fin 4 → Space)
  M3 : SignedMeasure (Fin 6 → Space)
  M4 : SignedMeasure (Fin 8 → Space)
  E4 : SignedMeasure (Fin 4 → Space)
  F4 : SignedMeasure (Fin 4 → Space)
  E4dot : SignedMeasure (Fin 4 → Space)
  E6 : SignedMeasure (Fin 6 → Space)
  F6 : SignedMeasure (Fin 6 → Space)
  E6dot : SignedMeasure (Fin 6 → Space)

/-- The law of the paper with the measures that are transformed by an orthogonal map. -/
noncomputable def LateData.rotate (L : LateData) (O : Space ≃ₗᵢ[ℝ] Space) : LateData where
  y := L.y
  x := L.x
  g := L.g
  rho := L.rho
  tau := L.tau
  beta := L.beta
  er := L.er
  P := L.P.map O
  K := L.K.map O
  eta := L.eta.map O
  Pdot := L.Pdot.map O
  M2 := L.M2.map (rotateConfig O)
  M3 := L.M3.map (rotateConfig O)
  M4 := L.M4.map (rotateConfig O)
  E4 := L.E4.map (rotateConfig O)
  F4 := L.F4.map (rotateConfig O)
  E4dot := L.E4dot.map (rotateConfig O)
  E6 := L.E6.map (rotateConfig O)
  F6 := L.F6.map (rotateConfig O)
  E6dot := L.E6dot.map (rotateConfig O)

/-- The right side of (e.flow.eta) in the continuum. -/
noncomputable def LateData.etaModel (a : ℝ) (L : LateData) : SignedMeasure (Fin 2 → Space) :=
  L.rho • L.P.map displacementConfig - (a * L.y * L.x ^ 2 / 2) • contact L.M2

/-- The last three terms of (e.flow.E4) in the continuum. -/
noncomputable def LateData.quarticModel (a : ℝ) (L : LateData) : SignedMeasure (Fin 4 → Space) :=
  (6 * L.tau) • quarticT L.P - (a * L.y * L.x / 2) • contact L.M3 - (6 * L.g) • quarticD L.P L.eta

/-- The forcing of (e.flow.E6) in the continuum. -/
noncomputable def LateData.sexticModel (a : ℝ) (L : LateData) : SignedMeasure (Fin 6 → Space) :=
  (a * L.y * L.x) • (∑ B ∈ tripleSplits, (join B L.M2 L.M2 - (36 * L.g ^ 2) • join B (quarticT L.P) (quarticT L.P)) - (1 / 2 : ℝ) • contact L.M4) -
    (36 * L.x) • (∑ B ∈ tripleSplits, (L.g ^ 2 • sexticD L.P L.eta B + (L.g ^ 2 * L.rho - 2 * (L.g * L.tau)) • sexticT L.P B))

/-- The sizes of Lemma 10.4 and the equations of Section 7, up to the errors of the lattice. -/
structure IsLate (C e s : ℝ≥0∞) (a b t : ℝ) (L : LateData) : Prop where
  a_le : ‖a‖ₑ ≤ C
  b_le : ‖b‖ₑ ≤ C
  y_le : ‖L.y‖ₑ ≤ C
  x_eq : L.x = b * L.y
  g_le : ‖L.g‖ₑ ≤ C * e
  P_one : dOne L.P ≤ C
  P_mass : L.P Set.univ = 1
  P_even : L.P.map (fun v => -v) = L.P
  K_one : dOne L.K ≤ C
  K_mass : L.K Set.univ = 1
  K_even : L.K.map (fun v => -v) = L.K
  K_near : displacementNorm (L.K - signedDiff heatLaw 0) ≤ C * (e ^ 2 * s)
  eta_one : dOne L.eta ≤ C * e
  eta_even : L.eta.map (fun v => -v) = L.eta
  M2_one : cOne L.M2 ≤ C * e
  M3_one : cOne L.M3 ≤ C * e ^ 2
  M4_one : cOne L.M4 ≤ C * e ^ 3
  E4_one : cOne L.E4 ≤ C * e
  E4_norm : configNorm L.E4 ≤ C * e ^ 2
  E4_mass : L.E4 Set.univ = 0
  E6_one : cOne L.E6 ≤ C * e ^ 2
  g_eq : L.M2 Set.univ = 6 * L.g
  rho_eq : ‖L.rho - a * L.y * L.x ^ 2 / 2 * contact L.M2 Set.univ‖ₑ ≤ C * (e ^ 2 * s)
  tau_eq : ‖L.tau - a * L.y * L.x / 12 * contact L.M3 Set.univ‖ₑ ≤ C * (e ^ 2 * s)
  eta_eq : configNorm (L.eta.map displacementConfig - L.etaModel a) ≤ C * (e ^ 2 * s)
  E4_eq : configNorm (L.E4 - (L.M2 - (6 * L.g) • quarticT L.P)) = 0
  F4_eq : configNorm (L.F4 - L.quarticModel a) ≤ C * (e ^ 2 * s)
  F6_eq : configNorm (L.F6 - L.sexticModel a) ≤ C * (e ^ 2 * s)
  beta_eq : ‖L.beta - 18 * a * L.y * L.x ^ 2 * loop3 L.P‖ₑ ≤ C * (e ^ 2 * s)
  er_eq : ‖L.er - (2 * a * L.y * L.x ^ 2 * L.g * contact L.E4 Set.univ - a * L.y * L.x / 12 * contact L.E6 Set.univ)‖ₑ ≤ C * (e ^ 2 * s)
  Pdot_eq : L.Pdot = (a * L.y) • (signedConv (signedConv L.P L.K) L.P - L.P) + L.eta
  eta_mass : L.eta Set.univ = 0
  E4dot_eq : configNorm (L.E4dot - (jumps (signedConv L.P L.K) (a * L.y) L.E4 + (t + 4 * L.rho) • L.E4 + L.F4)) = 0
  E4dot_mass : L.E4dot Set.univ = 0
  E6dot_eq : configNorm (L.E6dot - (jumps (signedConv L.P L.K) (a * L.y) L.E6 - (6 - 3 * a - 6 * L.rho) • L.E6 + L.F6)) = 0

end Phi44Eps.Proofs.Compare
