module

public import Phi44.Proofs.S8a.StepC
public import Phi44.Statements.S8a.Interp
import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.S8a.StepKernels
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7b.AdmissibilityPreserved
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S8a.StepC.ReferenceMove
import Phi44.Proofs.S8a.StepC.Rows
import Phi44.Proofs.S8a.StepC.MassProjection
import Phi44.Proofs.S8a.StepCCont.Admissible
import Phi44.Proofs.S8a.StepCCont.Bounds
import Phi44.Proofs.S8a.StepCCont.Constant
import Phi44.Proofs.S8a.StepCCont.Expansion
import Phi44.Proofs.S8a.StepCCont.Higher
import Phi44.Proofs.S8a.StepCCont.Lattice
import Phi44.Proofs.S8a.StepCCont.PointwiseMass
import Phi44.Proofs.S8a.StepCCont.Move
import Phi44.Proofs.S8a.StepCCont.Quartic
import Phi44.Proofs.S8a.StepCCont.Rows
import Phi44.Proofs.S8a.StepCCont.Residual
import Phi44.Proofs.S8a.StepCCont.Sizes
import Phi44.Proofs.S8a.StepCCont.Symmetry
import Phi44.Proofs.S8a.StepCCont.SubtractMass
import Phi44.Proofs.S8a.StepCCont.Growth
import Phi44.Proofs.S8a.StepCCont.Polynomial
import Phi44.Proofs.S7.Ref.RealSymbol

/-! # Admissibility after one step -/

open Filter Topology MeasureTheory Finset Matrix Real
open scoped ContDiff

namespace Phi44.Proofs

section

variable (Dr : ℝ)
variable (ρ κ δ Λ ρ' : ℝ)
variable (Rrow : ℝ)
variable (b : ℕ)
variable [ib : NeZero b]
variable (Cexp : ℝ)
variable (θ : ℝ)
variable (Λ' ς : ℝ)
variable (ε0 : ℝ)
variable (hExp :
    ∀ θ ∈ Set.Ioc 0 1,
      ∀ (K' : ℝ),
        0 ≤ K' →
          ∀ (N : ℕ) [_inst : NeZero N],
            Even N →
              ∀ (m : ℕ) (t : ℝ) (H : TorusField N → ℝ) (ν r g : ℝ),
                IsCoords b m N θ t H ν r g →
                  0 < g →
                    g ≤ 1 →
                      RemainderLE b m N ρ' θ t H ν r g (K' * g ^ 2) →
                        |r| ≤ K' * g ^ 2 →
                          (refCov b m N ν t).PosDef ∧
                            (∀ (k : ℕ),
                                1 ≤ k →
                                  k ≤ 8 → DerivBound ρ' k (expandRemainder b m N ν t g H) (Cexp * K' * g ^ 2)) ∧
                              ∀ (φ : TorusField N) (x y : TorusSite N),
                                |hessian H φ x y - (refCov b m N ν t)⁻¹ x y| ≤
                                  Cexp * (1 + K' * g) * g * envGrowth ρ' 1 ![x, y] φ)
variable (m N : ℕ) [iN : NeZero N] (t t' : ℝ) (H : TorusField (b * N) → ℝ)
variable (hAdmit : ∀ ε ε' : ℝ, ε ≤ ε0 → 9/10 * ε ≤ ε' → ε' ≤ ε0 →
  IsStepAdmissible ⟨ρ, ρ', κ * δ, δ, Λ, Λ', ς, θ⟩ b m (b * N) ε H →
  (∃ p u, AdmBase ⟨ρ, ρ', κ * δ, δ, Λ, Λ', ς, θ⟩ b (m + 1) N ε' (rgStep b N H) p u) →
  IsAdmissible ⟨ρ, ρ', κ * δ, δ, Λ, Λ', ς, θ⟩ b (m + 1) N ε' (rgStep b N H))
variable (hρ' : 0 < ρ')
variable (C0 : ℝ)
variable (hCexp : Cexp > 0)
variable (Cs : ℝ)
variable (hθ : 0 < θ)
variable (hθhalf : θ ≤ 1 / 2)
variable (hε0 : 0 < ε0)
variable (Ch : ℝ)
variable (hCh : Ch > 0)
variable (K : ℝ)
variable (hK :
  let K0 := 1 + √(Ch * convexExpMass (2 * ρ') / (9 / 10 * ς ^ 2));
  K0 ≤ K)
variable (hpK : 0 < K)
variable (A : ℝ)
variable (hA : 1 ≤ A)
variable (Ca : ℝ)
variable (K' : ℝ)
variable (hpK' : 0 < K')
variable (ν r gm : ℝ)
variable (hgm : 0 < gm)
variable (hN : Even N)
variable (htm : t ≤ θ / (b : ℝ) ^ 2)
variable (hA4 :
  let H' := rgStep b N H;
  let ρ2 := 2 * ρ';
  DerivBound ρ2 4 H' (Ch * gm))
variable (hA5 :
  let H' := rgStep b N H;
  let ρ2 := 2 * ρ';
  DerivBound ρ2 5 H' (Ch * K' * gm^2))
variable (hIn :
  let cst : AdmConstants := ⟨ρ, ρ', κ * δ, δ, Λ, Λ', ς, θ⟩;
  IsAdmissible cst b m (b * N) (K * √gm) H)
variable (hAdmIn :
  let cst : AdmConstants := ⟨ρ, ρ', κ * δ, δ, Λ, Λ', ς, θ⟩;
  AdmBase cst b m (b * N) (K * √gm) H ν t)
variable (hgmHalf : 2 * gm ≤ 1)
variable (hKgm : K' * gm ≤ 1)
variable (ν' r' g' : ℝ)
variable (hc' :
    IsCoords b (m + 1) (N) θ (t')
      (rgStep b (N) H) ν' r' g')
variable (hgLow : 9/10 * gm ≤ g') (hgUpper : g' ≤ 2 * gm)
variable (hrf : |r| ≤ (1 + A) * gm)
variable (hmassBound :
  |r' - (b : ℝ)^2 * r| ≤
    (18 * (96 * Rrow * Cs + Rrow * (2 * exp (Dr/2) * convexExpMass (2*ρ')) *
      (Ca * (1 + A)) + Rrow * (Ch * (2*Ca+C0))) + 2 * (b : ℝ)^2) * gm^2)
variable (hRemainder : RemainderLE b (m + 1) N ρ' θ t' (rgStep b N H) ν' r' g' (K' * g'^2))

variable (hς : 0 < ς)
variable (hSmallMass :
  let Mc := 18 * (96 * Rrow * Cs + Rrow * (2 * exp (Dr/2) * convexExpMass (2*ρ')) *
    (Ca * (1 + A)) + Rrow * (Ch * (2*Ca+C0))) + 2 * (b : ℝ)^2
  Mc * (1 + A) * gm ≤ 1)
variable (hSmall₂ : ((Cexp * (6 + ((b : ℝ)^2 * (1 + A) + 1)) * convexExpMass ρ') /
  (9 / 10 * K))^2 * gm ≤ 1)
variable (hSmall₅ : (Ch * K' / (9 / 10 * K)^3)^2 * gm ≤ 1)
variable (hSmallε : 2 * (K / ε0)^2 * gm ≤ 1)

include Dr ρ κ δ Λ ρ' Rrow b ib Cexp θ Λ' ς ε0 hExp m N iN t t' H hAdmit hρ'
  C0 hCexp Cs hθ hθhalf hε0 Ch hCh K hK hpK A hA Ca K' hpK' ν r gm hgm hN htm hA4 hA5
  hIn hAdmIn hgmHalf hKgm ν' r' g' hc' hgLow hgUpper hrf hmassBound hRemainder
  hς hSmallMass hSmall₂ hSmall₅ hSmallε

public theorem stepCCont_pointwise_adm :
    IsAdmissible ⟨ρ, ρ', κ * δ, δ, Λ, Λ', ς, θ⟩ b (m + 1) N
      (K * sqrt g') (rgStep b N H) := by
  let Av := 2 * exp (Dr / 2) * convexExpMass (2 * ρ')
  let Z := 2 * Ca + C0
  let Err := Ca * (1 + A)
  let Move := Ch * Z
  let Mc := 18 * (96 * Rrow * Cs + Rrow * Av * Err + Rrow * Move) + 2 * (b : ℝ)^2
  let Cr := (b : ℝ) ^ 2 * (1 + A) + 1
  let A2 := Cexp * (6 + Cr) * convexExpMass ρ'
  let H' := rgStep b N H
  let cst : AdmConstants := ⟨ρ, ρ', κ * δ, δ, Λ, Λ', ς, θ⟩
  have hθ1 : θ ≤ 1 := hθhalf.trans (by norm_num)
  have hgPos : 0 < g' := by linarith only [hgLow, hgm]
  have hρ2 : 0 < 2 * ρ' := by positivity
  have hMassAbs : |r'| ≤ Cr * gm := by
    have hh : |r'| - |(b : ℝ)^2 * r| ≤ Mc * gm^2 :=
      (abs_sub_abs_le_abs_sub r' ((b : ℝ)^2 * r)).trans hmassBound
    rw [abs_mul, abs_of_nonneg (sq_nonneg (b : ℝ))] at hh
    have hm : Mc * gm^2 ≤ gm := by
      have ha : 1 ≤ 1 + A := by linarith only [hA]
      have h := mul_le_mul_of_nonneg_right hSmallMass hgm.le
      by_cases hw : 0 ≤ Mc * gm^2
      · have hb := mul_le_mul_of_nonneg_right ha hw
        change Mc * (1 + A) * gm * gm ≤ 1 * gm at h
        nlinarith only [h, hb]
      · linarith only [hw, hgm]
    have hb := mul_le_mul_of_nonneg_left hrf (sq_nonneg (b : ℝ))
    change |r'| ≤ ((b : ℝ)^2 * (1 + A) + 1) * gm
    nlinarith only [hh, hm, hb]
  have hK4 : Ch * convexExpMass (2 * ρ') ≤ ς^2 * K^2 * (9 / 10) := by
    let dr := (9 / 10 : ℝ) * ς^2
    have hdr : 0 < dr := by dsimp [dr]; positivity
    have hh : sqrt (Ch * convexExpMass (2*ρ') / dr) ≤ K :=
      (le_add_of_nonneg_left zero_le_one).trans hK
    have hsq := pow_le_pow_left₀ (sqrt_nonneg _) hh 2
    rw [sq_sqrt (div_nonneg (mul_nonneg hCh.le (convexExpMass_pos hρ2).le) hdr.le), div_le_iff₀ hdr] at hsq
    exact hsq.trans_eq (by dsimp [dr]; ring)
  have hpA2 : 0 ≤ A2 := by
    have := convexExpMass_pos hρ'
    dsimp [A2, Cr]
    positivity
  obtain ⟨hK2, hK5, hKεin, hεRatio, hKε'⟩ :=
    stepCCont_compare_sizes hpK hε0 hpA2 (mul_nonneg hCh.le hpK'.le)
      hgm hgLow hgUpper hSmall₂ hSmall₅ hSmallε
  have hAdmBase := stepCCont_admBase (cst := cst) hρ' hpK hpK'.le
    (by dsimp [Cr]; positivity) hCexp.le hCh.le hgm hgLow hgUpper hKgm hMassAbs hRemainder
    (fun L hL hR hr z x y => (hExp θ ⟨hθ, hθ1⟩ L hL N hN (m + 1) t' H' ν' r' g'
      hc' hgPos (hgUpper.trans hgmHalf) hR hr).2.2 z x y)
    hA4 hA5 hK4 hK2 hK5
  exact hAdmit _ _ hKεin hεRatio hKε' ⟨hIn, ν, t, htm, hAdmIn⟩ ⟨ν', t', hAdmBase⟩


end

end Phi44.Proofs
