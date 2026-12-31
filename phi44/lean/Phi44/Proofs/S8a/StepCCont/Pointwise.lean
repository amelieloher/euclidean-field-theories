module

public import Phi44.Proofs.S8a.StepC
public import Phi44.Statements.S8a.Interp
import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.Ring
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
import Phi44.Proofs.S8a.StepCCont.PointwiseQuartic
import Phi44.Proofs.S8a.StepCCont.PointwiseHigher
import Phi44.Proofs.S8a.StepCCont.PointwiseAdmissible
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

/-! # The mass, remainder, and admissibility after a step (Theorem 8.10) -/

open Filter Topology MeasureTheory Finset Matrix Real
open scoped ContDiff

namespace Phi44.Proofs

section

variable (cm Dm : ℝ)
  (cr Dr : ℝ)
  (ρ κ δ Λ ρ' : ℝ)
  (Rrow : ℝ)
  (b : ℕ)
  [ib : NeZero b]
  (Cexp : ℝ)
  (θ : ℝ)
  (Λ' ς : ℝ)
  (ε0 : ℝ)
  (hMove :
    ∀ (b : ℕ) [_inst : NeZero b],
      3 ≤ b →
        Odd b →
          ∀ (N : ℕ) [_inst : NeZero N],
            Even N →
              ∀ (m : ℕ),
                ∀ t ∈ Set.Ioc 0 1,
                  ∀ ν ∈ Set.Icc (1 / 2) 2,
                    ∀ ν' ∈ Set.Icc (1 / 2) 2,
                      ∀ (x y : TorusSite N),
                        |(refCov b m N ν' t)⁻¹ x y - (refCov b m N ν t)⁻¹ x y| ≤
                            Dm * |ν' - ν| * rexp (-cm * torusDist x y) ∧
                          |refInvDerivT b m N ν' t x y - refInvDerivT b m N ν t x y| ≤
                            Dm * |ν' - ν| * rexp (-cm * torusDist x y))
  (hRows :
    ∀ (N : ℕ) [_inst : NeZero N] (F : Matrix (TorusSite N) (TorusSite N) ℝ) (ε : ℝ),
      0 ≤ ε →
        (∀ (x y : TorusSite N), |F x y| ≤ ε * env (2 * ρ') 1 ![x, y]) →
          ∀ (x : TorusSite N), ∑ y, rexp (ρ' * torusDist x y) * |F x y| ≤ Rrow * ε)
  (hExp :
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
  (m N : ℕ) [iN : NeZero N] (t t' : ℝ) (H : TorusField (b * N) → ℝ)
  (hAdmit : ∀ ε ε' : ℝ, ε ≤ ε0 → 9/10 * ε ≤ ε' → ε' ≤ ε0 →
  IsStepAdmissible ⟨ρ, ρ', κ * δ, δ, Λ, Λ', ς, θ⟩ b m (b * N) ε H →
  (∃ p u, AdmBase ⟨ρ, ρ', κ * δ, δ, Λ, Λ', ς, θ⟩ b (m + 1) N ε' (rgStep b N H) p u) →
  IsAdmissible ⟨ρ, ρ', κ * δ, δ, Λ, Λ', ς, θ⟩ b (m + 1) N ε' (rgStep b N H))

include cm Dm cr Dr ρ κ δ Λ ρ' Rrow b ib Cexp θ Λ' ς ε0 hMove hRows hExp m N iN t t' H hAdmit

variable (Cj2late : ℝ)
  (hDm : Dm > 0)
  (hDr : Dr > 0)
  (hcρ : ρ' ∈ Set.Iio (min cr cm / 2))
  (hρ' : 0 < ρ')
  (Cj : ℕ → ℝ)
  (hCj : ∀ (k : ℕ), 0 < Cj k)
  (Cj2 : ℝ)
  (hCj2 : Cj2 > 0)
  (hRrow : Rrow > 0)
  (hb : 3 ≤ b)
  (hb0 :
  let B0 := 32 * (Cj2 + Cj 4 + Cj 6 + Cj 8 + 1);
  B0 ≤ (b : ℝ))
  (ho : Odd b)
  (C0 : ℝ)
  (hC0 : C0 > 0)
  (hCexp : Cexp > 0)
  (Cs : ℝ)
  (hCs : Cs > 0)
  (hθmax' :
  let Prow := 1 + 9 * (Rrow * Dr);
  let T0 := 2 * Prow * Rrow * Dm * C0;
  let θmax := min (1 / 2) √(32 * T0)⁻¹;
  θ ∈ Set.Iio θmax)
  (hθ : 0 < θ)
  (hθhalf : θ ≤ 1 / 2)
  (hς : 0 < ς)
  (hε0 : 0 < ε0)
  (Ch : ℝ)
  (hCh : Ch > 0)
  (Ccum : ℝ)
  (hCcum : Ccum > 0)
  (K : ℝ)
  (hK :
  let K0 := 1 + √(Ch * convexExpMass (2 * ρ') / (9 / 10 * ς ^ 2));
  K0 ≤ K)
  (hpK : 0 < K)
  (A : ℝ)
  (hA : 1 ≤ A)
  (Ca : ℝ)
  (hCa : Ca > 0)
  (Cq : ℝ)
  (hCq : Cq > 0)
  (Cca : ℝ)
  (hCca : Cca > 0)
  (hMc :
  let Av := 2 * rexp (Dr / 2) * convexExpMass (2 * ρ');
  let Z := 2 * Ca + C0;
  let Err := Ca * (1 + A);
  let Move := Ch * Z;
  let Mc := 18 * (96 * Rrow * Cs + Rrow * Av * Err + Rrow * Move) + 2 * (b : ℝ) ^ 2;
  0 < Mc)
  (K' : ℝ)
  (hK' :
  let Prow := 1 + 9 * (Rrow * Dr);
  let Av := 2 * rexp (Dr / 2) * convexExpMass (2 * ρ');
  let Z := 2 * Ca + C0;
  let Err := Ca * (1 + A);
  let Move := Ch * Z;
  let R2c := Prow * Rrow * (96 * Cs + Av * Err + Move + 4 * Dm * Ca);
  let R4c := 16 * Cs * (1 + 81 * Cs * convexExpMass (2 * ρ') ^ 4) + Cq * (1 + A);
  let Var := Ccum ^ 3;
  let R6c := Av * (Var / 2 + Err) + 1;
  let R8c := Var / 2 + Err;
  let K'0 := 1 + 32 * (R2c + R4c + R6c + R8c);
  K'0 ≤ K')
  (hpK' : 0 < K')
  (Cn Cqn Cg : ℝ)
  (hCg : Cg > 0)
  (ν r gm a : ℝ)
  (ha : 0 ≤ a)
  (hag : a ≤ A * gm)
  (hBpos : 0 < (b : ℝ))
  (hB1 : 1 ≤ (b : ℝ))
  (htEq : t' = (b : ℝ) ^ 2 * t)
  (hc :
    IsCoords b m (b * N)
      θ (t) H ν r gm)
  (hrem :
    RemainderLE b m (b * N)
      ρ'
      θ (t) H ν r gm
      (K' * gm ^ 2))
  (hgm : 0 < gm)
  (hr : |r| ≤ K' * gm ^ 2 + a)
  (hν : ν ∈ Set.Icc (1 / 2) 2)
  (hN : Even N)
  (hbN : Even (b * N))
  (htpos : 0 < t)
  (htm : t ≤ θ / (b : ℝ) ^ 2)
  (ht' : t' ∈ Set.Ioc 0 1)
  (hsE :
  let H' := rgStep b N H;
  let μ₀ : TorusField N → Measure (TorusField (b * N)) := fun z => conditionalLaw b (refQuad b m (b * N) ν t) z;
  let V := stepV b m (b * N) ν t H;
  let V₄ := quarticPart b m (b * N) ν t gm;
  let W : TorusField N → ℝ := fun z => jointCumulant (μ₀ z) ![V₄, V₄];
  let E : TorusField N → ℝ := fun z => H' z - refQuad b (m + 1) N ν ((b : ℝ) ^ 2 * t) z - ∫ (φ : TorusField (b * N)), V φ ∂μ₀ z + 1 / 2 * W z;
  ContDiff ℝ 8 E)
  (hdE :
  let H' := rgStep b N H;
  let ρ2 := 2 * ρ';
  let μ₀ : TorusField N → Measure (TorusField (b * N)) := fun z => conditionalLaw b (refQuad b m (b * N) ν t) z;
  let V := stepV b m (b * N) ν t H;
  let V₄ := quarticPart b m (b * N) ν t gm;
  let W : TorusField N → ℝ := fun z => jointCumulant (μ₀ z) ![V₄, V₄];
  let E : TorusField N → ℝ := fun z => H' z - refQuad b (m + 1) N ν ((b : ℝ) ^ 2 * t) z - ∫ (φ : TorusField (b * N)), V φ ∂μ₀ z + 1 / 2 * W z;
  let εE := Ca * (K' * gm ^ 3 + a * gm);
  ∀ k : ℕ, 1 ≤ k → k ≤ 8 → DerivBound ρ2 k E εE)
  (hA4 :
  let H' := rgStep b N H;
  let ρ2 := 2 * ρ';
  DerivBound ρ2 4 H' (Ch * gm))
  (hA5 :
  let H' := rgStep b N H;
  let ρ2 := 2 * ρ';
  DerivBound ρ2 5 H' (Ch * K' * gm^2))
  (hIn :
  let cst : AdmConstants := ⟨ρ, ρ', κ * δ, δ, Λ, Λ', ς, θ⟩;
  IsAdmissible cst b m (b * N) (K * √gm) H)
  (hAdmIn :
  let cst : AdmConstants := ⟨ρ, ρ', κ * δ, δ, Λ, Λ', ς, θ⟩;
  AdmBase cst b m (b * N) (K * √gm) H ν t)
  (hInterp :
  let μ₀ : TorusField N → Measure (TorusField (b * N)) := fun z => conditionalLaw b (refQuad b m (b * N) ν t) z;
  ∀ (k : ℕ) (F : TorusField (b * N) → ℝ), HasExpGrowthDerivsThrough k F →
       (∀ z, Integrable F (μ₀ z)) ∧ ContDiff ℝ ∞ (fun z => ∫ φ, F φ ∂μ₀ z) ∧
       (∀ xs, Integrable (fun φ => derivEntry k F φ xs) (refLaw b m (b * N) ν t)) ∧
       ∀ xs, (∀ z, Integrable (fun φ => contractJ b m N ν t (derivEntry k F φ) xs) (μ₀ z) ∧
         derivEntry k (fun y => ∫ φ, F φ ∂μ₀ y) z xs =
           ∫ φ, contractJ b m N ν t (derivEntry k F φ) xs ∂μ₀ z) ∧
         Integrable (fun z => derivEntry k (fun y => ∫ φ, F φ ∂μ₀ y) z xs)
           (refLaw b (m + 1) N ν ((b : ℝ)^2 * t)) ∧
         refAvgDeriv b (m + 1) N ν ((b : ℝ)^2 * t) k (fun y => ∫ φ, F φ ∂μ₀ y) xs =
           contractJ b m N ν t (refAvgDeriv b m (b * N) ν t k F) xs)
  (hcV4 :
  let V₄ := quarticPart b m (b * N) ν t gm;
  ContDiff ℝ ∞ V₄)
  (hsW :
  let μ₀ : TorusField N → Measure (TorusField (b * N)) := fun z => conditionalLaw b (refQuad b m (b * N) ν t) z;
  let V₄ := quarticPart b m (b * N) ν t gm;
  let W : TorusField N → ℝ := fun z => jointCumulant (μ₀ z) ![V₄, V₄];
  ContDiff ℝ 8 W)
  (hdW :
  let Var := Ccum ^ 3;
  let ρ2 := 2 * ρ';
  let μ₀ : TorusField N → Measure (TorusField (b * N)) := fun z => conditionalLaw b (refQuad b m (b * N) ν t) z;
  let V₄ := quarticPart b m (b * N) ν t gm;
  let W : TorusField N → ℝ := fun z => jointCumulant (μ₀ z) ![V₄, V₄];
  ∀ k : ℕ, 1 ≤ k → k ≤ 8 → DerivBound ρ2 k W (Var * gm^2))
  (hDV2 :
  let V₂ := fun z => ν * r * massQuad b m (b * N) ν t z;
  ∀ k ∈ ({1, 2} : Finset ℕ), DerivBound ρ' k V₂ (Ccum * |r|))
  (hDV :
  let V := stepV b m (b * N) ν t H;
  ∀ k ∈ ({1, 2} : Finset ℕ), DerivBound ρ' k V (Cca * gm))
  (hDV4 :
  let V₄ := quarticPart b m (b * N) ν t gm;
  ∀ k ∈ ({1, 2} : Finset ℕ), DerivBound ρ' k V₄ (Ccum * gm))
  (hMassW :
  let μ₀ : TorusField N → Measure (TorusField (b * N)) := fun z => conditionalLaw b (refQuad b m (b * N) ν t) z;
  let V₂ := fun z => ν * r * massQuad b m (b * N) ν t z;
  ∃ c : ℝ, ∀ z, ∫ φ, V₂ φ ∂μ₀ z =
       1 / 2 * (b : ℝ)^2 * ν * r * (z ⬝ᵥ (refInvDerivT b (m + 1) N ν ((b : ℝ)^2 * t) *ᵥ z)) + c)
  (hQuartW :
  let μ₀ : TorusField N → Measure (TorusField (b * N)) := fun z => conditionalLaw b (refQuad b m (b * N) ν t) z;
  let V₄ := quarticPart b m (b * N) ν t gm;
  ∃ c : ℝ, ∀ z, ∫ φ, V₄ φ ∂μ₀ z = quarticPart b (m + 1) N ν ((b : ℝ)^2 * t) gm z + c)
  (hiVar :
  let μ₀ : TorusField N → Measure (TorusField (b * N)) := fun z => conditionalLaw b (refQuad b m (b * N) ν t) z;
  let V₄ := quarticPart b m (b * N) ν t gm;
  let W : TorusField N → ℝ := fun z => jointCumulant (μ₀ z) ![V₄, V₄];
  ∀ x y, Integrable (fun z => hessian W z x y) (refLaw b (m + 1) N ν ((b : ℝ)^2 * t)))
  (hVarW :
  let μ₀ : TorusField N → Measure (TorusField (b * N)) := fun z => conditionalLaw b (refQuad b m (b * N) ν t) z;
  let V₄ := quarticPart b m (b * N) ν t gm;
  let W : TorusField N → ℝ := fun z => jointCumulant (μ₀ z) ![V₄, V₄];
  ∀ x y, refAvgHessian b (m + 1) N ν ((b : ℝ)^2 * t) W x y = ν^4 * gm^2 * (12 * stepS b m N ν t x y))
  (hCovFine : (refCov b m (b * N) ν t).PosDef)
  (hCovCoarse : (refCov b (m + 1) N ν ((b : ℝ)^2 * t)).PosDef)
  (hNPK :
  let ρ2 := 2 * ρ';
  ∀ xs, |stepN b m N ν t xs| + |quarticProfile b (m + 1) N ν ((b : ℝ)^2 * t) xs| ≤
       Cs * env ρ2 1 xs)
  (hSrow :
  let ρ2 := 2 * ρ';
  ∀ x y, |stepS b m N ν t x y| ≤ Cs * env ρ2 1 ![x, y])
  (hI0 :
    (∀ (φ' : TorusField N), HasGibbsDensity (conditionalPotential b (refQuad b m (b * N) ν t) φ')) ∧
      (∀ (k : ℕ),
          3 ≤ k →
            ∀ (ε : ℝ),
              0 ≤ ε →
                (∀ (F : TorusField (b * N) → (Fin k → TorusSite (b * N)) → ℝ),
                    (∀ (xs : Fin k → TorusSite (b * N)), Measurable fun φ => F φ xs) →
                      (∀ (φ : TorusField (b * N)) (xs : Fin k → TorusSite (b * N)),
                          |F φ xs| ≤ ε * envGrowth ρ' 1 xs φ) →
                        ∀ (φ' : TorusField N) (ys : Fin k → TorusSite N),
                          Integrable (fun φ => contractJ b m N ν t (F φ) ys)
                              (conditionalLaw b (refQuad b m (b * N) ν t) φ') ∧
                            |∫ (φ : TorusField (b * N)),
                                  contractJ b m N ν t (F φ)
                                    ys ∂conditionalLaw b (refQuad b m (b * N) ν t) φ'| ≤
                              Cj k * (b : ℝ) ^ ((4 : ℤ) - k) * ε * envGrowth (2 * ρ') 1 ys φ') ∧
                  ∀ (F : (Fin k → TorusSite (b * N)) → ℝ),
                    (∀ (xs : Fin k → TorusSite (b * N)), |F xs| ≤ ε * env ρ' 1 xs) →
                      ∀ (ys : Fin k → TorusSite N),
                        |contractJ b m N ν t F ys| ≤ Cj k * (b : ℝ) ^ ((4 : ℤ) - k) * ε * env (2 * ρ') 1 ys) ∧
        ∀ (F : (Fin 4 → TorusSite (b * N)) → ℝ),
          TensorTranslationInvariant F →
            tensorTotal F = 0 →
              norm4 ρ' (contractJ b m N ν t F) ≤ Cj 4 * ((b : ℝ))⁻¹ * norm4 ρ' F ∧
                ∀ (ε : ℝ),
                  (∀ (xs : Fin 4 → TorusSite (b * N)), |F xs| ≤ ε * env ρ' 1 xs) →
                    ∀ (ys : Fin 4 → TorusSite N),
                      |contractJ b m N ν t F ys| ≤ Cj 4 * ((b : ℝ))⁻¹ * ε * env (2 * ρ') 1 ys)
  (hJ0 :
    ∀ (ε : ℝ) (F : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ),
      MatrixTranslationInvariant F →
        matrixTotal F = 0 →
          (∀ (x : TorusSite (b * N)), ∑ y, rexp (ρ' * torusDist x y) * |F x y| ≤ ε) →
            (∀ (x' : TorusSite N),
                ∑ y', rexp (ρ' * torusDist x' y') * |((refJ b m N ν t)ᵀ * F * refJ b m N ν t) x' y'| ≤
                  Cj2 * (b : ℝ) * ε) ∧
              (MatrixLatticeSymmetric F →
                secondMoment F = 0 →
                  (∀ (x' : TorusSite N),
                      ∑ y',
                          rexp (ρ' * torusDist x' y') *
                            |((refJ b m N ν t)ᵀ * F * refJ b m N ν t) x' y'| ≤
                        Cj2 * √((b : ℝ) ^ 3)⁻¹ * ε) ∧
                    |secondMoment ((refJ b m N ν t)ᵀ * F * refJ b m N ν t)| ≤ Cj2late * t ^ 2 * ε))
  (hBdiag : ∀ x, refCov b (m + 1) N ν t' x x ≤ Dr)
  (hCovNext : (refCov b (m + 1) N ν t').PosDef)
  (hTbSym : (refInvDerivT b m (b * N) ν t).IsSymm)
  (hTcSym : (refInvDerivT b (m + 1) N ν t').IsSymm)
  (hTdecay : ∀ p ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ x y,
      |refInvDerivT b (m + 1) N p t' x y| ≤ Dr * exp (-cr * torusDist x y))
  (hTfC : matrixTotal (refCov b m (b * N) ν t)⁻¹ = t * (1 + t * tau b m)⁻¹)
  (hTfT : matrixTotal (refInvDerivT b m (b * N) ν t) = ((1 + t * tau b m)⁻¹)^2)
  (hCtot : ∀ p ∈ Set.Icc (1 / 2 : ℝ) 2,
      matrixTotal (refCov b (m + 1) N p t')⁻¹ = t' * (1 + t' * tau b (m + 1))⁻¹)
  (hTtot : ∀ p ∈ Set.Icc (1 / 2 : ℝ) 2,
      matrixTotal (refInvDerivT b (m + 1) N p t') = ((1 + t' * tau b (m + 1))⁻¹)^2)
  (hPtot : tensorTotal (quarticProfile b (m + 1) N ν t') = ((1 + t' * tau b (m + 1))⁻¹)^4)
  (hUs :
  let Av := 2 * rexp (Dr / 2) * convexExpMass (2 * ρ');
  let Z := 2 * Ca + C0;
  let Err := Ca * (1 + A);
  let Move := Ch * Z;
  let Mc := 18 * (96 * Rrow * Cs + Rrow * Av * Err + Rrow * Move) + 2 * (b : ℝ) ^ 2;
  let Bβ := 81 * Cs * convexExpMass (2 * ρ') ^ 4;
  let Cr := (b : ℝ) ^ 2 * (1 + A) + 1;
  let A2 := Cexp * (6 + Cr) * convexExpMass ρ';
  let us : Fin 10 → ℝ := ![2, K', 2 * (b : ℝ) ^ 2 * (1 + A), (1 + A) * (2 * Ca + C0 * K'), 10 * (Bβ + Cg * (1 + A)), Ch * K' * (2 * Ca + C0 * K'), Mc * (1 + A), (A2 / (9 / 10 * K)) ^ 2, (Ch * K' / (9 / 10 * K) ^ 3) ^ 2, 2 * (K / ε0) ^ 2];
  ∀ (i : Fin 10), us i * gm ≤ 1)
  (hgmHalf : 2 * gm ≤ 1)
  (hgm1 : gm ≤ 1)
  (hKgm : K' * gm ≤ 1)
  (ν' r' g' : ℝ)
  (hc' :
    IsCoords b (m + 1) (N) θ (t')
      (rgStep b (N) H) ν' r' g')
  (hν' : ν' ∈ Set.Icc (1 / 2) 2)
  (hNu :
    |ν' - ν| ≤ Ca * (gm ^ 2 + K' * gm ^ 3) + C0 * K' * t ^ 2 * gm ^ 2 ∧
      |ν' - (ν + betaPrimeCoef b m (N) ν (t) * gm ^ 2)| ≤
          Cn * (gm ^ 3 + t ^ 2 * gm ^ 2 + a * gm) ∧
        (∀ (x y : TorusSite (N)),
            |refAvgHessian b (m + 1) (N) ν' (t')
                    (rgStep b (N) H) x y -
                  refAvgHessian b (m + 1) (N) ν (t')
                    (rgStep b (N) H) x y| ≤
              Ch * gm * |ν' - ν| * env (2 * ρ') 1 ![x, y]) ∧
          (∀ (xs : Fin 4 → TorusSite (N)),
              |refAvgDeriv b (m + 1) (N) ν' (t') 4
                      (rgStep b (N) H) xs -
                    refAvgDeriv b (m + 1) (N) ν (t') 4
                      (rgStep b (N) H) xs| ≤
                Ch * K' * gm ^ 2 * |ν' - ν| * env (2 * ρ') 1 xs) ∧
            ∀ (xs : Fin 6 → TorusSite (N)),
              |refAvgDeriv b (m + 1) (N) ν' (t') 6
                      (rgStep b (N) H) xs -
                    refAvgDeriv b (m + 1) (N) ν (t') 6
                      (rgStep b (N) H) xs| ≤
                Ch * K' * gm ^ 2 * |ν' - ν| * env (2 * ρ') 1 xs)
  (hQ4 :
    have F := fun xs =>
      coordF4 b (m + 1) (N) (t')
            (rgStep b (N) H) ν' g' xs -
          contractJ b m (N) ν (t)
            (coordF4 b m (b * N) (t) H ν gm) xs -
        ν ^ 4 * gm ^ 2 *
          (stepN b m (N) ν (t) xs -
            tensorTotal (stepN b m (N) ν (t)) /
                tensorTotal
                  (quarticProfile b (m + 1) (N) ν ((b : ℝ) ^ 2 * t)) *
              quarticProfile b (m + 1) (N) ν ((b : ℝ) ^ 2 * t) xs);
    norm4 ρ' F ≤ Cqn * (gm ^ 3 + a * gm) ∧
      ∀ (xs : Fin 4 → TorusSite (N)),
        |F xs| ≤ Cq * (K' * gm ^ 3 + a * gm) * env ρ' 1 xs)
  (hgStep :
    |g' - (gm - betaCoef b m (N) ν (t) * gm ^ 2)| ≤
      Cg * (gm ^ 3 + a * gm))

include Cj2late hDm hDr hcρ hρ' Cj hCj Cj2 hCj2 hRrow hb hb0 ho C0 hC0 hCexp Cs hCs hθmax' hθ hθhalf hς hε0 Ch
  hCh Ccum hCcum K hK hpK A hA Ca hCa Cq hCq Cca hCca hMc K' hK' hpK' Cn Cqn Cg hCg ν r gm a ha hag hBpos hB1
  htEq hc hrem hgm hr hν hN hbN htpos htm ht' hsE hdE hA4 hA5 hIn hAdmIn hInterp hcV4 hsW hdW hDV2 hDV
  hDV4 hMassW hQuartW hiVar hVarW hCovFine hCovCoarse hNPK hSrow hI0 hJ0 hBdiag hCovNext hTbSym hTcSym hTdecay
  hTfC hTfT hCtot hTtot hPtot hUs hgmHalf hgm1 hKgm ν' r' g' hc' hν' hNu hQ4 hgStep


public theorem stepCCont_pointwise :
  let Av := 2 * rexp (Dr / 2) * convexExpMass (2 * ρ');
  let Z := 2 * Ca + C0;
  let Err := Ca * (1 + A);
  let Move := Ch * Z;
  let Mc := 18 * (96 * Rrow * Cs + Rrow * Av * Err + Rrow * Move) + 2 * (b : ℝ) ^ 2;
  |r' - (b : ℝ) ^ 2 * r| ≤ Mc * (gm ^ 2 + a * gm) ∧
      RemainderLE b (m + 1) (N) ρ' θ (t')
          (rgStep b (N) H) ν' r' g' (K' * g' ^ 2) ∧
        IsAdmissible { ϱ := ρ, ϱ' := ρ', γ := κ * δ, δ := δ, Λ := Λ, Λ' := Λ', ς := ς, θ := θ } b (m + 1)
          (N) (K * √g') (rgStep b (N) H) := by
  intro Av Z Err Move Mc
  let Prow := 1 + 9 * (Rrow * Dr)
  let B0 := 32 * (Cj2 + Cj 4 + Cj 6 + Cj 8 + 1)
  let T0 := 2 * Prow * Rrow * Dm * C0
  let θmax := min (1 / 2) √(32 * T0)⁻¹
  let R2c := Prow * Rrow * (96 * Cs + Av * Err + Move + 4 * Dm * Ca)
  let R4c := 16 * Cs * (1 + 81 * Cs * convexExpMass (2 * ρ') ^ 4) + Cq * (1 + A)
  let Var := Ccum ^ 3
  let R6c := Av * (Var / 2 + Err) + 1
  let R8c := Var / 2 + Err
  let Bβ := 81 * Cs * convexExpMass (2 * ρ') ^ 4
  let Cr := (b : ℝ) ^ 2 * (1 + A) + 1
  let A2 := Cexp * (6 + Cr) * convexExpMass ρ'
  let us : Fin 10 → ℝ :=
    ![2, K', 2 * (b : ℝ) ^ 2 * (1 + A), (1 + A) * (2 * Ca + C0 * K'), 10 * (Bβ + Cg * (1 + A)),
      Ch * K' * (2 * Ca + C0 * K'), Mc * (1 + A), (A2 / (9 / 10 * K)) ^ 2, (Ch * K' / (9 / 10 * K) ^ 3) ^ 2,
      2 * (K / ε0) ^ 2]
  let H' := rgStep b N H
  let ρ2 := 2 * ρ'
  let μ₀ : TorusField N → Measure (TorusField (b * N)) := fun z => conditionalLaw b (refQuad b m (b * N) ν t) z
  let V := stepV b m (b * N) ν t H
  let V₄ := quarticPart b m (b * N) ν t gm
  let W : TorusField N → ℝ := fun z => jointCumulant (μ₀ z) ![V₄, V₄]
  let E : TorusField N → ℝ := fun z =>
    H' z - refQuad b (m + 1) N ν ((b : ℝ) ^ 2 * t) z - ∫ (φ : TorusField (b * N)), V φ ∂μ₀ z + 1 / 2 * W z
  have hρ2 : 0 < ρ2 := by dsimp [ρ2]; positivity
  let S := stepS b m N ν t
  let J := refJ b m N ν t
  let TF := refInvDerivT b m (b * N) ν t
  let T := refInvDerivT b (m + 1) N ν t'
  let T' := refInvDerivT b (m + 1) N ν' t'
  let F₂ := Jᵀ * coordF2 b m (b * N) t H ν r * J
  let Sweight := 6 * (ν^4 * gm^2)
  let u := (b : ℝ)^2 * ν * r
  let EA := refAvgHessian b (m + 1) N ν t' E
  let MoveH := refAvgHessian b (m + 1) N ν' t' H' - refAvgHessian b (m + 1) N ν t' H'
  have hbase := @stepCCont_mass_data Dr ρ' Rrow b ib θ hRows m N iN t t' H
    hρ' hb ho C0 hC0 Cs hCs hθ hθhalf Ch hCh Ccum hCcum A hA Ca hCa Cca hCca K' hpK' ν r gm a
    ha hag hB1 htEq hc hgm hr hν htpos htm ht' hsE hdE hInterp hsW hDV2 hDV hMassW hiVar hVarW
    hCovFine hCovCoarse hSrow hBdiag hCovNext hTbSym hTcSym hTfC hTfT hCtot hTtot (hUs 3)
    hgm1 hKgm ν' r' g' hc' hν' hNu.1 hNu.2.2.1
  obtain ⟨hmassBound, hBoriginal, εErow, hMrow, hshift, hshift1, hTfine, hCfine, hEsmall, hrf⟩ := hbase
  have hmass : |r' - (b : ℝ)^2 * r| ≤ Mc * (gm^2 + a * gm) :=
    hmassBound.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg ha hgm.le)) hMc.le)
  refine ⟨hmass, ?_⟩
  have hRcpos : 0 ≤ R2c ∧ 0 ≤ R4c ∧ 0 ≤ R6c ∧ 0 ≤ R8c := by
    have := convexExpMass_pos (show 0 < 2 * ρ' by positivity)
    dsimp [R2c, R4c, R6c, R8c, Av, Prow, Err, Move, Z]
    exact ⟨by positivity, by positivity, by positivity, by positivity⟩
  have hkLarge : 1 + 32 * (R2c + R4c + R6c + R8c) ≤ K' := hK'
  have hR2sm : R2c ≤ K' / 32 := by linarith only [hkLarge, hRcpos.2.1, hRcpos.2.2.1, hRcpos.2.2.2]
  have hR4sm : R4c ≤ K' / 32 := by linarith only [hkLarge, hRcpos.1, hRcpos.2.2.1, hRcpos.2.2.2]
  have hR6sm : R6c ≤ K' / 32 := by linarith only [hkLarge, hRcpos.1, hRcpos.2.1, hRcpos.2.2.2]
  have hR8sm : R8c ≤ K' / 32 := by linarith only [hkLarge, hRcpos.1, hRcpos.2.1, hRcpos.2.2.1]
  have hFast {c : ℝ} (h : 32 * c ≤ B0) : c * (b : ℝ)⁻¹ ≤ 1 / 32 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hBpos]
    linarith only [h.trans hb0]
  have hhF2 := stepCCont_coordF2_translation hc hCovFine
  obtain ⟨hF2tot, hF2sec⟩ := stepCCont_coordF2_moments hc hTfine
  have hF2lat := stepCCont_coordF2_lattice hc hCovFine
  obtain ⟨cj, hcj⟩ := stepCCont_refJ_constant (m := m) (N := N) ho hCovFine hCfine
  have hF₂zero : matrixTotal F₂ = 0 := stepC_contract_zero_total _ J hhF2 hF2tot cj hcj
  have hsqrtb : sqrt (((b : ℝ)^3)⁻¹) ≤ (b : ℝ)⁻¹ := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [inv_pow]
    exact inv_pow_le_inv_pow_of_le hB1 (by decide : (2 : ℕ) ≤ 3)
  have hfast2 : Cj2 * sqrt (((b : ℝ)^3)⁻¹) ≤ 1 / 32 :=
    (mul_le_mul_of_nonneg_left hsqrtb hCj2.le).trans (hFast (by
      dsimp [B0]
      linarith only [hCj 4, hCj 6, hCj 8]))
  have hF₂row x : ∑ y, exp (ρ' * torusDist x y) * |F₂ x y| ≤ (1 / 32) * (K' * gm^2) :=
    (((hJ0 _ _ hhF2 hF2tot hrem.2.1).2 hF2lat hF2sec).1 x).trans
      (mul_le_mul_of_nonneg_right hfast2 (by positivity))
  have hu : |u| ≤ 1 := by
    have hνabs : |ν| ≤ 2 := abs_le.mpr ⟨by linarith only [hν.1], hν.2⟩
    have h := hUs 2
    dsimp [u]
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (b : ℝ))]
    calc
      _ ≤ ((b : ℝ)^2 * 2) * ((1 + A) * gm) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hνabs (sq_nonneg _)) hrf (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        convert h using 1
        dsimp [us]
        ring
  have hsWgt : |Sweight| ≤ 96 * gm^2 := by
    have hνabs : |ν| ≤ 2 := abs_le.mpr ⟨by linarith only [hν.1], hν.2⟩
    have h := pow_le_pow_left₀ (abs_nonneg ν) hνabs 4
    rw [pow_abs, abs_of_nonneg (by positivity : 0 ≤ ν^4)] at h
    dsimp [Sweight]
    rw [abs_of_nonneg (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg gm)]
  have heEnv {c : ℝ} (hc : ρ2 ≤ c) (x y : TorusSite N) :
      exp (-c * torusDist x y) ≤ env ρ2 1 ![x, y] :=
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) (sqrt_nonneg _))).trans
      (stepCCont_exp_le_env ρ2 x y)
  have hcρr : ρ2 ≤ cr := by
    have h : ρ' < min cr cm / 2 := hcρ
    linarith only [h, min_le_left cr cm]
  have hcρm : ρ2 ≤ cm := by
    have h : ρ' < min cr cm / 2 := hcρ
    linarith only [h, min_le_right cr cm]
  have hTrow : ∀ x, ∑ y, exp (ρ' * torusDist x y) * |T' x y| ≤ Rrow * Dr := by
    apply hRows N T' Dr hDr.le
    intro x y
    exact (hTdecay ν' hν' x y).trans (mul_le_mul_of_nonneg_left (heEnv hcρr x y) hDr.le)
  let Cdiff := (refCov b (m + 1) N ν' t')⁻¹ - (refCov b (m + 1) N ν t')⁻¹
  let G₂ := -Sweight • S + EA + MoveH - Cdiff - u • (T' - T)
  have hBf : coordB b (m + 1) N t' H' ν' - u • T' = F₂ + G₂ := by
    have hh := stepCCont_B_fitted (ν' := ν') hBoriginal
    change coordB b (m + 1) N t' H' ν' - u • T' =
      F₂ - Sweight • S + EA + MoveH - Cdiff - u • (T' - T) at hh
    rw [hh]
    unfold G₂
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  let R2base := 96 * Cs + Av * Err + Move + 4 * Dm * Ca
  let G2cost := R2base * gm^2 + 2 * Dm * C0 * θ^2 * (K' * gm^2)
  have hG2cost : 0 ≤ G2cost := by
    have := convexExpMass_pos (show 0 < 2 * ρ' by positivity)
    dsimp [G2cost, R2base, Av, Err, Move, Z]
    positivity
  have hG₂ (x y : TorusSite N) : |G₂ x y| ≤ G2cost * env ρ2 1 ![x, y] := by
    let en := env ρ2 (1 : TorusField N) ![x, y]
    have hEn : 0 ≤ en := stepCCont_env_nonneg _
    have hmxy := hMove b hb ho N hN (m + 1) t' ht' ν hν ν' hν' x y
    have hdC : |Cdiff x y| ≤ Dm * |ν' - ν| * en :=
      hmxy.1.trans (mul_le_mul_of_nonneg_left (heEnv hcρm x y) (by positivity))
    have hdT : |(T' - T) x y| ≤ Dm * |ν' - ν| * en :=
      hmxy.2.trans (mul_le_mul_of_nonneg_left (heEnv hcρm x y) (by positivity))
    have hw : |(-Sweight • S) x y| ≤ (96 * gm^2) * (Cs * en) := by
      simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_neg]
      exact mul_le_mul hsWgt (hSrow x y) (abs_nonneg _) (by positivity)
    have htu : |(u • (T' - T)) x y| ≤ Dm * |ν' - ν| * en := by
      simp only [Matrix.smul_apply, smul_eq_mul, abs_mul]
      exact (mul_le_mul hu hdT (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    change |(-Sweight • S) x y + EA x y + MoveH x y - Cdiff x y - (u • (T' - T)) x y| ≤ _
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
        (add_le_add hw (εErow x y))) (hMrow x y))) hdC)) htu) |>.trans ?_
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hshift hDm.le) hEn
    change Dm * |ν' - ν| * en ≤ _ at h
    dsimp [G2cost, R2base]
    nlinarith only [h]
  have hTlower : (1 / 9 : ℝ) ≤ matrixTotal T' := by
    rw [hTtot ν' hν']
    obtain ⟨hl, hh⟩ := tau_mem_Icc hb (m + 1)
    have htT := mul_le_mul ht'.2 hh hl (by norm_num : (0 : ℝ) ≤ 1)
    have h3 : 1 + t' * tau b (m + 1) ≤ 3 := by linarith only [htT]
    have hi := inv_anti₀ (show 0 < 1 + t' * tau b (m + 1) from add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht'.1.le hl)) h3
    simpa only [show (3 : ℝ)⁻¹ ^ 2 = 1 / 9 by norm_num] using pow_le_pow_left₀ (by positivity : 0 ≤ (3 : ℝ)⁻¹) hi 2
  have hF₂' := stepCCont_project_rows hρ' hc' hBf hF₂zero hF₂row (hRows N G₂ G2cost hG2cost hG₂) hTlower hTrow
  have hthin : T0 * θ^2 ≤ 1 / 32 := by
    have hT0 : 0 < T0 := by dsimp [T0, Prow]; positivity
    have h := (show θ < θmax from hθmax').le.trans (min_le_right _ _)
    have hh := pow_le_pow_left₀ hθ.le h 2
    rw [sq_sqrt (by positivity)] at hh
    calc
      _ ≤ T0 * (32 * T0)⁻¹ := mul_le_mul_of_nonneg_left hh hT0.le
      _ = _ := by field_simp
  have h2final x :
      ∑ y, exp (ρ' * torusDist x y) * |coordF2 b (m + 1) N t' H' ν' r' x y| ≤
        (1 / 2) * (K' * gm^2) := by
    refine (hF₂' x).trans ?_
    have he : Prow * (Rrow * G2cost) = R2c * gm^2 + (T0 * θ^2) * (K' * gm^2) := by
      change Prow * (Rrow * (R2base * gm^2 + 2 * Dm * C0 * θ^2 * (K' * gm^2))) =
        (Prow * Rrow * R2base) * gm^2 + ((2 * Prow * Rrow * Dm * C0) * θ^2) * (K' * gm^2)
      ring
    change (1 / 32) * (K' * gm^2) + Prow * (Rrow * G2cost) ≤ _
    rw [he]
    have h1 := mul_le_mul_of_nonneg_right hR2sm (sq_nonneg gm)
    have h2 := mul_le_mul_of_nonneg_right hthin (show 0 ≤ K' * gm^2 by positivity)
    linarith only [h1, h2, show 0 ≤ K' * gm^2 by positivity]
  have hF4 := stepCCont_coordF4_properties hc hCovFine
  have hc4fast : Cj 4 * (b : ℝ)⁻¹ ≤ 1 / 32 := hFast (by
    dsimp [B0]
    linarith only [hCj2, hCj 6, hCj 8])
  have h4trans xs :
      |contractJ b m N ν t (coordF4 b m (b * N) t H ν gm) xs| ≤
        (1 / 32) * (K' * gm^2) * env ρ2 1 xs :=
    (((hI0.2.2 _ hF4.1 hF4.2).2 _ hrem.2.2.1) xs).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc4fast (by positivity))
        (stepCCont_env_nonneg xs))
  have hpEq : quarticProfile b (m + 1) N ν t' =
      quarticProfile b (m + 1) N ν ((b : ℝ)^2 * t) :=
    congrArg (quarticProfile b (m + 1) N ν) htEq
  have hNP (xs : Fin 4 → TorusSite N) :
      |stepN b m N ν t xs| + |quarticProfile b (m + 1) N ν t' xs| ≤ Cs * env ρ2 1 xs := by
    rw [hpEq]
    exact hNPK xs
  have hq4 (xs : Fin 4 → TorusSite N) :
      |coordF4 b (m + 1) N t' H' ν' g' xs -
        contractJ b m N ν t (coordF4 b m (b * N) t H ν gm) xs -
        ν^4 * gm^2 * (stepN b m N ν t xs -
          tensorTotal (stepN b m N ν t) / tensorTotal (quarticProfile b (m + 1) N ν t') *
            quarticProfile b (m + 1) N ν t' xs)| ≤ Cq * (K' * gm^3 + a * gm) * env ρ' 1 xs := by
    rw [hpEq]
    exact hQ4.2 xs
  obtain ⟨hgLow, hgUpper, h4final⟩ :=
    stepCCont_pointwise_quartic hb hρ' hν ht' htEq hgm hgm1 hag hKgm hpK' hCs hCg hCq
      hNP hPtot h4trans hq4 hgStep (hUs 4) hR4sm
  have hRemainder : RemainderLE b (m + 1) N ρ' θ t' H' ν' r' g' (K' * g'^2) :=
    @stepCCont_high Dr ρ' Rrow b ib Cexp θ ε0 hExp m N iN t t' H hρ' Cj hCj Cj2 hCj2 hb hb0 ho C0 hCexp Cs
      hθ hθhalf Ch hCh Ccum hCcum K A Ca hCa K' hpK' Cn Cg ν r gm a ha hBpos hB1 htEq hc hrem hgm hN hbN hsE
      hdE hInterp hcV4 hsW hdW hDV2 hDV4 hMassW hQuartW hI0 hBdiag hCovNext hTbSym hUs hgm1 ν' r' g' hc' hNu
      hgLow hTfine hshift1 hEsmall hR6sm hR8sm h2final h4final
  refine ⟨hRemainder, ?_⟩
  exact @stepCCont_pointwise_adm Dr ρ κ δ Λ ρ' Rrow b ib Cexp θ Λ' ς ε0 hExp m N iN t t' H hAdmit hρ' C0
    hCexp Cs hθ hθhalf hε0 Ch hCh K hK hpK A hA Ca K' hpK' ν r gm hgm hN htm hA4 hA5 hIn hAdmIn hgmHalf hKgm
    ν' r' g' hc' hgLow hgUpper hrf hmassBound hRemainder hς (hUs 6) (hUs 7) (hUs 8) (hUs 9)

end

end Phi44.Proofs
