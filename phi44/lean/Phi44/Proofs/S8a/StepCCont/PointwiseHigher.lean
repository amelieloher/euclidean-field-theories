module

public import Phi44.Defs.S8a.Growth
public import Phi44.Defs.S8a.StepObjects
public import Phi44.Defs.S7b.HelfferSjostrand
public import Phi44.Defs.S7b.JointCumulant
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S8a.StepCCont.Bounds
import Phi44.Proofs.S8a.StepCCont.Growth
import Phi44.Proofs.S8a.StepCCont.Hessian
import Phi44.Proofs.S8a.StepCCont.Higher
import Phi44.Proofs.S8a.StepCCont.Polynomial
import Phi44.Proofs.S8a.StepCCont.Residual
import Phi44.Proofs.S8a.StepCCont.SubtractMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The sixth and eighth derivatives after one step -/

open Filter Topology MeasureTheory Finset Matrix Real
open scoped ContDiff

namespace Phi44.Proofs

section

variable (Dr ρ' : ℝ)
  (Rrow : ℝ)
  (b : ℕ)
  [ib : NeZero b]
  (Cexp : ℝ)
  (θ : ℝ)
  (ε0 : ℝ)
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
  (hρ' : 0 < ρ')
  (Cj : ℕ → ℝ)
  (hCj : ∀ (k : ℕ), 0 < Cj k)
  (Cj2 : ℝ)
  (hCj2 : Cj2 > 0)
  (hb : 3 ≤ b)
  (hb0 :
  let B0 := 32 * (Cj2 + Cj 4 + Cj 6 + Cj 8 + 1);
  B0 ≤ (b : ℝ))
  (ho : Odd b)
  (C0 : ℝ)
  (hCexp : Cexp > 0)
  (Cs : ℝ)
  (hθ : 0 < θ)
  (hθhalf : θ ≤ 1 / 2)
  (Ch : ℝ)
  (hCh : Ch > 0)
  (Ccum : ℝ)
  (hCcum : Ccum > 0)
  (K : ℝ)
  (A : ℝ)
  (Ca : ℝ)
  (hCa : Ca > 0)
  (K' : ℝ)
  (hpK' : 0 < K')
  (Cn Cg : ℝ)
  (ν r gm a : ℝ)
  (ha : 0 ≤ a)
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
  (hN : Even N)
  (hbN : Even (b * N))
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
  (hBdiag : ∀ x, refCov b (m + 1) N ν t' x x ≤ Dr)
  (hCovNext : (refCov b (m + 1) N ν t').PosDef)
  (hTbSym : (refInvDerivT b m (b * N) ν t).IsSymm)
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
  (hgm1 : gm ≤ 1)
  (ν' r' g' : ℝ)
  (hc' :
    IsCoords b (m + 1) (N) θ (t')
      (rgStep b (N) H) ν' r' g')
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
  (hgLow : 9/10 * gm ≤ g')
  (hTfine : matrixTotal (refInvDerivT b m (b * N) ν t) ≠ 0)
  (hshift1 : |ν' - ν| ≤ (2 * Ca + C0 * K') * gm^2)
  (hEsmall : Ca * (K' * gm^3 + a * gm) ≤ Ca * (1 + A) * gm^2)
  (hR6sm : (2 * exp (Dr/2) * convexExpMass (2*ρ') * (Ccum^3/2 + Ca * (1+A)) + 1) ≤ K' / 32)
  (hR8sm : Ccum^3/2 + Ca * (1+A) ≤ K' / 32)
  (h2final : ∀ x, ∑ y, exp (ρ' * torusDist x y) *
  |coordF2 b (m + 1) N t' (rgStep b N H) ν' r' x y| ≤ (1 / 2) * (K' * gm^2))
  (h4final : ∀ xs, |coordF4 b (m + 1) N t' (rgStep b N H) ν' g' xs| ≤
  (1 / 2) * (K' * gm^2) * env ρ' 1 xs)

include Dr ρ' Rrow b ib Cexp θ ε0 hExp m N iN t t' H hρ' Cj hCj Cj2 hCj2 hb hb0 ho C0 hCexp Cs hθ hθhalf Ch
  hCh Ccum hCcum K A Ca hCa K' hpK' Cn Cg ν r gm a ha hBpos hB1 htEq hc hrem hgm hN hbN hsE hdE hInterp hcV4
  hsW hdW hDV2 hDV4 hMassW hQuartW hI0 hBdiag hCovNext hTbSym hUs hgm1 ν' r' g' hc' hNu hgLow hTfine hshift1
  hEsmall hR6sm hR8sm h2final h4final

public theorem stepCCont_high :
    RemainderLE b (m + 1) N ρ' θ t' (rgStep b N H) ν' r' g' (K' * g'^2) := by
  let Av := 2 * exp (Dr / 2) * convexExpMass (2 * ρ')
  let Err := Ca * (1 + A)
  let B0 := 32 * (Cj2 + Cj 4 + Cj 6 + Cj 8 + 1)
  let Var := Ccum ^ 3
  let R6c := Av * (Var / 2 + Err) + 1
  let H' := rgStep b N H
  let ρ2 := 2 * ρ'
  let μ₀ : TorusField N → Measure (TorusField (b * N)) := fun z => conditionalLaw b (refQuad b m (b * N) ν t) z
  let V := stepV b m (b * N) ν t H
  let V₂ := fun z => ν * r * massQuad b m (b * N) ν t z
  let V₄ := quarticPart b m (b * N) ν t gm
  let R := stepVr b m (b * N) ν t r gm H
  let W : TorusField N → ℝ := fun z => jointCumulant (μ₀ z) ![V₄, V₄]
  let E : TorusField N → ℝ := fun z =>
    H' z - refQuad b (m + 1) N ν ((b : ℝ) ^ 2 * t) z - ∫ (φ : TorusField (b * N)), V φ ∂μ₀ z + 1 / 2 * W z
  let εE := Ca * (K' * gm ^ 3 + a * gm)
  have hρ2 : 0 < ρ2 := by dsimp [ρ2]; positivity
  have hAv : 0 ≤ Av := by
    have := convexExpMass_pos hρ2
    dsimp [Av]
    positivity
  have hEpos : 0 ≤ εE := by dsimp [εE]; positivity
  have hθ1 : θ ≤ 1 := hθhalf.trans (by norm_num)
  have htargetSize : (1 / 2) * (K' * gm^2) ≤ K' * g'^2 := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 9 / 10 * gm) hgLow 2
    nlinarith only [mul_le_mul_of_nonneg_left hh hpK'.le, show 0 ≤ K' * gm^2 by positivity]
  have hFast {c : ℝ} (h : 32 * c ≤ B0) : c * (b : ℝ)⁻¹ ≤ 1 / 32 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hBpos]
    linarith only [h.trans hb0]
  let H₀ := fun z => H z - ν * r * massQuad b m (b * N) ν t z
  have hRem0 := stepCCont_remove_mass hrem hTbSym hTfine
  have hExp0 := hExp θ ⟨hθ, hθ1⟩ K' hpK'.le (b * N) hbN m t H₀ ν 0 gm
    hRem0.1.2.2.2.2 hgm hgm1 hRem0 (by rw [abs_zero]; positivity)
  have hcR : ContDiff ℝ 8 R := by
    have hh := hRem0.1.2.2.2.2.1.2.2.1
    have hQ : ContDiff ℝ 8 (refQuad b m (b * N) ν t) :=
      (stepCCont_quadratic_smooth ((refCov b m (b * N) ν t)⁻¹)).of_le (by simp)
    exact ((hh.sub contDiff_const).sub hQ).sub (hcV4.of_le (by simp))
  have hgR := stepCCont_growth hρ'.le (by decide : 1 ≤ 8) hcR
    (fun k hk hk8 => ⟨Cexp * K' * gm^2, by positivity, hExp0.2.1 k hk hk8⟩)
  have hgR6 : HasExpGrowthDerivsThrough 6 R :=
    ⟨hgR.1.of_le (by norm_num), fun k hk => hgR.2 k (by omega)⟩
  have hI6 := hInterp 6 R hgR6
  have hI8 := hInterp 8 R hgR
  let Uᵣ := fun z : TorusField N => ∫ φ, R φ ∂μ₀ z
  have hUR : ContDiff ℝ ∞ Uᵣ := hI8.2.1
  have hcV₂ : ContDiff ℝ 2 V₂ :=
    (contDiff_const.mul (stepCCont_quadratic_smooth (refInvDerivT b m (b * N) ν t))).of_le (by simp)
  have hiV₂ := (hInterp 2 V₂ (stepCCont_growth hρ'.le (by decide : 1 ≤ 2) hcV₂
    fun k hk hk2 => ⟨Ccum * |r|, by positivity, hDV2 k (by simp; omega)⟩)).1
  have hiV₄ := (hInterp 2 V₄ (stepCCont_growth hρ'.le (by decide : 1 ≤ 2) (hcV4.of_le (by simp))
    fun k hk hk2 => ⟨Ccum * gm, by positivity, hDV4 k (by simp; omega)⟩)).1
  have hHigh (k : ℕ) (hk : 4 < k) (hk8 : k ≤ 8) (z : TorusField N) (xs : Fin k → TorusSite N) :
      derivEntry k H' z xs = derivEntry k Uᵣ z xs - 1 / 2 * derivEntry k W z xs + derivEntry k E z xs :=
    stepCCont_high_expansion (N := N) (ν := ν) (t := t) (r := r) (g := gm) (H := H)
      hk z xs (fun z => ⟨hiV₂ z, hiV₄ z, hI8.1 z⟩) hMassW hQuartW
      (hUR.of_le (by simp)) (hsW.of_le (by exact_mod_cast hk8)) (hsE.of_le (by exact_mod_cast hk8))
  have hR6eq : refAvgDeriv b m (b * N) ν t 6 R = refAvgDeriv b m (b * N) ν t 6 H := by
    funext xs
    unfold refAvgDeriv
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z =>
      stepCCont_residual_high (by decide : 4 < 6) (r := r) (g := gm)
        (hc.1.2.2.1.of_le (by norm_num)) z xs
  have hR8eq (z : TorusField (b * N)) : derivEntry 8 R z = derivEntry 8 H z :=
    funext (stepCCont_residual_high (by decide) hc.1.2.2.1 z)
  have hb6fast : Cj 6 * (b : ℝ)^((4 : ℤ) - (6 : ℕ)) ≤ 1 / 32 := by
    change Cj 6 * (b : ℝ)^(-2 : ℤ) ≤ _
    rw [_root_.zpow_neg, _root_.zpow_ofNat]
    exact (mul_le_mul_of_nonneg_left (inv_anti₀ hBpos (le_self_pow₀ hB1 (by decide : (2 : ℕ) ≠ 0))) (hCj 6).le).trans
      (hFast (by dsimp [B0]; linarith only [hCj2, hCj 4, hCj 8]))
  have hb8fast : Cj 8 * (b : ℝ)^((4 : ℤ) - (8 : ℕ)) ≤ 1 / 32 := by
    change Cj 8 * (b : ℝ)^(-4 : ℤ) ≤ _
    rw [_root_.zpow_neg, _root_.zpow_ofNat]
    exact (mul_le_mul_of_nonneg_left (inv_anti₀ hBpos (le_self_pow₀ hB1 (by decide : (4 : ℕ) ≠ 0))) (hCj 8).le).trans
      (hFast (by dsimp [B0]; linarith only [hCj2, hCj 4, hCj 6]))
  have h6cond (xs : Fin 6 → TorusSite N) :
      |refAvgDeriv b (m + 1) N ν t' 6 Uᵣ xs| ≤ (1 / 32) * (K' * gm^2) * env ρ2 1 xs := by
    have hh := (hI6.2.2.2 xs).2.2
    change refAvgDeriv b (m + 1) N ν ((b : ℝ)^2 * t) 6 Uᵣ xs =
      contractJ b m N ν t (refAvgDeriv b m (b * N) ν t 6 R) xs at hh
    rw [← htEq, hR6eq] at hh
    rw [hh]
    have hbnd := ((hI0.2.1 6 (by decide) (K' * gm^2) (by positivity)).2 _ hrem.2.2.2.1) xs
    have hm : Cj 6 * (b : ℝ)^((4 : ℤ) - (6 : ℕ)) * (K' * gm^2) ≤ (1 / 32) * (K' * gm^2) :=
      mul_le_mul_of_nonneg_right hb6fast (by positivity)
    exact hbnd.trans (mul_le_mul_of_nonneg_right hm (stepCCont_env_nonneg xs))
  have h8cond (z : TorusField N) (xs : Fin 8 → TorusSite N) :
      |derivEntry 8 Uᵣ z xs| ≤ (1 / 32) * (K' * gm^2) * envGrowth ρ2 1 xs z := by
    rw [((hI8.2.2.2 xs).1 z).2]
    have hcont (xs : Fin 8 → TorusSite (b * N)) : Measurable (fun z => derivEntry 8 H z xs) :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 8 => TorusField (b * N)) ℝ
        (fun i => Pi.single (xs i) 1)).continuous.comp
        (hc.1.2.2.1.continuous_iteratedFDeriv le_rfl)).measurable
    simp_rw [hR8eq]
    have hbnd := ((hI0.2.1 8 (by decide) (K' * gm^2) (by positivity)).1
      (derivEntry 8 H) hcont hrem.2.2.2.2 z xs).2
    have hm : Cj 8 * (b : ℝ)^((4 : ℤ) - (8 : ℕ)) * (K' * gm^2) ≤ (1 / 32) * (K' * gm^2) :=
      mul_le_mul_of_nonneg_right hb8fast (by positivity)
    exact hbnd.trans (mul_le_mul_of_nonneg_right hm (sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (by simp) (exp_nonneg _)) (sum_nonneg fun _ _ => exp_nonneg _)))
  have h6move : Ch * K' * |ν' - ν| ≤ 1 := by
    have hh : Ch * K' * (2 * Ca + C0 * K') * gm ≤ 1 := hUs 5
    have h := mul_le_mul_of_nonneg_right hh hgm.le
    exact (mul_le_mul_of_nonneg_left hshift1 (by positivity : 0 ≤ Ch * K')).trans
      (by nlinarith only [h, hgm1])
  have h6final (xs : Fin 6 → TorusSite N) :
      |refAvgDeriv b (m + 1) N ν' t' 6 H' xs| ≤ (1 / 2) * (K' * gm^2) * env ρ' 1 xs := by
    have hWi := stepCCont_avg_bound xs hρ2 (show 0 ≤ Var * gm^2 by positivity)
      hCovNext hBdiag (hsW.of_le (by norm_num)) (hdW 6 (by decide) (by decide))
    have hEi := stepCCont_avg_bound xs hρ2 hEpos
      hCovNext hBdiag (hsE.of_le (by norm_num)) (hdE 6 (by decide) (by decide))
    have hUi := (hI6.2.2.2 xs).2.1
    simp only [← htEq] at hUi
    have hsum : refAvgDeriv b (m + 1) N ν t' 6 H' xs =
      refAvgDeriv b (m + 1) N ν t' 6 Uᵣ xs - 1 / 2 * refAvgDeriv b (m + 1) N ν t' 6 W xs +
        refAvgDeriv b (m + 1) N ν t' 6 E xs := by
      unfold refAvgDeriv
      simp_rw [hHigh 6 (by decide) (by decide)]
      have ha := integral_add (hUi.sub (hWi.1.const_mul (1/2))) hEi.1
      have hb := integral_sub hUi (hWi.1.const_mul (1/2))
      simp only [Pi.sub_apply] at ha hb
      rw [ha, hb, integral_const_mul]
    have hh := hNu.2.2.2.2 xs
    let uu := refAvgDeriv b (m + 1) N ν t' 6 Uᵣ xs
    let ww := refAvgDeriv b (m + 1) N ν t' 6 W xs
    let ee := refAvgDeriv b (m + 1) N ν t' 6 E xs
    have hWb : |ww| ≤ (Av * (Var * gm^2)) * env ρ2 1 xs := hWi.2
    have hEb : |ee| ≤ (Av * εE) * env ρ2 1 xs := hEi.2
    let en := env ρ2 (1 : TorusField N) xs
    have hen : 0 ≤ en := stepCCont_env_nonneg _
    have hWb' : |(1 / 2 : ℝ) * ww| ≤ ((Av * (Var / 2)) * gm^2) * en := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact (mul_le_mul_of_nonneg_left hWb (by norm_num)).trans_eq (by ring)
    have hEb' : |ee| ≤ (Av * Err * gm^2) * en :=
      hEb.trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hEsmall hAv).trans_eq (by ring)) hen)
    let L := refAvgDeriv b (m + 1) N ν' t' 6 H' xs
    have hm : |L - (uu - 1 / 2 * ww + ee)| ≤ gm^2 * en := by
      change |L - refAvgDeriv b (m + 1) N ν t' 6 H' xs| ≤ _ at hh
      rw [hsum] at hh
      refine hh.trans ?_
      calc
        _ = (Ch * K' * |ν' - ν|) * (gm^2 * en) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) h6move
    have hb : |L| ≤ ((1 / 32) * (K' * gm^2) + R6c * gm^2) * en := by
      have h := abs_sub_abs_le_abs_sub L (uu - 1 / 2 * ww + ee)
      have hs := (abs_add_le ..).trans (add_le_add ((abs_sub _ _).trans
        (add_le_add (h6cond xs) hWb')) hEb')
      calc
        _ ≤ gm^2 * en + |uu - 1 / 2 * ww + ee| := sub_le_iff_le_add.mp (h.trans hm)
        _ ≤ _ := (add_le_add le_rfl hs).trans_eq (by dsimp [R6c]; ring)
    have hsmall : R6c * gm^2 ≤ (K' / 32) * gm^2 :=
      mul_le_mul_of_nonneg_right hR6sm (sq_nonneg gm)
    have hscalar : (1 / 32) * (K' * gm^2) + R6c * gm^2 ≤ (1 / 2) * (K' * gm^2) := by
      nlinarith only [hsmall, show 0 ≤ K' * gm^2 by positivity]
    exact hb.trans ((mul_le_mul_of_nonneg_right hscalar hen).trans
      (mul_le_mul_of_nonneg_left
        (stepCCont_env_mono (r := ρ') (s := ρ2) xs (by dsimp [ρ2]; linarith only [hρ'.le]))
        (by positivity)))
  have h8final (z : TorusField N) (xs : Fin 8 → TorusSite N) :
      |derivEntry 8 H' z xs| ≤ (1 / 2) * (K' * gm^2) * envGrowth ρ' 1 xs z := by
    rw [hHigh 8 (by decide) (by decide)]
    have hw : |(1 / 2 : ℝ) * derivEntry 8 W z xs| ≤
        (1 / 2 : ℝ) * (Var * gm^2 * envGrowth ρ2 1 xs z) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_mul_of_nonneg_left (hdW 8 (by decide) (by decide) z xs) (by norm_num)
    have hh := (abs_add_le ..).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add (h8cond z xs) hw)) (hdE 8 (by decide) (by decide) z xs))
    refine hh.trans ?_
    have hen : 0 ≤ envGrowth ρ2 1 xs z := sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (by simp) (exp_nonneg _)) (sum_nonneg fun _ _ => exp_nonneg _)
    let en := envGrowth ρ2 (1 : TorusField N) xs z
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (stepCCont_envGrowth_mono (r := ρ') (s := ρ2) xs (by dsimp [ρ2]; linarith only [hρ'.le]) z) (by positivity))
    have h1 := mul_le_mul_of_nonneg_right hEsmall hen
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR8sm (sq_nonneg gm)) hen
    calc
      _ ≤ ((1 / 32) * (K' * gm^2) * en + (1 / 2) * (Var * gm^2 * en)) + (Err * gm^2) * en :=
        add_le_add le_rfl h1
      _ = ((1 / 32) * (K' * gm^2) + (Var / 2 + Err) * gm^2) * en := by ring
      _ ≤ _ := by
        change ((1 / 32) * (K' * gm^2) + (Ccum^3/2 + Ca * (1+A)) * gm^2) * en ≤ _
        nlinarith only [h2, mul_nonneg (show 0 ≤ K' * gm^2 by positivity) hen]
  exact RemainderLE.mono b (m + 1) N
    ⟨⟨hb, ho, hN, hθhalf, hc'⟩, h2final, h4final, h6final, h8final⟩ htargetSize

end

end Phi44.Proofs
