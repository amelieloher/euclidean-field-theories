module

public import Phi44.Proofs.S8a.StepC
public import Phi44.Statements.S8a.Interp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.S8a.StepKernels
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7b.AdmissibilityPreserved
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S8a.StepCCont.Bounds
import Phi44.Proofs.S8a.StepCCont.Expansion
import Phi44.Proofs.S8a.StepCCont.Mass
import Phi44.Proofs.S8a.StepCCont.Rows
import Phi44.Proofs.S8a.StepCCont.Symmetry
import Phi44.Proofs.S7.Ref.RealSymbol

/-! # The mass error and quadratic inputs in Theorem 8.10 -/

open Filter Topology MeasureTheory Finset Matrix Real
open scoped ContDiff

namespace Phi44.Proofs

section

variable (Dr : ℝ)
  (ρ' : ℝ)
  (Rrow : ℝ)
  (b : ℕ)
  [ib : NeZero b]
  (θ : ℝ)
  (hRows :
    ∀ (N : ℕ) [_inst : NeZero N] (F : Matrix (TorusSite N) (TorusSite N) ℝ) (ε : ℝ),
      0 ≤ ε →
        (∀ (x y : TorusSite N), |F x y| ≤ ε * env (2 * ρ') 1 ![x, y]) →
          ∀ (x : TorusSite N), ∑ y, rexp (ρ' * torusDist x y) * |F x y| ≤ Rrow * ε)
  (m N : ℕ) [iN : NeZero N] (t t' : ℝ) (H : TorusField (b * N) → ℝ)
include Dr ρ' Rrow b ib θ hRows m N iN t t' H

variable (hρ' : 0 < ρ')
  (hb : 3 ≤ b)
  (ho : Odd b)
  (C0 : ℝ)
  (hC0 : C0 > 0)
  (Cs : ℝ)
  (hCs : Cs > 0)
  (hθ : 0 < θ)
  (hθhalf : θ ≤ 1 / 2)
  (Ch : ℝ)
  (hCh : Ch > 0)
  (Ccum : ℝ)
  (hCcum : Ccum > 0)
  (A : ℝ)
  (hA : 1 ≤ A)
  (Ca : ℝ)
  (hCa : Ca > 0)
  (Cca : ℝ)
  (hCca : Cca > 0)
  (K' : ℝ)
  (hpK' : 0 < K')
  (ν r gm a : ℝ)
  (ha : 0 ≤ a)
  (hag : a ≤ A * gm)
  (hB1 : 1 ≤ (b : ℝ))
  (htEq : t' = (b : ℝ) ^ 2 * t)
  (hc :
    IsCoords b m (b * N)
      θ (t) H ν r gm)
  (hgm : 0 < gm)
  (hr : |r| ≤ K' * gm ^ 2 + a)
  (hν : ν ∈ Set.Icc (1 / 2) 2)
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
  (hsW :
  let μ₀ : TorusField N → Measure (TorusField (b * N)) := fun z => conditionalLaw b (refQuad b m (b * N) ν t) z;
  let V₄ := quarticPart b m (b * N) ν t gm;
  let W : TorusField N → ℝ := fun z => jointCumulant (μ₀ z) ![V₄, V₄];
  ContDiff ℝ 8 W)
  (hDV2 :
  let V₂ := fun z => ν * r * massQuad b m (b * N) ν t z;
  ∀ k ∈ ({1, 2} : Finset ℕ), DerivBound ρ' k V₂ (Ccum * |r|))
  (hDV :
  let V := stepV b m (b * N) ν t H;
  ∀ k ∈ ({1, 2} : Finset ℕ), DerivBound ρ' k V (Cca * gm))
  (hMassW :
  let μ₀ : TorusField N → Measure (TorusField (b * N)) := fun z => conditionalLaw b (refQuad b m (b * N) ν t) z;
  let V₂ := fun z => ν * r * massQuad b m (b * N) ν t z;
  ∃ c : ℝ, ∀ z, ∫ φ, V₂ φ ∂μ₀ z =
       1 / 2 * (b : ℝ)^2 * ν * r * (z ⬝ᵥ (refInvDerivT b (m + 1) N ν ((b : ℝ)^2 * t) *ᵥ z)) + c)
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
  (hSrow :
  let ρ2 := 2 * ρ';
  ∀ x y, |stepS b m N ν t x y| ≤ Cs * env ρ2 1 ![x, y])
  (hBdiag : ∀ x, refCov b (m + 1) N ν t' x x ≤ Dr)
  (hCovNext : (refCov b (m + 1) N ν t').PosDef)
  (hTbSym : (refInvDerivT b m (b * N) ν t).IsSymm)
  (hTcSym : (refInvDerivT b (m + 1) N ν t').IsSymm)
  (hTfC : matrixTotal (refCov b m (b * N) ν t)⁻¹ = t * (1 + t * tau b m)⁻¹)
  (hTfT : matrixTotal (refInvDerivT b m (b * N) ν t) = ((1 + t * tau b m)⁻¹)^2)
  (hCtot : ∀ p ∈ Set.Icc (1 / 2 : ℝ) 2,
      matrixTotal (refCov b (m + 1) N p t')⁻¹ = t' * (1 + t' * tau b (m + 1))⁻¹)
  (hTtot : ∀ p ∈ Set.Icc (1 / 2 : ℝ) 2,
      matrixTotal (refInvDerivT b (m + 1) N p t') = ((1 + t' * tau b (m + 1))⁻¹)^2)
  (hMassSmall : (1 + A) * (2 * Ca + C0 * K') * gm ≤ 1)
  (hgm1 : gm ≤ 1)
  (hKgm : K' * gm ≤ 1)
  (ν' r' g' : ℝ)
  (hc' :
    IsCoords b (m + 1) (N) θ (t')
      (rgStep b (N) H) ν' r' g')
  (hν' : ν' ∈ Set.Icc (1 / 2) 2)
  (hShiftBound : |ν' - ν| ≤ Ca * (gm^2 + K' * gm^3) + C0 * K' * t^2 * gm^2)
  (hMeanMove : ∀ x y, |refAvgHessian b (m + 1) N ν' t' (rgStep b N H) x y -
    refAvgHessian b (m + 1) N ν t' (rgStep b N H) x y| ≤
      Ch * gm * |ν' - ν| * env (2 * ρ') 1 ![x, y])

include hρ' hb ho C0 hC0 Cs hCs hθ hθhalf Ch hCh Ccum hCcum A hA Ca hCa Cca hCca K' hpK' ν r gm a ha hag hB1 htEq hc hgm hr hν htpos htm ht' hsE hdE hInterp hsW hDV2 hDV hMassW hiVar hVarW hCovFine hCovCoarse hSrow hBdiag hCovNext hTbSym hTcSym hTfC hTfT hCtot hTtot hMassSmall hgm1 hKgm ν' r' g' hc' hν' hShiftBound hMeanMove

public theorem stepCCont_mass_data :
    let ρ2 := 2 * ρ'
    let V := stepV b m (b * N) ν t H
    let V₄ := quarticPart b m (b * N) ν t gm
    let μ₀ := fun z : TorusField N => conditionalLaw b (refQuad b m (b * N) ν t) z
    let E := fun z : TorusField N => rgStep b N H z - refQuad b (m + 1) N ν ((b : ℝ)^2 * t) z -
      (∫ φ, V φ ∂μ₀ z) + 1 / 2 * jointCumulant (μ₀ z) ![V₄, V₄]
    let Av := 2 * exp (Dr / 2) * convexExpMass ρ2
    let Err := Ca * (1 + A)
    let Move := Ch * (2 * Ca + C0)
    let Mc := 18 * (96 * Rrow * Cs + Rrow * Av * Err + Rrow * Move) + 2 * (b : ℝ)^2
    let J := refJ b m N ν t
    let EA := refAvgHessian b (m + 1) N ν t' E
    let MoveH := refAvgHessian b (m + 1) N ν' t' (rgStep b N H) -
      refAvgHessian b (m + 1) N ν t' (rgStep b N H)
    |r' - (b : ℝ)^2 * r| ≤ Mc * gm^2 ∧
    coordB b (m + 1) N t' (rgStep b N H) ν =
      (((b : ℝ)^2 * ν * r) • refInvDerivT b (m + 1) N ν t') +
        Jᵀ * coordF2 b m (b * N) t H ν r * J -
        (6 * (ν^4 * gm^2)) • stepS b m N ν t + EA ∧
    (∀ x y, |EA x y| ≤ (Av * Err * gm^2) * env ρ2 1 ![x, y]) ∧
    (∀ x y, |MoveH x y| ≤ (Move * gm^2) * env ρ2 1 ![x, y]) ∧
    |ν' - ν| ≤ (2 * Ca + C0 * K' * θ^2) * gm^2 ∧
    |ν' - ν| ≤ (2 * Ca + C0 * K') * gm^2 ∧
    matrixTotal (refInvDerivT b m (b * N) ν t) ≠ 0 ∧
    0 ≤ matrixTotal (refCov b m (b * N) ν t)⁻¹ ∧
    Ca * (K' * gm^3 + a * gm) ≤ Err * gm^2 ∧
    |r| ≤ (1 + A) * gm := by
  let Av := 2 * exp (Dr / 2) * convexExpMass (2 * ρ')
  let Z := 2 * Ca + C0
  let Err := Ca * (1 + A)
  let Move := Ch * Z
  let Mc := 18 * (96 * Rrow * Cs + Rrow * Av * Err + Rrow * Move) + 2 * (b : ℝ)^2
  let H' := rgStep b N H
  let ρ2 := 2 * ρ'
  let μ₀ : TorusField N → Measure (TorusField (b * N)) := fun z => conditionalLaw b (refQuad b m (b * N) ν t) z
  let V := stepV b m (b * N) ν t H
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
  have hE2 : DerivBound ρ' 2 E εE := fun z xs =>
    (hdE 2 (by decide) (by decide) z xs).trans
      (mul_le_mul_of_nonneg_left (stepCCont_envGrowth_mono (r := ρ') (s := ρ2) xs (by dsimp [ρ2]; linarith only [hρ'.le]) z) hEpos)
  have hBold : coordB b (m + 1) N ((b : ℝ)^2 * t) H' ν =
      (((b : ℝ)^2 * ν * r) • refInvDerivT b (m + 1) N ν ((b : ℝ)^2 * t)) +
        (refJ b m N ν t)ᵀ * coordF2 b m (b * N) t H ν r * refJ b m N ν t -
        (6 * (ν^4 * gm^2)) • stepS b m N ν t +
        refAvgHessian b (m + 1) N ν ((b : ℝ)^2 * t) E :=
    stepCCont_B_original (N := N) (R := ρ') (D := εE)
    hρ' hc hCovFine hCovCoarse
    (htEq ▸ hBdiag) hTbSym (htEq ▸ hTcSym)
    (fun k hk hk2 => ⟨Cca * gm, by positivity, hDV k (by simp; omega)⟩)
    (fun k hk hk2 => ⟨Ccum * |r|, by positivity, hDV2 k (by simp; omega)⟩)
    (fun F hF =>
      let h := hInterp 2 F hF
      ⟨h.2.1, fun xs => (h.2.2.2 xs).2⟩)
    hMassW (hsW.of_le (by norm_num)) hiVar
    hVarW (hsE.of_le (by norm_num)) hE2
  have hBoriginal : coordB b (m + 1) N t' H' ν =
      (((b : ℝ)^2 * ν * r) • refInvDerivT b (m + 1) N ν t') +
        (refJ b m N ν t)ᵀ * coordF2 b m (b * N) t H ν r * refJ b m N ν t -
        (6 * (ν^4 * gm^2)) • stepS b m N ν t + refAvgHessian b (m + 1) N ν t' E := by
    rw [htEq]
    exact hBold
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
  have hTmove : matrixTotal T' = matrixTotal T := (hTtot ν' hν').trans (hTtot ν hν).symm
  have hCmove : matrixTotal (refCov b (m + 1) N ν' t')⁻¹ =
      matrixTotal (refCov b (m + 1) N ν t')⁻¹ :=
    (hCtot ν' hν').trans (hCtot ν hν).symm
  have hTfine : matrixTotal TF ≠ 0 := by
    change matrixTotal (refInvDerivT b m (b * N) ν t) ≠ 0
    rw [hTfT]
    have hn := (tau_mem_Icc hb m).1
    positivity
  have hCfine : 0 ≤ matrixTotal (refCov b m (b * N) ν t)⁻¹ := by
    rw [hTfC]
    have hn := (tau_mem_Icc hb m).1
    positivity
  have hEsmall : εE ≤ Err * gm^2 := by
    dsimp [εE, Err]
    have hg3 := mul_le_mul_of_nonneg_right hKgm (sq_nonneg gm)
    have ha2 := mul_le_mul_of_nonneg_right hag hgm.le
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hCa.le
    nlinarith only [hg3, ha2]
  have εErow (x y : TorusSite N) : |EA x y| ≤ (Av * Err * gm^2) * env ρ2 1 ![x, y] := by
    have h := (stepCCont_avg_bound ![x, y] (show 0 < ρ2 by dsimp [ρ2]; positivity) hEpos
      hCovNext hBdiag (hsE.of_le (by norm_num)) (hdE 2 (by decide) (by decide))).2
    have hh : Av * εE ≤ Av * Err * gm^2 := by
      rw [mul_assoc Av Err]
      exact mul_le_mul_of_nonneg_left hEsmall hAv
    exact h.trans (mul_le_mul_of_nonneg_right hh (stepCCont_env_nonneg ![x, y]))
  have hMt : t ≤ θ := htm.trans (div_le_self hθ.le (one_le_pow₀ hB1))
  have hθ1 : θ ≤ 1 := hθhalf.trans (by norm_num)
  have ht2 : t^2 ≤ θ^2 := pow_le_pow_left₀ htpos.le hMt _
  have hshift : |ν' - ν| ≤ (2 * Ca + C0 * K' * θ^2) * gm^2 := by
    refine hShiftBound.trans ?_
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKgm (sq_nonneg gm)) hCa.le
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht2 (mul_nonneg hC0.le hpK'.le))
      (sq_nonneg gm)
    nlinarith only [h1, h2]
  have hshift1 : |ν' - ν| ≤ (2 * Ca + C0 * K') * gm^2 := by
    refine hshift.trans (mul_le_mul_of_nonneg_right (add_le_add_right ?_ _) (sq_nonneg gm))
    have ht := pow_le_pow_left₀ hθ.le hθ1 2
    nlinarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg hC0.le hpK'.le)]
  have hshiftm : gm * |ν' - ν| ≤ Z * gm^2 := by
    have h1 := mul_le_mul_of_nonneg_right hshift1 hgm.le
    have h2 := mul_le_mul_of_nonneg_right hgm1 (show 0 ≤ 2 * Ca * gm^2 by positivity)
    have h3 := mul_le_mul_of_nonneg_right hKgm (show 0 ≤ C0 * gm^2 by positivity)
    dsimp [Z]
    nlinarith only [h1, h2, h3]
  have hMrow (x y : TorusSite N) : |MoveH x y| ≤ (Move * gm^2) * env ρ2 1 ![x, y] := by
    refine (hMeanMove x y).trans ?_
    apply mul_le_mul_of_nonneg_right _ (stepCCont_env_nonneg ![x, y])
    rw [mul_assoc, show Move * gm^2 = Ch * (Z * gm^2) by dsimp [Move]; ring]
    exact mul_le_mul_of_nonneg_left hshiftm hCh.le
  have hMtotal := (stepCCont_total_le_weighted_row ρ' hρ'.le MoveH 0).trans
    (hRows N MoveH (Move * gm^2) (by dsimp [Move, Z]; positivity) hMrow 0)
  have hEtotal := (stepCCont_total_le_weighted_row ρ' hρ'.le EA 0).trans
    (hRows N EA (Av * Err * gm^2) (by
      have := convexExpMass_pos (show 0 < 2 * ρ' by positivity)
      dsimp [Av, Err]; positivity) εErow 0)
  have hStotal := (stepCCont_total_le_weighted_row ρ' hρ'.le S 0).trans (hRows N S Cs hCs.le hSrow 0)
  have hrf : |r| ≤ (1 + A) * gm := by
    have hh := mul_le_mul_of_nonneg_right hKgm hgm.le
    nlinarith only [hr, hh, hag]
  have hMassProd : |ν' - ν| * |r| ≤ gm^2 := by
    have hh := mul_le_mul_of_nonneg_right hMassSmall (sq_nonneg gm)
    exact (mul_le_mul hshift1 hrf (abs_nonneg _) (by positivity)).trans (by nlinarith only [hh])
  have hmStep : |r' - (b : ℝ)^2 * r| ≤
      18 * (96 * (Rrow * Cs) * gm^2 + Rrow * (Av * Err * gm^2) + Rrow * (Move * gm^2)) +
        2 * (b : ℝ)^2 * (|ν' - ν| * |r|) :=
    stepCCont_mass_step (m := m) (N := N) (t := t) (t' := t') (ν := ν) (ν' := ν')
      (r := r) (r' := r') (g := gm) (g' := g') (H := H) (E := E)
      (Cs := Rrow * Cs) (Ce := Rrow * (Av * Err * gm^2)) (Cm := Rrow * (Move * gm^2))
      hb ho hc hCovFine hCfine hTfine ht' hc' hCmove hTmove (hTtot ν' hν') hBoriginal hStotal hEtotal hMtotal
  have hmassBound : |r' - (b : ℝ)^2 * r| ≤ Mc * gm^2 := by
    refine hmStep.trans ?_
    dsimp [Mc]
    nlinarith only [mul_le_mul_of_nonneg_left hMassProd (show 0 ≤ 2 * (b : ℝ)^2 by positivity)]
  exact ⟨hmassBound, hBoriginal, εErow, hMrow, hshift, hshift1, hTfine, hCfine, hEsmall, hrf⟩


end

end Phi44.Proofs
