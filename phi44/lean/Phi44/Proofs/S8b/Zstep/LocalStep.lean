module

public import Phi44.Statements.S8a.Interp
public import Phi44.Defs.S8b.BareDerivative
import Mathlib.Tactic.ClearExcept
import Phi44.Proofs.S8b.Zstep.AverageBounds
import Phi44.Proofs.S8b.Zstep.DifferentiatedInterpolation
import Phi44.Proofs.S8b.Zstep.ErrorAverages
import Phi44.Proofs.S8b.Zstep.ErrorCoefficients
import Phi44.Proofs.S8b.Zstep.FineSymmetry
import Phi44.Proofs.S8b.Zstep.HessianExpansion
import Phi44.Proofs.S8b.Zstep.InterpolationJets
import Phi44.Proofs.S8b.Zstep.JetAlgebra
import Phi44.Proofs.S8b.Zstep.MoveAndProject
import Phi44.Proofs.S8b.Zstep.Projection
import Phi44.Proofs.S8b.Zstep.Remainder
import Phi44.Proofs.S8b.Zstep.ScalarBudget
import Phi44.Proofs.S8b.Zstep.SplitGrowth

/-! # The pointwise differentiated step (paper lines 2221–2245) -/

open MeasureTheory
open scoped ContDiff Interval Matrix

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N] {m : ℕ}

private theorem zstep_scaled_jet {q ρ L : ℝ} {D : TorusField N → ℝ} (hq : 0 < q)
    (hD : ContDiff ℝ 3 D) (h : DerivBound ρ 3 (fun φ => q * D φ) L) :
    DerivBound ρ 3 D (L / q) := by
  have hh := zstep_jet_mul (contDiff_const.mul hD) h q⁻¹
  rw [abs_of_pos (inv_pos.mpr hq)] at hh
  have he : (fun φ => q⁻¹ * (q * D φ)) = D := funext fun _ => inv_mul_cancel_left₀ hq.ne' _
  rwa [he, ← div_eq_inv_mul] at hh

/-- The conditional arrays needed at one window point. The Gaussian
projection is already identified with matrix multiplication, and the third
field derivative is already bounded by the order-three contraction. -/
public structure ZstepGaussianTransport (b N : ℕ) [NeZero b] [NeZero N] (m : ℕ)
    (d t t' ρ C₃ : ℝ) (μ₀ : TorusField N → Measure (TorusField (b * N))) : Prop where
  obs : ∀ (F : TorusField (b * N) → ℝ) (ε : ℝ), 0 ≤ ε →
    HasExpGrowthDerivsThrough 3 F → DerivBound ρ 3 F ε →
    let F₀ (φ : TorusField N) := ∫ ψ, F ψ ∂μ₀ φ
    let J := refJ b m N d t
    let A := refAvgHessian b m (b * N) d t F
    ContDiff ℝ 3 F₀ ∧ DerivBound (2 * ρ) 3 F₀ (C₃ * b * ε) ∧
      ∀ i j, Integrable (fun φ => hessian F₀ φ i j) (refLaw b (m + 1) N d t') ∧
        refAvgHessian b (m + 1) N d t' F₀ i j = (Jᵀ * A * J) i j

/-- Applying the differentiated interpolation, transporting both Hessians,
and projecting onto the fitted mass direction gives the two pointwise
estimates. The row estimate uses only (K'g le 1) and (|d'-d|le g). -/
public theorem zstep_local_point
    {ρ d d' t t' x a r K' A C C_A C₂ C₃ V K Wₜ Dν β : ℝ}
    {D : TorusField (b * N) → ℝ} {D' : TorusField N → ℝ}
    {V₄ P : TorusField (b * N) → ℝ}
    {μ : ℝ → TorusField N → Measure (TorusField (b * N))}
    (hρ : 0 < ρ) (hx : 0 < x) (hx₁ : x ≤ 1) (ha : 0 ≤ a) (haA : a ≤ A * x) (hA : 0 ≤ A)
    (hK' : 1 ≤ K') (hxK : K' * x ≤ 1) (hr : |r| ≤ K' * x ^ 2 + a)
    (hC : 0 ≤ C) (hCA : 0 ≤ C_A) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hV : 0 ≤ V) (hK : 0 ≤ K) (hWₜ : 0 ≤ Wₜ) (hδ : |d' - d| ≤ x) (hδ₂ : |d' - d| ≤ Dν * x ^ 2)
    (hEven : ∀ φ, D (-φ) = D φ) (hTr : ∀ a φ, D (fun y => φ (y + a)) = D φ)
    (hVfine : ∀ y, refCov b m (b * N) d t y y ≤ V)
    (hVold : ∀ y, refCov b (m + 1) N d t' y y ≤ V)
    (hVnew : ∀ y, refCov b (m + 1) N d' t' y y ≤ V)
    {e₀ e₁ : ℝ} (hOld : DerivRemainderLE b (m + 1) N ρ d t' D' e₀)
    (hNew : DerivRemainderLE b (m + 1) N ρ d' t' D' e₁)
    (hTnew : 1 / 9 ≤ matrixTotal (refInvDerivT b (m + 1) N d' t'))
    (hTrow : ∀ i, ∑ j, Real.exp (ρ * torusDist i j) * |refInvDerivT b (m + 1) N d' t' i j| ≤ Wₜ)
    (hTmove : ∀ i j, |refInvDerivT b (m + 1) N d t' i j - refInvDerivT b (m + 1) N d' t' i j| ≤
      K * |d' - d| * env (2 * ρ) 1 ![i, j])
    (hP : ContDiff ℝ 2 P) (hV₄ : ContDiff ℝ 2 V₄)
    (hQ : ContDiff ℝ 2 (massQuad b m (b * N) d t))
    (hQj : ∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j (massQuad b m (b * N) d t) C)
    (hV₄j : ∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j V₄ (C * x))
    (hPj : ∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j P (C_A * x))
    (hRj : ∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j (fun φ => P φ - V₄ φ) (C * (|r| + K' * x ^ 2)))
    (hMeanD : ∀ φ, (b : ℝ) ^ 2 * D' φ = ∫ ψ, D ψ ∂μ 1 φ)
    (hMeanQ : ∃ c : ℝ, ∀ φ, (∫ ψ, massQuad b m (b * N) d t ψ ∂μ 0 φ) =
      1 / 2 * (b : ℝ) ^ 2 * (φ ⬝ᵥ (refInvDerivT b (m + 1) N d t' *ᵥ φ)) + c)
    (hInterp : HasExpGrowthDerivsThrough 0 D → ∀ φ,
      IntervalIntegrable (fun u => (1 - u) * jointCumulant (μ u φ) ![D, P, P]) volume 0 1 ∧
      ∫ ψ, D ψ ∂μ 1 φ = (∫ ψ, D ψ ∂μ 0 φ) - jointCumulant (μ 0 φ) ![D, P] +
        ∫ u in (0 : ℝ)..1, (1 - u) * jointCumulant (μ u φ) ![D, P, P])
    (hPair : ∀ (X Y : TorusField (b * N) → ℝ) (L₁ L₂ : ℝ),
      ContDiff ℝ 2 X → ContDiff ℝ 2 Y →
      (∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j X L₁) →
      (∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j Y L₂) →
      (∀ φ, HasJointMoments (μ 0 φ) ![X, Y]) ∧ ContDiff ℝ 3 (fun φ => jointCumulant (μ 0 φ) ![X, Y]) ∧
        ∀ j, 1 ≤ j → j ≤ 3 → DerivBound (2 * ρ) j (fun φ => jointCumulant (μ 0 φ) ![X, Y]) (C * (L₁ * L₂)))
    (hTriple : ∀ (X Y Z : TorusField (b * N) → ℝ) (L₁ L₂ L₃ : ℝ),
      ContDiff ℝ 2 X → ContDiff ℝ 2 Y → ContDiff ℝ 2 Z →
      (∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j X L₁) →
      (∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j Y L₂) →
      (∀ j ∈ ({1, 2} : Finset ℕ), DerivBound ρ j Z L₃) →
      ∀ u ∈ Set.Icc (0 : ℝ) 1, ContDiff ℝ 3 (fun φ => jointCumulant (μ u φ) ![X, Y, Z]) ∧
        ∀ j, 1 ≤ j → j ≤ 3 →
          DerivBound (2 * ρ) j (fun φ => jointCumulant (μ u φ) ![X, Y, Z]) (C * (L₁ * L₂ * L₃)))
    (hGaussian : ZstepGaussianTransport b N m d t t' ρ C₃ (μ 0))
    (hContract : ∀ ε (F : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ),
      MatrixTranslationInvariant F → matrixTotal F = 0 →
      (∀ i, ∑ j, Real.exp (ρ * torusDist i j) * |F i j| ≤ ε) →
      ∀ i, ∑ j, Real.exp (ρ * torusDist i j) * |((refJ b m N d t)ᵀ * F * refJ b m N d t) i j| ≤ C₂ * b * ε)
    (hConst : ∃ c : ℝ, refJ b m N d t *ᵥ (fun _ => 1) = fun _ => c)
    (hWick : let Cov (φ : TorusField N) := jointCumulant (μ 0 φ) ![massQuad b m (b * N) d t, V₄]
      (∀ i j, Integrable (fun φ => hessian Cov φ i j) (refLaw b (m + 1) N d t')) ∧
        matrixTotal (refAvgHessian b (m + 1) N d t' Cov) =
          (b : ℝ) ^ 2 * x * β / 3 * matrixTotal (refInvDerivT b (m + 1) N d' t'))
    {ε : ℝ} (hε : DerivRemainderLE b m (b * N) ρ d t D ε) :
    let W := (2 * (1 - Real.exp (-(ρ / 2)))⁻¹) ^ 4
    let W₂ := (2 * (1 - Real.exp (-ρ))⁻¹) ^ 4
    let WF := 1 + 2 * W * (1 + W * (2 * Real.exp (V / 2)))
    let LF := 1 + WF + 2 * W * WF
    let CE := C * (C * C_A ^ 2 + 2 * C ^ 2 + LF * (C_A ^ 2 + C_A))
    let CF := C ^ 3
    let AG := 2 * Real.exp (V / 2) * W₂
    let EC := (1 + AG) * CE
    let FC := (1 + AG) * CF
    let MM := (4 * V + 2 * Real.exp (2 * V)) * W₂ ^ 2
    let DZ := FC + EC * (1 + A)
    let YE := EC + (C₃ + EC) * MM
    let YZ := EC * (1 + A) + DZ * MM + K
    let CS := 1 + EC + DZ + (YE + YZ + FC) * (W ^ 2 * (1 + 9 * Wₜ))
    let CR := 9 * W ^ 2 * (YE + EC * (K' + 1) + (DZ * MM + K) * Dν)
    let z := zCirc b m (b * N) d t D
    DerivRemainderLE b (m + 1) N ρ d' t' D' ((max C₂ C₃ / b + CS * x) * ε + CS * x * |z|) ∧
      |zCirc b (m + 1) N d' t' D' - z * (1 - β * x / 3)| ≤ CR * ((x ^ 2 + a) * |z| + x * ε) := by
  intro W W₂ WF LF CE CF AG EC FC MM DZ YE YZ CS CR z
  let Q := massQuad b m (b * N) d t
  let F (φ : TorusField (b * N)) := D φ - z * Q φ
  let EQ (φ : TorusField N) := ∫ ψ, Q ψ ∂μ 0 φ
  let EF (φ : TorusField N) := ∫ ψ, F ψ ∂μ 0 φ
  let Cov (φ : TorusField N) := jointCumulant (μ 0 φ) ![Q, V₄]
  let q : ℝ := (b : ℝ) ^ 2
  let Err (φ : TorusField N) := q * D' φ - (z * EQ φ + EF φ - z * Cov φ)
  let U := CE * ((K' * x ^ 2 + a) * |z| + x * ε)
  have he := zstep_remainder_nonneg hε
  obtain ⟨hLF, hDg, hFg, hFj, hDj, hFtotal, hFrow, hF₃⟩ :=
    zstep_split_growth hρ hε hEven hVfine hC hQ hQj
  obtain ⟨hEF, hEF₃, hEF₂⟩ := hGaussian.obs F ε he hFg hF₃
  have hd : 0 < d := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hOld.1.1
  obtain ⟨hEQ, hEQ₃, hEQ₂⟩ := zstep_quadratic_image hd hOld.2.1 hMeanQ
  have hD₂ : ContDiff ℝ 2 D := (hε.contDiff b m _).of_le (by norm_num)
  have hD₃ := hNew.contDiff b (m + 1) N
  have heq : ∀ φ, D φ = z * Q φ + F φ := fun _ => (add_sub_cancel _ _).symm
  obtain ⟨hCov, hErr, hjets⟩ := zstep_differentiated_interpolation hD₂ hQ (hFg.1.of_le (by norm_num))
    hV₄ hP heq hD₃ hMeanD hEQ hEF (fun φ => (hInterp hDg φ).1) (fun φ => (hInterp hDg φ).2)
    hDj hQj hFj hV₄j hPj hRj hC (show 0 ≤ |z| * C + LF * ε by positivity)
    (show 0 ≤ C_A * x by positivity) hPair hTriple
  have hjerr (j : ℕ) (hj : 1 ≤ j) (hj₃ : j ≤ 3) : DerivBound (2 * ρ) j Err U := by
    refine zstep_jet_mono (hjets j hj hj₃).2 ?_
    exact zstep_interpolation_coefficient hx.le hx₁ hK' ha hr he (abs_nonneg z) hC hLF.le hCA
  have hjcov (j : ℕ) (hj : 1 ≤ j) (hj₃ : j ≤ 3) : DerivBound (2 * ρ) j Cov (CF * x) := by
    convert (hjets j hj hj₃).1 using 1
    unfold CF
    ring
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos b)
  have hq : 0 < q := pow_pos hb₀ _
  have hq₁ : 1 ≤ q := one_le_pow₀ hb₁
  let D₃ := (C₃ * b * ε + |z| * (CF * x) + U) / q
  have hjet₃ : DerivBound (2 * ρ) 3 D' D₃ := zstep_scaled_jet hq hD₃
    (zstep_interpolation_third_bound (contDiff_const.mul hD₃) hEQ hEF hCov hEQ₃ hEF₃
      (hjcov _ (by norm_num) le_rfl) (hjerr _ (by norm_num) le_rfl))
  let J := refJ b m N d t
  let A₂ := refAvgHessian b m (b * N) d t F
  let A₂' := Jᵀ * A₂ * J
  have hFtr (a : TorusSite (b * N)) (φ : TorusField (b * N)) : F (fun y => φ (y + a)) = F φ := by
    dsimp only [F, Q]
    rw [hTr a φ, zstep_massQuad_translation hε.2.2.1 a φ]
  have hA₂ : MatrixTranslationInvariant A₂ :=
    zstep_avg_hessian_translation (hFg.1.of_le (by norm_num)) hFtr hε.2.2.1
  obtain ⟨c, hc⟩ := hConst
  have hJ0 : matrixTotal A₂' = 0 := zstep_contracted_total_zero hA₂ hFtotal hc
  have hCovC := hOld.2.2.1
  have hfE := zstep_hessian_integrable hCovC hVold (hErr.of_le (by norm_num)) (hjerr _ (by norm_num) (by norm_num))
  have hAvg (i j : TorusSite N) :
      q * refAvgHessian b (m + 1) N d t' D' i j =
        z * q * refInvDerivT b (m + 1) N d t' i j + A₂' i j -
          z * refAvgHessian b (m + 1) N d t' Cov i j + refAvgHessian b (m + 1) N d t' Err i j := by
    have hh := zstep_avg_interpolation_hessian (hEQ.of_le (by norm_num)) (hEF.of_le (by norm_num))
      (hCov.of_le (by norm_num)) (hErr.of_le (by norm_num)) hEQ₂
      (fun i j => (hEF₂ i j).1) hWick.1 hfE
      (funext fun _ => (add_sub_cancel _ _).symm) (hD₃.of_le (by norm_num)) i j
    rw [(hEF₂ i j).2] at hh
    exact hh
  have hCE : 0 ≤ CE := by dsimp only [CE]; positivity
  have hCF : 0 ≤ CF := pow_nonneg hC _
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hAG : 0 ≤ AG := by dsimp only [AG, W₂]; positivity
  clear_value CE CF
  have hS (i j : TorusSite N) : |refAvgHessian b (m + 1) N d t' Cov i j| ≤
      CF * x * AG * env (2 * ρ) 1 ![i, j] := by
    have hh := zstep_avg_hessian_bound (show 0 < 2 * ρ by positivity) (show 0 ≤ CF * x by positivity)
      hCovC hVold (hjcov _ (by norm_num) (by norm_num)) hWick.1 i j
    rwa [show -(2 * ρ / 2) = -ρ by ring] at hh
  have hE (i j : TorusSite N) : |refAvgHessian b (m + 1) N d t' Err i j| ≤
      U * AG * env (2 * ρ) 1 ![i, j] := by
    have hh := zstep_avg_hessian_bound (show 0 < 2 * ρ by positivity) hU
      hCovC hVold (hjerr _ (by norm_num) (by norm_num)) hfE i j
    rwa [show -(2 * ρ / 2) = -ρ by ring] at hh
  have hm := zstep_move_and_project hρ hq (show 0 ≤ CF * x * AG by positivity) (mul_nonneg hU hAG)
    hV (show 0 ≤ D₃ by dsimp only [D₃]; positivity) hVold hVnew hjet₃ hOld.1 hOld.2.2.2.2.2.1
    hNew hTnew hJ0 hWick.2 hAvg (hContract ε A₂ hA₂ hFtotal hFrow) hTrow hS hE hK hTmove
  clear * - ρ b N m d d' t t' x a K' A C C_A C₂ C₃ V K Wₜ Dν β D D' ε
    hρ hx hx₁ ha haA hA hK' hxK he hδ hδ₂ hK hV hWₜ hC₂ hC₃ hCE hCF hU hAG
    hb₀ hb₁ hq hq₁ z q U D₃ W W₂ WF LF CE CF AG EC FC MM hm
  clear_value AG
  have hEC : 0 ≤ EC := mul_nonneg (add_nonneg zero_le_one hAG) hCE
  have hFC : 0 ≤ FC := mul_nonneg (add_nonneg zero_le_one hAG) hCF
  have hMM : 0 ≤ MM := by dsimp only [MM, W₂]; positivity
  have hdv (y : ℝ) (hy : 0 ≤ y) : y / q ≤ y := div_le_self hy hq₁
  have hG : 0 ≤ ((K' * x ^ 2 + a) * |z| + x * ε) := by positivity
  have hU' : U * AG / q ≤ EC * ((K' * x ^ 2 + a) * |z| + x * ε) := by
    refine (hdv _ (by positivity)).trans ?_
    dsimp only [EC, U]
    nlinarith only [mul_nonneg hCE hG]
  have hV' : |z| * (CF * x * AG) / q ≤ FC * x * |z| := by
    refine (hdv _ (by positivity)).trans ?_
    dsimp only [FC]
    nlinarith only [mul_nonneg (mul_nonneg hCF hx.le) (abs_nonneg z)]
  have hratio (a e : ℝ) : a * (b : ℝ) * e / q = a / b * e := by
    dsimp only [q]
    field_simp [hb₀.ne']
  have hD' : D₃ ≤ C₃ / b * ε + FC * x * |z| + EC * ((K' * x ^ 2 + a) * |z| + x * ε) := by
    dsimp only [D₃]
    rw [add_div, add_div, hratio]
    have hh := hdv (|z| * (CF * x)) (by positivity)
    have hu := hdv U hU
    dsimp only [U, EC, FC] at *
    nlinarith only [hh, hu, mul_nonneg (mul_nonneg hAG hCF) (mul_nonneg hx.le (abs_nonneg z)),
      mul_nonneg (mul_nonneg hAG hCE) hG]
  have hB := zstep_scalar_budget hx hx₁ ha haA hA hK' hxK (abs_nonneg z) he (abs_nonneg _) hδ hδ₂
    hb₁ hMM hK (sq_nonneg W) hWₜ hC₂ hC₃ hEC hFC hU' hD' (hratio C₂ ε).le hV'
  exact ⟨DerivRemainderLE.mono b (m + 1) N hm.2 hB.1, hm.1.trans hB.2⟩

end Phi44.Proofs
