module

public import Phi44.Proofs.S8b.Fixed.FitEvaluation
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7.ReferenceAlias
import Phi44.Proofs.S8b.Fixed.AverageComparison
import Phi44.Proofs.S8b.Fixed.CovarianceSlope
import Phi44.Proofs.S8b.Fixed.ReferenceKernelJets
import Phi44.Proofs.S8b.Fixed.MassDomination
import Phi44.Proofs.S8b.Zstep.WindowBounds
import Phi44.Proofs.S7.Ref.RealSymbol
import Phi44.Proofs.S8a.Cumbd.Factors

/-! Uniform comparison of all scalar inputs to the fitted equation and
its derivatives in Proposition 8.17. -/

open Finset Matrix Set
open scoped Matrix ContDiff

namespace Phi44.Proofs.Fixed

private theorem scale_parts {h a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hh : a + b + c ≤ h) :
    (a + b + √(massModulus c) ≤ comparisonScale h) ∧
    (b + massModulus c ≤ comparisonScale h) ∧
    (√(b + c) ≤ comparisonScale h) ∧ b ≤ comparisonScale h ∧ c ≤ comparisonScale h := by
  have hh₀ : 0 ≤ h := (add_nonneg (add_nonneg ha hb) hc).trans hh
  have hch : c ≤ h := by linarith only [hh, ha, hb]
  have hm := massModulus_mono hc hh₀ hch
  have hs := Real.sqrt_le_sqrt hm
  have hs' := Real.sqrt_le_sqrt (show b + c ≤ h by linarith only [hh, ha])
  have hz := massModulus_nonneg hh₀
  have h₁ := Real.sqrt_nonneg h
  have h₂ := Real.sqrt_nonneg (massModulus h)
  unfold comparisonScale
  exact ⟨by linarith only [hh, hc, hs, hz, h₁], by linarith only [hh, ha, hc, hm, h₁, h₂],
    by linarith only [hs', hh₀, hz, h₂], by linarith only [hh, ha, hc, h₁, hz, h₂],
    by linarith only [hch, h₁, hz, h₂]⟩

private theorem jet_rate {N : ℕ} [NeZero N] {k : ℕ} {R ρ E : ℝ} {F : TorusField N → ℝ}
    (hE : 0 ≤ E) (hr : ρ ≤ R) (h : DerivBound R k F E) : DerivBound ρ k F E :=
  fun φ xs => (h φ xs).trans (mul_le_mul_of_nonneg_left (Cumbd.envelope_rate hr xs φ) hE)

/-- The localized bounds on the energy and its bare-mass derivatives
control the value and variation of each projected fit input uniformly
in the torus side. -/
public theorem compare_fit_inputs (ha : GaussianReference.alias.Stmt)
    (hS : ReferenceSymbols.Stmt) (hG : GaussianReference.Stmt) {b : ℕ} [NeZero b]
    (hb : 3 ≤ b) (ho : Odd b) (m : ℕ) {ρ E : ℝ} (hρ : 0 < ρ) (hE : 0 ≤ E) :
    ∃ B > (0 : ℝ), ∀ (N : ℕ) [NeZero N], Even N →
    ∀ {U : Set ℝ}, IsOpen U → Convex ℝ U →
    ∀ {F : ℝ → TorusField N → ℝ}, ContDiff ℝ ∞ (Function.uncurry F) →
    (∀ l ∈ U, ∀ k, 2 ≤ k → k ≤ 5 → DerivBound ρ k (F l) E) →
    (∀ l ∈ U, ∀ k, 2 ≤ k → k ≤ 4 → DerivBound ρ k (fun φ => deriv (fun u => F u φ) l) E) →
    (∀ l ∈ U, DerivBound ρ 2 (fun φ => deriv (fun u => deriv (fun v => F v φ) u) l) E) →
    ∀ {l l' v v' t t' : ℝ}, l ∈ U → l' ∈ U →
    v ∈ Ioo (1 / 2 : ℝ) 2 → v' ∈ Ioo (1 / 2 : ℝ) 2 →
    t ∈ Ioo (0 : ℝ) 1 → t' ∈ Ioo (0 : ℝ) 1 →
    1 ≤ t * (N : ℝ) ^ 2 → 1 ≤ t' * (N : ℝ) ^ 2 →
    ∀ h : ℝ, |l' - l| + |v' - v| + |t' - t| ≤ h →
      FitScalarsBound (comparisonScale h) B (evaluateFit b m N F l v t) (evaluateFit b m N F l' v' t') := by
  obtain ⟨c, hc, L, hL, hker⟩ := ref_fit_kernel_moves ha hG hb ho m
  let R := min ρ c
  have hR : 0 < R := lt_min hρ hc
  obtain ⟨A, hA, havg⟩ := comparison_of_averages hS hG ha hR hE
  obtain ⟨C₀, hC₀, C₁, hC₁, hcov⟩ := covariance_slope_move ha hS hG
  let C := C₀ + C₁
  let D := C * A * convexExpMass R ^ 2
  let S := (convexExpMass (R / 2)) ^ 2
  let T := convexExpMass (R / 2) * ((4 / R) ^ 2 * convexExpMass (R / 4))
  let J := A + L + D
  let B := 5 + J * S + J * T + A * convexExpMass R ^ 4
  have hC : 0 < C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hS₀ : 0 ≤ S := by dsimp [S]; positivity
  have hT₀ : 0 ≤ T := mul_nonneg (convexExpMass_pos (by positivity)).le
    (mul_nonneg (sq_nonneg _) (convexExpMass_pos (by positivity)).le)
  have hJ : 0 < J := by dsimp [J]; positivity
  have hfour : 0 ≤ A * convexExpMass R ^ 4 := by positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro N _ hN U hU hcv F hF hFjet hDjet hDDjet l l' v v' t t' hl hl' hv hv' ht ht' hs hs' h hh
  let d := comparisonScale h
  have hh₀ : 0 ≤ h := (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)).trans hh
  have hd : 0 ≤ d := comparisonScale_nonneg hh₀
  obtain ⟨hda, hdc, hdk, hdν, hdt⟩ := scale_parts (abs_nonneg (l' - l))
    (abs_nonneg (v' - v)) (abs_nonneg (t' - t)) hh
  have hkPair (x y : TorusSite N) :
      PairBound d (L * env R 1 ![x, y]) ((refCov b m N v t)⁻¹ x y) ((refCov b m N v' t')⁻¹ x y) ∧
      PairBound d (L * env R 1 ![x, y]) (refInvDerivT b m N v t x y) (refInvDerivT b m N v' t' x y) ∧
      PairBound d (L * env R 1 ![x, y]) (refInvDerivNu b m N v t x y) (refInvDerivNu b m N v' t' x y) ∧
      PairBound d (L * env R 1 ![x, y]) (deriv (fun u => refInvDerivT b m N u t x y) v)
        (deriv (fun u => refInvDerivT b m N u t' x y) v') := by
    have hk := hker N hN x y hv hv' ht ht'
    have hk' := hker N hN x y hv' hv ht' ht
    have henv := zstep_exp_dist_le_env R x y
    have lift {x₀ y₀ : ℝ}
        (ha : |x₀| ≤ L * Real.exp (-c * torusDist x y))
        (hb : |y₀| ≤ L * Real.exp (-c * torusDist x y))
        (hc : |y₀ - x₀| ≤ L * √(|v' - v| + |t' - t|) * Real.exp (-c * torusDist x y)) :
        PairBound d (L * env R 1 ![x, y]) x₀ y₀ := by
      have hh := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (min_le_right ρ c)) (Real.sqrt_nonneg _))).trans henv
      refine ⟨ha.trans (mul_le_mul_of_nonneg_left hh hL.le),
        hb.trans (mul_le_mul_of_nonneg_left hh hL.le), hc.trans ?_⟩
      rw [mul_right_comm L]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hh hL.le) hdk (Real.sqrt_nonneg _) (mul_nonneg hL.le (convex_env_nonneg R _))
    exact ⟨lift (hk.1 _ (by simp)) (hk'.1 _ (by simp)) (hk.2 _ (by simp)),
      lift (hk.1 _ (by simp)) (hk'.1 _ (by simp)) (hk.2 _ (by simp)),
      lift (hk.1 _ (by simp)) (hk'.1 _ (by simp)) (hk.2 _ (by simp)),
      lift (hk.1 _ (by simp)) (hk'.1 _ (by simp)) (hk.2 _ (by simp))⟩
  have hCpair (x y : TorusSite N) : PairBound d C (covSlope b m N v t x y) (covSlope b m N v' t' x y) := by
    have hh := hcov b N hb ho hN m (ν := v) (ν' := v') (t := t) (t' := t') hv hv'
      ⟨ht.1, ht.2.le⟩ ⟨ht'.1, ht'.2.le⟩ hs hs' x y
    have hg := hcov b N hb ho hN m (ν := v') (ν' := v') (t := t') (t' := t') hv' hv'
      ⟨ht'.1, ht'.2.le⟩ ⟨ht'.1, ht'.2.le⟩ hs' hs' x y
    refine ⟨hh.1.trans (le_add_of_nonneg_right hC₁.le), hg.1.trans (le_add_of_nonneg_right hC₁.le), ?_⟩
    exact hh.2.trans (mul_le_mul (le_add_of_nonneg_left hC₀.le) hdc
      (add_nonneg (abs_nonneg _) (massModulus_nonneg (abs_nonneg _))) hC.le)
  let D₀ (u : ℝ) (φ : TorusField N) := deriv (fun w => F w φ) u
  have avgPair {G : ℝ → TorusField N → ℝ} {k : ℕ}
      (hG : ContDiff ℝ ∞ (Function.uncurry G)) (h₀ : ∀ a ∈ U, DerivBound ρ k (G a) E)
      (h₁ : ∀ a ∈ U, DerivBound ρ (k + 1) (G a) E)
      (h₂ : ∀ a ∈ U, DerivBound ρ k (fun φ => deriv (fun u => G u φ) a) E)
      (xs : Fin k → TorusSite N) :
      PairBound d (A * env R 1 xs) (refAvgDeriv b m N v t k (G l) xs) (refAvgDeriv b m N v' t' k (G l') xs) := by
    have get (a a' w w' s s' : ℝ) := havg b N hb ho hN m k hU hcv hG
      (fun a ha => jet_rate hE (min_le_left _ _) (h₀ a ha))
      (fun a ha => jet_rate hE (min_le_left _ _) (h₁ a ha))
      (fun a ha => jet_rate hE (min_le_left _ _) (h₂ a ha))
      (l := a) (l' := a') (ν := w) (ν' := w') (t := s) (t' := s')
    have hleft := get l l' v v' t t' hl hl' (Ioo_subset_Icc_self hv) (Ioo_subset_Icc_self hv')
      ⟨ht.1, ht.2.le⟩ ⟨ht'.1, ht'.2.le⟩ hs hs' xs
    have hright := get l' l' v' v' t' t' hl' hl' (Ioo_subset_Icc_self hv') (Ioo_subset_Icc_self hv')
      ⟨ht'.1, ht'.2.le⟩ ⟨ht'.1, ht'.2.le⟩ hs' hs' xs
    refine ⟨hleft.1, hright.1, hleft.2.trans ?_⟩
    rw [mul_right_comm A]
    exact mul_le_mul_of_nonneg_left hda (mul_nonneg hA.le (convex_env_nonneg R xs))
  have hav2 (x y : TorusSite N) :
      PairBound d (A * env R 1 ![x, y]) (refAvgHessian b m N v t (F l) x y)
        (refAvgHessian b m N v' t' (F l') x y) :=
    avgPair hF (fun u hu => hFjet u hu 2 (by decide) (by decide))
      (fun u hu => hFjet u hu 3 (by decide) (by decide))
      (fun u hu => hDjet u hu 2 (by decide) (by decide)) ![x, y]
  have havBare (x y : TorusSite N) :
      PairBound d (A * env R 1 ![x, y]) (refAvgHessian b m N v t (D₀ l) x y)
        (refAvgHessian b m N v' t' (D₀ l') x y) :=
    avgPair (G := D₀) (mass_derivative_smooth hF)
      (fun u hu => hDjet u hu 2 (by decide) (by decide))
      (fun u hu => hDjet u hu 3 (by decide) (by decide)) hDDjet ![x, y]
  have hav4 := avgPair hF (k := 4) (fun u hu => hFjet u hu 4 (by decide) (by decide))
    (fun u hu => hFjet u hu 5 (by decide) (by decide))
    (fun u hu => hDjet u hu 4 (by decide) (by decide))
  have hslope := pair_hessianSlope hR hd hC.le hA.le hCpair hav4
  have hBpair (x y : TorusSite N) :
      PairBound d ((A + L) * env R 1 ![x, y]) (coordB b m N t (F l) v x y)
        (coordB b m N t' (F l') v' x y) := by
    simpa only [coordB, Matrix.sub_apply, add_mul] using (hav2 x y).sub (hkPair x y).1
  have hBSlope (x y : TorusSite N) :
      PairBound d ((D + L) * env R 1 ![x, y])
        ((hessianSlope (covSlope b m N v t) (refAvgDeriv b m N v t 4 (F l)) - refInvDerivNu b m N v t) x y)
        ((hessianSlope (covSlope b m N v' t') (refAvgDeriv b m N v' t' 4 (F l')) - refInvDerivNu b m N v' t') x y) := by
    simpa only [D, Matrix.sub_apply, add_mul] using (hslope x y).sub (hkPair x y).2.2.1
  have hBS (Z : ℝ) (hZ : Z ≤ J) : Z * S ≤ B :=
    (mul_le_mul_of_nonneg_right hZ hS₀).trans (by dsimp only [B]; linarith only [mul_nonneg hJ.le hT₀, hfour])
  have hBT (Z : ℝ) (hZ : Z ≤ J) : Z * T ≤ B :=
    (mul_le_mul_of_nonneg_right hZ hT₀).trans (by dsimp only [B]; linarith only [mul_nonneg hJ.le hS₀, hfour])
  have hτ := tau_mem_Icc hb m
  have hM : PairBound d 3 (1 + t * tau b m) (1 + t' * tau b m) := by
    have hbound (w : ℝ) (hw : w ∈ Ioo (0 : ℝ) 1) : |1 + w * tau b m| ≤ 3 := by
      rw [abs_of_nonneg (add_nonneg zero_le_one (mul_nonneg hw.1.le hτ.1))]
      have hh := mul_le_mul hw.2.le hτ.2 hτ.1 (by norm_num : (0 : ℝ) ≤ 1)
      linarith only [hh]
    refine ⟨hbound t ht, hbound t' ht', ?_⟩
    rw [show (1 + t' * tau b m) - (1 + t * tau b m) = (t' - t) * tau b m by ring,
      abs_mul, abs_of_nonneg hτ.1]
    exact mul_le_mul hdt (hτ.2.trans (by norm_num)) hτ.1 hd |>.trans_eq (mul_comm _ _)
  have hvpair : PairBound d 2 v v' := by
    have hp : 0 < v := (by norm_num : (0 : ℝ) < 1 / 2).trans hv.1
    have hp' : 0 < v' := (by norm_num : (0 : ℝ) < 1 / 2).trans hv'.1
    exact ⟨by simpa only [abs_of_pos hp] using hv.2.le,
      by simpa only [abs_of_pos hp'] using hv'.2.le, hdν.trans (by linarith only [hd])⟩
  refine ⟨hM.mono hd (by dsimp only [B]; linarith only [mul_nonneg hJ.le hS₀, mul_nonneg hJ.le hT₀, hfour]),
    hvpair.mono hd (by dsimp only [B]; linarith only [mul_nonneg hJ.le hS₀, mul_nonneg hJ.le hT₀, hfour]),
    (pair_matrixTotal hR (by positivity) hd hBpair).mono hd (hBS _ (by dsimp [J]; linarith)),
    (pair_secondMoment hR (by positivity) hd hBpair).mono hd (hBT _ (by dsimp [J]; linarith)),
    (pair_secondMoment hR hL.le hd (fun x y => (hkPair x y).2.1)).mono hd (hBT _ (by dsimp [J]; linarith)),
    (pair_matrixTotal hR hA.le hd havBare).mono hd (hBS _ (by dsimp [J]; linarith)),
    (pair_secondMoment hR hA.le hd havBare).mono hd (hBT _ (by dsimp [J]; linarith)),
    (pair_matrixTotal hR (add_nonneg hD hL.le) hd hBSlope).mono hd (hBS _ (by dsimp [J]; linarith)),
    (pair_secondMoment hR (add_nonneg hD hL.le) hd hBSlope).mono hd (hBT _ (by dsimp [J]; linarith)),
    (pair_secondMoment hR hL.le hd (fun x y => (hkPair x y).2.2.2)).mono hd (hBT _ (by dsimp [J]; linarith)),
    (pair_matrixTotal hR hD hd hslope).mono hd (hBS _ (by dsimp [J]; linarith)),
    (pair_tensorTotal (k := 3) hR hA.le hd hav4).mono hd (by
      change A * convexExpMass R ^ 4 ≤ B
      dsimp only [B]
      linarith only [mul_nonneg hJ.le hS₀, mul_nonneg hJ.le hT₀])⟩

end Phi44.Proofs.Fixed
