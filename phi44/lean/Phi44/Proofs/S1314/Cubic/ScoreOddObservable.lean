module

public import Phi44.Proofs.S1314.Cubic.ScoreBounds
public import Phi44.Proofs.S1314.Cubic.ScoreProductBound
public import Phi44.Proofs.S1314.Cubic.ScoreSymmetry
public import Phi44.Proofs.S1314.Cubic.WickDerivativeBounds

/-!
# The score correction as an odd observable

The cubic resolvent and its nonlinear score correction are both
eligible for Lemma 8.20, with growth parameter two for the correction
in paper line 4813.
-/

open Matrix Real Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

private theorem envelope2_comm (r : ℝ) (i j : TorusSite N) (φ : TorusField N) :
    envGrowth r 1 ![i, j] φ = envGrowth r 1 ![j, i] φ := by
  unfold envGrowth
  refine sum_congr rfl fun x _ => ?_
  rw [show (∑ a : Fin 2, torusDist x (![i, j] a)) = ∑ a : Fin 2, torusDist x (![j, i] a) by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    exact add_comm (torusDist x i) (torusDist x j)]

/-- The score correction to the reference Wick solution is an odd
observable with a third-derivative envelope of order the coupling. -/
public theorem cubic_scoreCorrection_isOddObservable {b : ℕ} [NeZero b] (m : ℕ)
    {ν t g ϱ c P B R : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hg : 0 ≤ g) (hg₁ : g ≤ 1) (hc : 0 < c) (hP : 0 ≤ P) (hB : 0 ≤ B) (hR : 0 ≤ R)
    {H : TorusField N → ℝ} (hH : ContDiff ℝ ∞ H) (hC : (refCov b m N ν t).PosDef)
    (hHo : ∀ φ, H (-φ) = H φ)
    (hHt : ∀ a (φ : TorusField N), H (fun x => φ (x + a)) = H φ)
    (hess : ∀ (φ : TorusField N) (i j : TorusSite N),
      |hessian H φ i j - (refCov b m N ν t)⁻¹ i j| ≤ B * g * envGrowth ϱ 1 ![i, j] φ)
    (hrest : ∀ n : ℕ, 1 ≤ n → n ≤ 8 → DerivBound ϱ n (expandRemainder b m N ν t g H) (R * g ^ 2))
    (hJ : ∀ (x : TorusSite (b ^ m * N)) y, |condMean b 0 m N ν t x y| ≤
      P / ((b : ℝ) ^ m) * exp (-c * torusDist x (scaleSite (b ^ m) y) / (b : ℝ) ^ m))
    (K : TorusSite N × TorusSite N × TorusSite N → ℝ)
    (h₁ : ∀ i j k, K (j, i, k) = K (i, j, k)) (h₂ : ∀ i j k, K (i, k, j) = K (i, j, k))
    (hTr : ∀ i j k a, K (i + a, j + a, k + a) = K (i, j, k))
    (hCt : ∀ i j a, refCov b m N ν t (i + a) (j + a) = refCov b m N ν t i j)
    (hAt : ∀ i j a, (refCov b m N ν t)⁻¹ (i + a) (j + a) = (refCov b m N ν t)⁻¹ i j)
    {r Q W : ℝ} (hr : 0 < r) (hrϱ : 8 * r ≤ ϱ) (hrc : 8 * r ≤ c / 16)
    (hQ : 0 ≤ Q) (hW : 0 ≤ W)
    (hK : ∀ p, |K p| ≤ Q / (N : ℝ) ^ 2 * exp (-(8 * r) * cubicRelativeWeight p))
    (hCov : ∀ i j, |refCov b m N ν t i j| ≤ W) :
    let F := cubicWickTensor (refCov b m N ν t) K
    let E := B + R + 24 * (P ^ 4 * (2 * (1 + 8 / c)) ^ 4)
    let L := 6 * Q * (1 + (2 + W) * coerciveExpMass (8 * r))
    IsOddObservable (0 : TorusSite N) r 2 (14 * E * L * coerciveExpMass r ^ 3 * g)
      (fun φ => (cubicScoreCorrection (refCov b m N ν t)⁻¹ H F φ : ℂ)) := by
  intro F E L
  let C := refCov b m N ν t
  let A := C⁻¹
  let U := cubicScore A H
  let V (v : TorusSite N) := sitePartial v F
  let S := cubicScoreCorrection A H F
  have hF : ContDiff ℝ ∞ F := cubic_wickTensor_contDiff C K
  obtain ⟨hS, hSo, hSt⟩ := cubic_scoreCorrection_symmetries A H F hH hF hHo
    (cubic_wickTensor_odd C K) hHt (cubic_wickTensor_translate C K hCt hTr) hAt
  have hU (v : TorusSite N) : ContDiff ℝ ∞ (U v) :=
    (cubic_sitePartial_smooth hH v).sub
      (((ContinuousLinearMap.proj v).comp A.mulVecLin.toContinuousLinearMap).contDiff)
  have hV (v : TorusSite N) : ContDiff ℝ ∞ (V v) := cubic_sitePartial_smooth hF v
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hL : 0 ≤ L := by
    have hMass := (coerciveExpMass_pos (show 0 < 8 * r by positivity)).le
    dsimp [L]
    positivity
  refine ⟨Complex.ofRealCLM.contDiff.comp hS, ?_, ?_, ?_⟩
  · intro φ
    change (S (-φ) : ℂ) = -(S φ : ℂ)
    simpa only [Complex.ofReal_neg] using congrArg Complex.ofReal (hSo φ)
  · intro a φ
    change (S (fun i => φ (i + a)) : ℂ) = _
    simpa [wavePhase] using congrArg Complex.ofReal (hSt a φ)
  · intro φ xs
    rw [cubic_derivEntryC_three S hS, Complex.norm_real, Real.norm_eq_abs]
    have eu (v i j k : TorusSite N) := cubic_score_envelope m hν hg hg₁ hc hP hB hR hH hC
      hess hrest hJ hrϱ hrc φ i j v k
    have ev (v i j : TorusSite N) := cubic_wick_gradient_envelopes C K h₁ h₂
      (show 0 < 8 * r by positivity) hQ hW hK hCov v i j φ
    have hU₁ (v i : TorusSite N) :
        |sitePartial i (U v) φ| ≤ E * g * envGrowth (8 * r) 1 (Fin.cons v ![i]) φ := by
      have hh : Fin.cons v ![i] = ![v, i] := by funext a; fin_cases a <;> rfl
      rw [hh, envelope2_comm]
      exact (eu v i i i).1
    have hU₂ (v i j : TorusSite N) : |sitePartial j (sitePartial i (U v)) φ| ≤
        E * g * envGrowth (8 * r) 1 (Fin.cons v ![i, j]) φ := by
      rw [show Fin.cons v ![i, j] = ![v, i, j] by funext a; fin_cases a <;> rfl]
      exact (eu v i j j).2.1
    have hU₃ (v i j k : TorusSite N) : |sitePartial k (sitePartial j (sitePartial i (U v))) φ| ≤
        E * g * envGrowth (8 * r) 1 (Fin.cons v ![i, j, k]) φ := by
      rw [show Fin.cons v ![i, j, k] = ![v, i, j, k] by funext a; fin_cases a <;> rfl]
      exact (eu v i j k).2.2
    have hV₀ (v : TorusSite N) : |V v φ| ≤ L / (N : ℝ) ^ 2 * envGrowth (8 * r) 1 (Fin.cons v Fin.elim0) φ := by
      rw [show Fin.cons v Fin.elim0 = ![v] by funext a; fin_cases a; rfl]
      exact (ev v v v).1
    have hV₁ (v i : TorusSite N) : |sitePartial i (V v) φ| ≤
        L / (N : ℝ) ^ 2 * envGrowth (8 * r) 1 (Fin.cons v ![i]) φ := by
      rw [show Fin.cons v ![i] = ![v, i] by funext a; fin_cases a <;> rfl]
      exact (ev v i i).2.1
    have hV₂ (v i j : TorusSite N) : |sitePartial j (sitePartial i (V v)) φ| ≤
        L / (N : ℝ) ^ 2 * envGrowth (8 * r) 1 (Fin.cons v ![i, j]) φ := by
      rw [show Fin.cons v ![i, j] = ![v, i, j] by funext a; fin_cases a <;> rfl]
      exact (ev v i j).2.2
    have hV₃ (v i j k : TorusSite N) : sitePartial k (sitePartial j (sitePartial i (V v))) φ = 0 := by
      change sitePartial k (sitePartial j (sitePartial i (sitePartial v F))) φ = 0
      rw [funext (cubic_wickTensor_third_entry C K h₁ h₂ v i j)]
      simp [sitePartial]
    have h := cubic_scoreProduct_third_bound U V hU hV hr
      (mul_nonneg hE hg) (div_nonneg hL (sq_nonneg _)) hU₁ hU₂ hU₃ hV₀ hV₁ hV₂ hV₃
      (xs 2) (xs 1) (xs 0)
    have henv :
        envGrowth r 1 ![xs 2, xs 1, xs 0] ((2 : ℝ) • φ) = envGrowth r 1 xs ((2 : ℝ) • φ) := by
      unfold envGrowth
      refine sum_congr rfl fun x _ => ?_
      rw [show (∑ t : Fin 3, torusDist x (![xs 2, xs 1, xs 0] t)) = ∑ t, torusDist x (xs t) by
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        change torusDist x (xs 2) + torusDist x (xs 1) + torusDist x (xs 0) =
          torusDist x (xs 0) + torusDist x (xs 1) + torusDist x (xs 2)
        abel]
    dsimp only at h
    rw [henv] at h
    change |sitePartial (xs 0) (sitePartial (xs 1) (sitePartial (xs 2) S)) φ| ≤
      14 * E * L * coerciveExpMass r ^ 3 * g * ((N : ℝ) ^ 2)⁻¹ * envGrowth r 1 xs ((2 : ℝ) • φ)
    exact h.trans_eq (by ring)

end Phi44.Proofs
