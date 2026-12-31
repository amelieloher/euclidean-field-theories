module

public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.Foundations.S7.ReferenceSmooth
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Phi44.Proofs.S8a.StepA.GaussianStiffness
import Phi44.Proofs.S8a.StepA.GaussianTilt
import Phi44.Proofs.S8a.StepA.JetGrowth
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! Gaussian averages in the stiffness variable, used at paper lines 1760 and 1783. -/

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ContDiff Matrix

namespace Phi44.Proofs.Fit

variable {b m N : ℕ} [NeZero b] [NeZero N] {t ν r ε : ℝ} {H : TorusField N → ℝ}

private theorem smooth_slice {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (ht : 0 < t) : ContDiffOn ℝ ∞ (fun u => f (u, t)) (Set.Ioi 0) := by
  have hg : ContDiff ℝ ∞ (fun u : ℝ => (u, t)) := contDiff_id.prodMk contDiff_const
  exact hf.comp hg.contDiffOn (fun _ hu => ⟨hu, ht⟩)

public theorem inv_smooth (h : ReferenceMatrices.contDiff.Stmt) (x y : TorusSite N)
    (ht : 0 < t) :
    ContDiffOn ℝ ∞ (fun u => (refCov b m N u t)⁻¹ x y) (Set.Ioi 0) :=
  smooth_slice (f := fun p => (refCov b m N p.1 p.2)⁻¹ x y) ((h b N m).1 x y).2 ht

private theorem cov_smooth (h : ReferenceMatrices.contDiff.Stmt) (x y : TorusSite N)
    (ht : 0 < t) :
    ContDiffOn ℝ ∞ (fun u => refCov b m N u t x y) (Set.Ioi 0) :=
  smooth_slice (f := fun p => refCov b m N p.1 p.2 x y) ((h b N m).1 x y).1 ht

private theorem positive_near (ht : 0 < t) (hν : 0 < ν) :
    ∀ᶠ u in 𝓝 ν, (refCov b m N u t).PosDef :=
  (show ∀ᶠ u in 𝓝 ν, u ∈ Set.Ioi (0 : ℝ) from Ioi_mem_nhds hν).mono fun u hu => ((referenceMatricesPosDef N).2 b m u t hu ht).2

private theorem inv_deriv (h : ReferenceMatrices.contDiff.Stmt) (ht : 0 < t) (hν : 0 < ν) :
    HasDerivAt (fun u => ((refCov b m N u t)⁻¹ : Matrix (TorusSite N) (TorusSite N) ℝ))
      (refInvDerivNu b m N ν t : TorusSite N → TorusSite N → ℝ) ν := by
  refine hasDerivAt_pi.mpr fun x => hasDerivAt_pi.mpr fun y => ?_
  exact (((inv_smooth (b := b) (m := m) h x y ht).contDiffAt (Ioi_mem_nhds hν)).differentiableAt (by simp)).hasDerivAt

private theorem growth_down {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : Differentiable ℝ f)
    {B a : ℝ} (hB : 0 ≤ B) (ha : 0 ≤ a)
    (h : ∀ x, ‖fderiv ℝ f x‖ ≤ B * Real.exp (a * ‖x‖)) (x : E) :
    ‖f x‖ ≤ (‖f 0‖ + B) * Real.exp ((a + 1) * ‖x‖) := by
  have hx : 0 ∈ Metric.closedBall (0 : E) ‖x‖ := by simp
  have hy : x ∈ Metric.closedBall (0 : E) ‖x‖ := by simp
  have hd := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hf z).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => (h z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz) ha)) hB))
    hx hy
  rw [sub_zero] at hd
  calc
    ‖f x‖ ≤ ‖f x - f 0‖ + ‖f 0‖ := norm_le_norm_sub_add _ _
    _ ≤ (B * Real.exp (a * ‖x‖)) * ‖x‖ + ‖f 0‖ := add_le_add_left hd _
    _ ≤ B * Real.exp ((a + 1) * ‖x‖) + ‖f 0‖ * Real.exp ((a + 1) * ‖x‖) := by
      apply add_le_add
      · rw [add_mul, one_mul, Real.exp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp ‖x‖]) (by positivity)
      · exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))
    _ = _ := by rw [← add_mul, add_comm B]

private theorem entry_smooth {k : ℕ} (hH : ContDiff ℝ 8 H) (xs : Fin k → TorusSite N)
    (hk : k + 2 ≤ 8) : ContDiff ℝ 2 (fun φ => derivEntry k H φ xs) := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => TorusField N) ℝ
    (fun i => Pi.single (xs i) 1)
  exact L.contDiff.comp
    (hH.iteratedFDeriv_right (m := 2) (i := k) (by exact_mod_cast (show 2 + k ≤ 8 by omega)))

private theorem multilinear_norm {n : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => TorusField N) ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hT : ∀ xs : Fin n → TorusSite N, ‖T (fun i => Pi.single (xs i) 1)‖ ≤ B) :
    ‖T‖ ≤ (Fintype.card (Fin n → TorusSite N) : ℝ) * B := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have hv (i : Fin n) : v i = ∑ j : TorusSite N, v i j • Pi.single j (1 : ℝ) := by
    simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
  conv_lhs => rw [show v = fun i => ∑ j : TorusSite N, v i j • Pi.single j (1 : ℝ) from funext hv]
  change ‖T.toMultilinearMap (fun i => ∑ j : TorusSite N, v i j • Pi.single j (1 : ℝ))‖ ≤ _
  rw [T.toMultilinearMap.map_sum]
  calc
    _ ≤ ∑ xs : Fin n → TorusSite N, ‖T (fun i => v i (xs i) • Pi.single (xs i) 1)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin n → TorusSite N, B * ∏ i, ‖v i‖ := by
      refine Finset.sum_le_sum fun xs _ => ?_
      rw [T.map_smul_univ, norm_smul]
      have hp : ‖∏ i, v i (xs i)‖ ≤ ∏ i, ‖v i‖ := by
        rw [norm_prod]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_le_pi_norm (v i) (xs i))
      exact (mul_le_mul hp (hT xs) (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans_eq (mul_comm _ _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

private theorem jet_growth (hr : 0 ≤ r) (hε : 0 ≤ ε) (hH : ContDiff ℝ 8 H)
    (h4 : DerivBound r 4 H ε) (xs : Fin 2 → TorusSite N) :
    ∃ B ≥ 0, (∀ φ, ‖derivEntry 2 H φ xs‖ ≤ B * Real.exp (3 * ‖φ‖)) ∧
      (∀ φ, ‖fderiv ℝ (fun ψ => derivEntry 2 H ψ xs) φ‖ ≤ B * Real.exp (3 * ‖φ‖)) ∧
      (∀ φ, ‖iteratedFDeriv ℝ 2 (fun ψ => derivEntry 2 H ψ xs) φ‖ ≤ B * Real.exp (3 * ‖φ‖)) := by
  let A : ℝ := (Fintype.card (Fin 4 → TorusSite N) : ℝ) * ε * (Fintype.card (TorusSite N) : ℝ)^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have h3 := growth_down (hH.differentiable_iteratedFDeriv (m := 3) (by decide)) hA
    (show (0 : ℝ) ≤ 1 by norm_num) (fun φ => by
      rw [norm_fderiv_iteratedFDeriv, one_mul]
      exact stepA_derivBound_norm hr hε h4 φ)
  let A₃ := ‖iteratedFDeriv ℝ 3 H 0‖ + A
  have hA₃ : 0 ≤ A₃ := add_nonneg (norm_nonneg _) hA
  have h2 := growth_down (hH.differentiable_iteratedFDeriv (m := 2) (by decide)) hA₃
    (show (0 : ℝ) ≤ 2 by norm_num) (fun φ => by
      rw [norm_fderiv_iteratedFDeriv]
      simpa only [one_add_one_eq_two] using h3 φ)
  let A₂ := ‖iteratedFDeriv ℝ 2 H 0‖ + A₃
  have hA₂ : 0 ≤ A₂ := add_nonneg (norm_nonneg _) hA₃
  let L : (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TorusField N) ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ _ ℝ (fun i => Pi.single (xs i) 1)
  let f := fun φ => iteratedFDeriv ℝ 2 H φ
  have hf : ContDiff ℝ 2 f := hH.iteratedFDeriv_right (m := 2) (i := 2) (by decide)
  have heq : (L ∘ f) = fun φ => derivEntry 2 H φ xs := rfl
  let K := Fintype.card (Fin 2 → TorusSite N)
  let B := ‖L‖ * (A₂ + A₃) + (K : ℝ) * A
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hKA : 0 ≤ (K : ℝ) * A := by positivity
  have hBA₂ : ‖L‖ * A₂ ≤ B := by
    refine (mul_le_mul_of_nonneg_left (show A₂ ≤ A₂ + A₃ from le_add_of_nonneg_right hA₃)
      (norm_nonneg L)).trans ?_
    exact le_add_of_nonneg_right hKA
  have hBA₃ : ‖L‖ * A₃ ≤ B := by
    refine (mul_le_mul_of_nonneg_left (show A₃ ≤ A₂ + A₃ from le_add_of_nonneg_left hA₂)
      (norm_nonneg L)).trans ?_
    exact le_add_of_nonneg_right hKA
  have h4' : ContDiff ℝ (2 + 2 : ℕ) H := hH.of_le (by decide)
  refine ⟨B, hB, ?_, ?_, ?_⟩
  · intro φ
    have hh := L.norm_iteratedFDeriv_comp_left (hf.contDiffAt (x := φ)) (n := 0) (by decide)
    rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero, heq] at hh
    have hb : ‖f φ‖ ≤ A₂ * Real.exp (3 * ‖φ‖) := by
      simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using h2 φ
    exact hh.trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hBA₂ (Real.exp_nonneg _)))
  · intro φ
    have hh := L.norm_iteratedFDeriv_comp_left (hf.contDiffAt (x := φ)) (n := 1) (by decide)
    rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one, heq, norm_fderiv_iteratedFDeriv] at hh
    have hs : Real.exp ((1 + 1) * ‖φ‖) ≤ Real.exp (3 * ‖φ‖) :=
      Real.exp_le_exp.mpr (by linarith only [norm_nonneg φ])
    refine hh.trans ((mul_le_mul_of_nonneg_left ((h3 φ).trans
      (mul_le_mul_of_nonneg_left hs hA₃)) (norm_nonneg _)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hBA₃ (Real.exp_nonneg _)
  · intro φ
    have hnorm := stepA_derivBound_norm hr hε h4 φ
    have hp : ‖iteratedFDeriv ℝ 2 (fun ψ => derivEntry 2 H ψ xs) φ‖ ≤
        (K : ℝ) * (A * Real.exp ‖φ‖) := by
      refine multilinear_norm _ (by positivity) fun ys => ?_
      have hbasis : (fun i => Pi.single (ys i) (1 : ℝ)) =
          ![Pi.single (ys 0) 1, Pi.single (ys 1) 1] := by
        funext i
        fin_cases i <;> rfl
      rw [hbasis, stepA_jet_hessian h4']
      exact ((iteratedFDeriv ℝ 4 H φ).le_opNorm _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
          (fun _ _ => norm_nonneg _) (fun i _ => by simp [Pi.norm_single]))).trans hnorm)
    refine hp.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_left (by positivity)) (Real.exp_le_exp.mpr
      (by linarith only [norm_nonneg φ])) (Real.exp_nonneg _) hB

/-- The covariance heat equation in the form needed for the averaged Hessian. -/
public theorem hessian_deriv (hs : ReferenceMatrices.contDiff.Stmt) (ht : 0 < t) (hν : 0 < ν)
    (hr : 0 ≤ r) (hε : 0 ≤ ε) (hH : ContDiff ℝ 8 H) (h4 : DerivBound r 4 H ε) (x y : TorusSite N) :
    HasDerivAt (fun u => refAvgHessian b m N u t H x y)
      (1 / 2 * ∑ i, ∑ j, deriv (fun u => refCov b m N u t i j) ν *
        refAvgDeriv b m N ν t 4 H (Fin.cons j (Fin.cons i ![x, y]))) ν := by
  obtain ⟨B, hB, h₀, h₁, h₂⟩ := jet_growth hr hε hH h4 ![x, y]
  have hcov : HasDerivAt (fun u => (refCov b m N u t : TorusSite N → TorusSite N → ℝ))
      (fun i j => deriv (fun u => refCov b m N u t i j) ν) ν :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
      (((cov_smooth (b := b) (m := m) hs i j ht).contDiffAt (Ioi_mem_nhds hν)).differentiableAt (by simp)).hasDerivAt
  have hd := stepA_gaussian_covariance_deriv (positive_near (b := b) (N := N) (m := m) ht hν)
    hcov (inv_deriv (b := b) (m := m) (N := N) hs ht hν) (entry_smooth hH ![x, y] (by decide)) hB h₀ h₁ h₂
  simpa only [refAvgHessian, refAvgDeriv, refLaw, hessian, Matrix.of_apply,
    stepA_jet_hessian (hH.of_le (show (4 : ℕ∞ω) ≤ 8 by decide))] using hd

private theorem quartic_growth (hr : 0 ≤ r) (hε : 0 ≤ ε) (h4 : DerivBound r 4 H ε)
    (xs : Fin 4 → TorusSite N) (φ : TorusField N) :
    ‖derivEntry 4 H φ xs‖ ≤
      ((Fintype.card (Fin 4 → TorusSite N) : ℝ) * ε * (Fintype.card (TorusSite N) : ℝ)^2) *
        Real.exp ‖φ‖ := by
  refine ((iteratedFDeriv ℝ 4 H φ).le_opNorm _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
    (fun _ _ => norm_nonneg _) (fun i _ => by simp [Pi.norm_single]))).trans ?_
  exact stepA_derivBound_norm hr hε h4 φ

public theorem quartic_integrable (hr : 0 ≤ r) (hε : 0 ≤ ε) (hH : ContDiff ℝ 8 H)
    (h4 : DerivBound r 4 H ε) (xs : Fin 4 → TorusSite N) :
    Integrable (fun φ => derivEntry 4 H φ xs) (refLaw b m N ν t) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : TorusSite N => ℝ)
  let : IsGaussian (refLaw b m N ν t) := by
    change IsGaussian ((multivariateGaussian 0 (refCov b m N ν t)).map e)
    infer_instance
  exact (stepA_gaussian_tilt_deriv _ (entry_smooth hH xs (by decide)).continuous
    (B := (Fintype.card (Fin 4 → TorusSite N) : ℝ) * ε * (Fintype.card (TorusSite N) : ℝ)^2)
    (by positivity) (a := 1) (fun φ => by simpa only [one_mul] using quartic_growth hr hε h4 xs φ)).2.2

private theorem quartic_continuous (hs : ReferenceMatrices.contDiff.Stmt) (ht : 0 < t)
    (hr : 0 ≤ r) (hε : 0 ≤ ε) (hH : ContDiff ℝ 8 H) (h4 : DerivBound r 4 H ε)
    (xs : Fin 4 → TorusSite N) :
    ContinuousOn (fun u => refAvgDeriv b m N u t 4 H xs) (Set.Ioi 0) := by
  intro u hu
  exact (stepA_gaussian_precision_deriv (positive_near (b := b) (N := N) (m := m) ht hu)
    (inv_deriv (b := b) (m := m) (N := N) hs ht hu) (entry_smooth hH xs (by decide)).continuous
    (B := (Fintype.card (Fin 4 → TorusSite N) : ℝ) * ε * (Fintype.card (TorusSite N) : ℝ)^2)
    (by positivity) (a := 1)
    (fun φ => by simpa only [one_mul] using quartic_growth hr hε h4 xs φ)).continuousAt.continuousWithinAt

public theorem hessian_deriv_continuous (hs : ReferenceMatrices.contDiff.Stmt) (ht : 0 < t)
    (hr : 0 ≤ r) (hε : 0 ≤ ε) (hH : ContDiff ℝ 8 H) (h4 : DerivBound r 4 H ε) (x y : TorusSite N) :
    ContinuousOn (fun u => deriv (fun v => refAvgHessian b m N v t H x y) u) (Set.Ioi 0) := by
  have hc (i j : TorusSite N) := (cov_smooth (b := b) (m := m) hs i j ht).continuousOn_deriv_of_isOpen
      isOpen_Ioi (by simp)
  have he (i j : TorusSite N) := quartic_continuous (b := b) (m := m) hs ht hr hε hH h4
    (Fin.cons j (Fin.cons i ![x, y]))
  have hsum := continuousOn_finsetSum Finset.univ fun i _ =>
    continuousOn_finsetSum Finset.univ fun j _ => (hc i j).mul (he i j)
  refine ((continuousOn_const (c := (1 / 2 : ℝ))).mul hsum).congr ?_
  intro u hu
  exact (hessian_deriv (b := b) (m := m) hs ht hu hr hε hH h4 x y).deriv

end Phi44.Proofs.Fit
