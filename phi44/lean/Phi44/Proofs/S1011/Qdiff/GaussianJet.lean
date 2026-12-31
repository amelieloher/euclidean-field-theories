module

public import Phi44.Proofs.S1011.Qdiff.GaussianPath
public import Phi44.Defs.S8a.Growth
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S7b.Ord5.GaussianMean
import Phi44.Proofs.S8a.StepA.JetGrowth
import Phi44.Proofs.S8a.StepA.GaussianTilt
import Mathlib.Tactic.Ring

/-! Gaussian averaging of the fourth, sixth and eighth jets
(paper lines 3656–3658). -/

open Filter Matrix MeasureTheory ProbabilityTheory Finset

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
variable {C D : Matrix (TorusSite N) (TorusSite N) ℝ}

/-- Integrating the growing envelope removes its growth factor while
preserving the entire spatial rate. -/
private theorem qdiff_integral_growth {C : Matrix (TorusSite N) (TorusSite N) ℝ} {r B : ℝ} (hr : 0 < r)
    (hC : C.PosDef) (hB : ∀ u, C u u ≤ B)
    {k : ℕ} (xs : Fin k → TorusSite N) :
    Integrable (envGrowth r 1 xs) (qdiffGaussian C) ∧
    (∫ φ, envGrowth r 1 xs φ ∂qdiffGaussian C) ≤
      (2 * Real.exp (B / 2) * convexExpMass r) * env r 1 xs := by
  let μ := qdiffGaussian C
  let Q : ℝ := 2 * Real.exp (B / 2)
  let a (z : TorusSite N) := Real.exp (-r * ∑ i, torusDist z (xs i))
  let w (z u : TorusSite N) := Real.exp (-r * torusDist z u)
  have he (u : TorusSite N) : Integrable (fun φ => Real.exp |φ u|) μ ∧
      (∫ φ, Real.exp |φ u| ∂μ) ≤ Q := by
    simpa only [qdiffGaussian, WithLp.toLp_zero, Pi.zero_apply, abs_zero, Real.exp_zero, mul_one, μ, Q]
      using ordFive_gaussian_abs_exp 0 C hC.posSemidef u (hB u)
  have hz (z : TorusSite N) (u : TorusSite N) :
      Integrable (fun φ => w z u * Real.exp |φ u|) μ := (he u).1.const_mul _
  have hs (z : TorusSite N) :
      Integrable (fun φ => ∑ u, w z u * Real.exp |φ u|) μ :=
    integrable_finsetSum _ (fun u _ => hz z u)
  have hg : envGrowth r 1 xs = fun φ => ∑ z, a z * ∑ u, w z u * Real.exp |φ u| := by
    funext φ
    simp only [envGrowth, Pi.one_apply, one_mul, Real.exp_add, a, w]
  rw [hg]
  refine ⟨integrable_finsetSum _ (fun z _ => (hs z).const_mul _), ?_⟩
  rw [integral_finsetSum _ (fun z _ => (hs z).const_mul _)]
  simp only [env, Pi.one_apply, one_mul]
  change (∑ z, ∫ φ, a z * (∑ u, w z u * Real.exp |φ u|) ∂μ) ≤
    Q * convexExpMass r * ∑ z, a z
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [integral_const_mul, integral_finsetSum _ (fun u _ => hz z u)]
  calc
    _ ≤ a z * ∑ u, w z u * Q := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) (Real.exp_nonneg _)
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (he u).2 (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, mul_comm (Q * convexExpMass r)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      rw [mul_comm Q]
      exact mul_le_mul_of_nonneg_right (convex_sum_exp r hr z) (by positivity)

private theorem qdiff_regular_entry {k : ℕ} (hH : IsRegularEnergy H) (hk : 2 ≤ k) :
    ∃ B ≥ 0, ∀ φ xs, |derivEntry k H φ xs| ≤ B := by
  obtain ⟨B, hB⟩ := hH.2.2.2 k hk
  refine ⟨max B 0, le_max_right _ _, fun φ xs => ?_⟩
  rw [← Real.norm_eq_abs]
  exact ((iteratedFDeriv ℝ k H φ).le_opNorm _).trans <|
    (mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun i _ => by simp [Pi.norm_single]))).trans <| (hB φ).trans (le_max_left _ _)

private theorem qdiff_envGrowth_zero {k : ℕ} (xs : Fin k → TorusSite N) (φ : TorusField N) :
    1 ≤ envGrowth 0 1 xs φ := by
  simp only [envGrowth, Pi.one_apply, neg_zero, zero_mul, Real.exp_zero, one_mul, zero_add]
  have h (u : TorusSite N) : 1 ≤ Real.exp |φ u| := Real.one_le_exp_iff.mpr (abs_nonneg _)
  have he : 1 ≤ ∑ u : TorusSite N, Real.exp |φ u| :=
    (h 0).trans (single_le_sum (f := fun u => Real.exp |φ u|) (fun _ _ => Real.exp_nonneg _) (mem_univ (0 : TorusSite N)))
  exact he.trans (single_le_sum (fun _ _ => zero_le_one.trans he) (mem_univ (0 : TorusSite N)))

private theorem qdiff_regular_growth {k : ℕ} (hH : IsRegularEnergy H) (hk : 2 ≤ k)
    (xs : Fin k → TorusSite N) :
    let F := fun ψ => derivEntry k H ψ xs
    ContDiff ℝ 2 F ∧ ∃ B ≥ 0,
      (∀ φ, ‖F φ‖ ≤ B * Real.exp ‖φ‖) ∧
      (∀ φ, ‖fderiv ℝ F φ‖ ≤ B * Real.exp ‖φ‖) ∧
      (∀ φ, ‖iteratedFDeriv ℝ 2 F φ‖ ≤ B * Real.exp ‖φ‖) := by
  obtain ⟨B₀, hB₀, b₀⟩ := qdiff_regular_entry hH hk
  obtain ⟨B₁, hB₁, b₁⟩ := qdiff_regular_entry hH (show 2 ≤ k + 1 by omega)
  obtain ⟨B₂, hB₂, b₂⟩ := qdiff_regular_entry hH (show 2 ≤ k + 2 by omega)
  let A := B₀ + B₁ + B₂
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have he {j : ℕ} {B : ℝ} (hB : B ≤ A) (h : ∀ φ ys, |derivEntry j H φ ys| ≤ B) :
      DerivBound 0 j H A := fun φ ys =>
    ((h φ ys).trans hB).trans (le_mul_of_one_le_right hA (qdiff_envGrowth_zero ys φ))
  exact stepA_jet_through_two le_rfl hA (contDiff_infty.mp hH.1 _) (he (by dsimp [A]; linarith) b₀)
    (he (by dsimp [A]; linarith) b₁) (he (by dsimp [A]; linarith) b₂) xs

/-- Each higher jet is integrable under every finite Gaussian reference law.
The admissible energy is smooth and every jet of order at least two is bounded. -/
public theorem qdiff_integrable_jet {k : ℕ} (hH : IsRegularEnergy H) (hk : 2 ≤ k)
    (xs : Fin k → TorusSite N) :
    Integrable (fun φ => derivEntry k H φ xs) (qdiffGaussian C) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : TorusSite N => ℝ)
  let : IsGaussian (qdiffGaussian C) := by
    change IsGaussian ((multivariateGaussian 0 C).map e)
    infer_instance
  obtain ⟨hc, B, hB, h₀, _, _⟩ := qdiff_regular_growth hH hk xs
  exact (stepA_gaussian_tilt_deriv _ hc.continuous hB (a := 1)
    (by simpa only [one_mul] using h₀)).2.2

private theorem qdiff_env_sum {r : ℝ} (hr : 0 < r) {k : ℕ} (xs : Fin k → TorusSite N) :
    ∑ y, env r 1 (Fin.cons y xs) ≤ convexExpMass r * env r 1 xs := by
  simp only [env, Pi.one_apply, one_mul, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    mul_add, Real.exp_add, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun z _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (convex_sum_exp r hr z) (Real.exp_nonneg _)

private theorem qdiff_env_sum_two {r : ℝ} (hr : 0 < r) {k : ℕ} (xs : Fin k → TorusSite N) :
    ∑ x, ∑ y, env r 1 (Fin.cons y (Fin.cons x xs)) ≤ convexExpMass r ^ 2 * env r 1 xs := by
  calc
    _ ≤ ∑ x, convexExpMass r * env r 1 (Fin.cons x xs) :=
      sum_le_sum fun x _ => qdiff_env_sum hr _
    _ ≤ _ := by
      rw [← mul_sum, pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left (qdiff_env_sum hr xs) (convexExpMass_pos hr).le

private theorem qdiff_jet_compare {k : ℕ} (hH : IsRegularEnergy H) (hk : 2 ≤ k)
    (hC : C.PosDef) (hD : D.PosDef)
    {r E δ : ℝ} (hr : 0 < r) (hE : 0 ≤ E) (hδ : 0 ≤ δ)
    (hCD : ∀ x y, |D x y - C x y| ≤ δ)
    (hnext : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ xs : Fin (k + 2) → TorusSite N,
      |∫ φ, derivEntry (k + 2) H φ xs ∂qdiffGaussian (qdiffCovariance C D s)| ≤
        E * env r 1 xs) (xs : Fin k → TorusSite N) :
    |(∫ φ, derivEntry k H φ xs ∂qdiffGaussian D) -
      ∫ φ, derivEntry k H φ xs ∂qdiffGaussian C| ≤
      2 * (δ * E * convexExpMass r ^ 2) * env r 1 xs := by
  obtain ⟨hf, B, hB, b₀, b₁, b₂⟩ := qdiff_regular_growth hH hk xs
  have hH' : ContDiff ℝ (k + 2 : ℕ) H := contDiff_infty.mp hH.1 _
  refine (qdiff_gaussian_compare hC hD hf hB (a := 1)
    (by simpa only [one_mul] using b₀) (by simpa only [one_mul] using b₁)
    (by simpa only [one_mul] using b₂) (E := δ * E * convexExpMass r ^ 2 * env r 1 xs) ?_).trans_eq (by ring)
  intro s hs
  simp only [stepA_jet_hessian hH']
  calc
    _ ≤ ∑ x, ∑ y, δ * (E * env r 1 (Fin.cons y (Fin.cons x xs))) := by
      refine (abs_sum_le_sum_abs ..).trans <| sum_le_sum fun x _ => ?_
      refine (abs_sum_le_sum_abs ..).trans <| sum_le_sum fun y _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hCD x y) (hnext s hs _) (abs_nonneg _) hδ
    _ = (δ * E) * ∑ x, ∑ y, env r 1 (Fin.cons y (Fin.cons x xs)) := by
      simp only [mul_assoc, ← mul_sum]
    _ ≤ _ := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (qdiff_env_sum_two hr xs) (mul_nonneg hδ hE)

private theorem qdiff_eighth_average (hH : IsRegularEnergy H) (hC : C.PosDef)
    {r A V : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hV : ∀ u, C u u ≤ V)
    (h8 : DerivBound r 8 H A) (xs : Fin 8 → TorusSite N) :
    |∫ φ, derivEntry 8 H φ xs ∂qdiffGaussian C| ≤
      A * (2 * Real.exp (V / 2) * convexExpMass r) * env r 1 xs := by
  obtain ⟨hi, hI⟩ := qdiff_integral_growth hr hC hV xs
  have hf := qdiff_integrable_jet (C := C) hH (by decide : 2 ≤ 8) xs
  calc
    _ ≤ ∫ φ, |derivEntry 8 H φ xs| ∂qdiffGaussian C := abs_integral_le_integral_abs
    _ ≤ ∫ φ, A * envGrowth r 1 xs φ ∂qdiffGaussian C :=
      integral_mono hf.abs (hi.const_mul A) fun φ => h8 φ xs
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hI hA

omit [NeZero N] in
private theorem qdiff_covariance_diag {V s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hC : ∀ u, C u u ≤ V) (hD : ∀ u, D u u ≤ V) :
    ∀ u, qdiffCovariance C D s u u ≤ V := by
  intro u
  simp only [qdiffCovariance, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    _ ≤ (1 - s) * V + s * V := add_le_add
      (mul_le_mul_of_nonneg_left (hC u) (sub_nonneg.mpr hs.2))
      (mul_le_mul_of_nonneg_left (hD u) hs.1)
    _ = _ := by ring

/-- Move a fourth jet average between two reference covariances. The
sixth-order average at the first covariance and the eighth-order growth
bound suffice, as in the two applications of the insertion formula. -/
public theorem qdiff_fourth_average (hH : IsRegularEnergy H) (hC : C.PosDef) (hD : D.PosDef)
    {r A V δ L : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hL : δ ≤ L)
    (hCV : ∀ u, C u u ≤ V) (hDV : ∀ u, D u u ≤ V)
    (hCD : ∀ x y, |D x y - C x y| ≤ δ)
    (h6 : ∀ xs : Fin 6 → TorusSite N,
      |∫ φ, derivEntry 6 H φ xs ∂qdiffGaussian C| ≤ A * env r 1 xs)
    (h8 : DerivBound r 8 H A) (xs : Fin 4 → TorusSite N) :
    |(∫ φ, derivEntry 4 H φ xs ∂qdiffGaussian D) -
      ∫ φ, derivEntry 4 H φ xs ∂qdiffGaussian C| ≤
      (2 * convexExpMass r ^ 2 *
        (1 + 2 * L * (2 * Real.exp (V / 2) * convexExpMass r) * convexExpMass r ^ 2)) *
        A * δ * env r 1 xs := by
  let S := convexExpMass r
  let B := 2 * Real.exp (V / 2) * S
  have hS : 0 < S := convexExpMass_pos hr
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hL₀ : 0 ≤ L := hδ.trans hL
  let E := A * (1 + 2 * L * B * S ^ 2)
  have hseg (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (ys : Fin 6 → TorusSite N) :
      |∫ φ, derivEntry 6 H φ ys ∂qdiffGaussian (qdiffCovariance C D s)| ≤ E * env r 1 ys := by
    let T := qdiffCovariance C D s
    have hT : T.PosDef := qdiff_covariance_pos hC hD hs
    have hTV : ∀ u, T u u ≤ V := qdiff_covariance_diag hs hCV hDV
    have hCT (x y : TorusSite N) : |T x y - C x y| ≤ L := by
      have hh : T x y - C x y = s * (D x y - C x y) := by
        simp only [T, qdiffCovariance, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hh, abs_mul, abs_of_nonneg hs.1]
      exact ((mul_le_mul_of_nonneg_left (hCD x y) hs.1).trans
        (mul_le_of_le_one_left hδ hs.2)).trans hL
    have hstep := qdiff_jet_compare (k := 6) hH (by decide) hC hT hr
      (mul_nonneg hA hB) hL₀ hCT
      (fun t ht zs => qdiff_eighth_average hH (qdiff_covariance_pos hC hT ht) hr hA
        (qdiff_covariance_diag ht hCV hTV) h8 zs) ys
    let u := ∫ φ, derivEntry 6 H φ ys ∂qdiffGaussian T
    let v := ∫ φ, derivEntry 6 H φ ys ∂qdiffGaussian C
    change |u| ≤ _
    rw [show u = (u - v) + v by ring]
    exact ((abs_add_le ..).trans (add_le_add hstep (h6 ys))).trans_eq (by dsimp only [E, S, B]; ring)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  refine (qdiff_jet_compare (k := 4) hH (by decide) hC hD hr hE hδ hCD hseg xs).trans_eq ?_
  dsimp only [E, S, B]
  ring

end Phi44.Proofs
