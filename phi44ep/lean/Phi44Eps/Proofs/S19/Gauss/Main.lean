module

public import Phi44Eps.Statements.S19.BlockStatements
import Phi44Eps.Proofs.S19.Gauss.GaussSide
import Phi44Eps.Proofs.S19.Gauss.MainTerm
import Phi44Eps.Proofs.S19.Gauss.Matrices
import Phi44Eps.Proofs.S19.Gauss.TimeIntegral
import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Reduction to a Gaussian process (Lemma 19.6)

Paper `paper/phi44eps.tex`, lines 8350–8433 (`l.upper.gauss`). `main_term` writes `u'` as a vector that is not random minus `𝒯(𝒬₂ v̄)(h_r)` plus an error, and `gauss_side` compares `𝒯(𝒬₂ v̄)(h_r)` with `Ψ(k̃(0))`. The two errors are
`O(ε^{3/2} ρ⁻²) ‖v‖_h`, and `ρ ≥ ε^{1/10}`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Matrix

namespace Phi44Eps.Proofs

namespace GaussReduction

variable {B : UpperBlock} {C c : ℝ} {h : B.Fld} {b : B.Mat} {Ω : Type} {𝓕 : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} {k₀ Z : ℝ → Ω → B.Fld}

open scoped MatrixOrder in
/-- A square root of the mobility. (The private lemma of `S19/Transport/Martingale`.) -/
private theorem exists_factor {X : Type} [Fintype X] [DecidableEq X] {D : Matrix X X ℝ} (hD : D.PosSemidef) : ∃ b : Matrix X X ℝ, bᵀ * b = D := by
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD.nonneg
  exact ⟨b, by rw [hb, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]⟩

/-- The covariance `e^{-t𝒮} D 𝒮⁻¹` is symmetric. -/
private theorem covariance_symm (H : BlockBds C c B) (t : ℝ) (x y : TorusSite B.N) : (NormedSpace.exp (-t • B.S) * (B.D * B.S⁻¹)) x y = (NormedSpace.exp (-t • B.S) * (B.D * B.S⁻¹)) y x := by
  have hS := S_transpose H.contractive
  have h1 : (NormedSpace.exp (-t • B.S))ᵀ = NormedSpace.exp (-t • B.S) := by rw [← Matrix.exp_transpose, Matrix.transpose_smul, hS]
  have h2 : (B.D * B.S⁻¹)ᵀ = B.D * B.S⁻¹ := by rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hS, Transport.D_transpose H.contractive, inv_D_comm]
  have h3 : Commute (B.D * B.S⁻¹) (NormedSpace.exp (-t • B.S)) := (Commute.smul_right (((isConv_D B).mul (isConv_S B).inv).mul_comm (isConv_S B)) (-t)).exp_right
  have h4 : (NormedSpace.exp (-t • B.S) * (B.D * B.S⁻¹))ᵀ = NormedSpace.exp (-t • B.S) * (B.D * B.S⁻¹) := by rw [Matrix.transpose_mul, h1, h2, h3.eq]
  exact congrFun (congrFun h4 y) x

/-- The second process is the one of e.upper.eta. -/
private theorem isComparisonField (H : BlockBds C c B) (K : IsCoupling B h b 𝓕 P k₀ Z) : B.IsComparisonField (fun (t : ℝ≥0) ω => Z t ω) P := by
  have hP := K.prob
  have hL (t : ℝ) (x : TorusSite B.N) : MemLp (fun ω => Z t ω x) 2 P := (K.gaussian.hasGaussianLaw_eval (t, x)).memLp_two
  have hc (s t : ℝ) (x y : TorusSite B.N) : ∫ ω, Z s ω x * Z t ω y ∂P = cov[fun ω => Z s ω x, fun ω => Z t ω y; P] := by
    rw [covariance_eq_sub (hL s x) (hL t y), K.mean_zero, zero_mul, sub_zero]
    rfl
  refine ⟨fun t => K.measurable_Z t, K.gaussian.comp_right fun p : ℝ≥0 × TorusSite B.N => ((p.1 : ℝ), p.2), fun t x => K.mean_zero t x, fun t t' x y => ?_⟩
  rw [hc]
  rcases le_total (t : ℝ) t' with ht | ht
  · rw [K.covariance t t' ht, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht)]
  · rw [covariance_comm, K.covariance t' t ht, abs_of_nonneg (sub_nonneg.2 ht)]
    exact covariance_symm H _ y x

/-- `ε³ρ⁻⁴ ≤ ε^{21/10}`, since `ε ≤ ρ^{10}`. -/
private theorem eps_rho_le (H : BlockBds C c B) : B.ε ^ 3 / B.ρ ^ 4 ≤ (B.ε ^ (21 / 20 : ℝ)) ^ 2 := by
  have hε := H.eps_pos
  have hρ := H.rho_pos
  have h1 : B.ε ^ (2 / 5 : ℝ) ≤ B.ρ ^ 4 := by
    refine (Real.rpow_le_rpow hε.le H.eps_le_rho (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le, ← Real.rpow_natCast]
    norm_num
  have h2 : B.ε ^ 3 = B.ε ^ (13 / 5 : ℝ) * B.ε ^ (2 / 5 : ℝ) := by
    rw [← Real.rpow_add hε, ← Real.rpow_natCast]
    norm_num
  have h3 : (B.ε ^ (21 / 20 : ℝ)) ^ 2 = B.ε ^ (21 / 10 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    norm_num
  rw [div_le_iff₀ (by positivity), h2, h3]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hε H.eps_le (by norm_num)) h1 (by positivity) (by positivity)

/-- The constant of Lemma 19.6. -/
private noncomputable def finalConst (C c : ℝ) : ℝ := 1 + 2 * (mainConst C c + 16 * quadConst C c ^ 2)

private theorem mainConst_nonneg (hC : 1 ≤ C) : 0 ≤ mainConst C c := by
  rw [mainConst]
  positivity

/-- **The bound of Lemma 19.6.** -/
private theorem reduction_bound (H : BlockBds C c B) {J : B.Fld → B.Mat} (hJ : B.IsTransport h J) (hb : bᵀ * b = B.D) (K : IsCoupling B h b 𝓕 P k₀ Z) (v : B.Fld) :
    ∃ ubar : B.Fld, Integrable (fun ω => sqNorm (B.u' J v (k₀ 0 ω) - ubar + B.Ψ h v (Z 0 ω))) P ∧
      ∫ ω, sqNorm (B.u' J v (k₀ 0 ω) - ubar + B.Ψ h v (Z 0 ω)) ∂P ≤ (finalConst C c * B.ε ^ (21 / 20 : ℝ)) ^ 2 * B.normSq h v := by
  have hP := K.prob
  have hPo := Transport.isProbabilityMeasure_obs H.contractive h
  have hε := H.eps_pos
  have hρ := H.rho_pos
  have hN := normSq_nonneg h v
  obtain ⟨w, hw, h1⟩ := main_term H hJ hb v
  obtain ⟨R, r, hR, h2⟩ := gauss_side H hb K v
  have h2 := h2 w hw
  let g : B.Fld := (B.d • B.G 0) *ᵥ B.vbar v
  let T : TorusSite B.N → Lp ℝ 2 (B.obs h) := fun x => (memLp_quad_obs H h (qcoef B v x)).toLp + w x - ∑ y, B.S x y • w y
  let U : TorusSite B.N → Lp ℝ 2 (B.obs h) := fun x => (memLp_u' H hJ v x).toLp - Lp.const 2 (B.obs h) (g x)
  let E : TorusSite B.N → Lp ℝ 2 P := fun x => liftK K (U x) + R x
  have hE (x : TorusSite B.N) : E x =ᵐ[P] fun ω => (B.u' J v (k₀ 0 ω) - (g - r) + B.Ψ h v (Z 0 ω)) x := by
    have a5 : U x =ᵐ[B.obs h] fun k => B.u' J v k x - g x := by
      filter_upwards [Lp.coeFn_sub (memLp_u' H hJ v x).toLp (Lp.const 2 (B.obs h) (g x)), (memLp_u' H hJ v x).coeFn_toLp, Lp.coeFn_const 2 (B.obs h) (g x)] with k b1 b2 b3
      rw [b1, Pi.sub_apply, b2, b3, Function.const_apply]
    filter_upwards [Lp.coeFn_add (liftK K (U x)) (R x), coeFn_liftK K (U x), hR x, K.preserving_k.quasiMeasurePreserving.ae_eq_comp a5] with ω a1 a2 a3 a4
    have a6 : U x (k₀ 0 ω) = B.u' J v (k₀ 0 ω) x - g x := a4
    rw [a1, Pi.add_apply, a2, a3, a6]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hF (x : TorusSite B.N) : MemLp (fun ω => (B.u' J v (k₀ 0 ω) - (g - r) + B.Ψ h v (Z 0 ω)) x) 2 P := (Lp.memLp (E x)).ae_eq (hE x)
  have hEF (x : TorusSite B.N) : (hF x).toLp = E x := Lp.ext ((hF x).coeFn_toLp.trans (hE x).symm)
  refine ⟨g - r, integrable_finsetSum _ fun x _ => (hF x).integrable_sq, ?_⟩
  rw [← sum_norm_toLp_sq hF]
  have h3 (x : TorusSite B.N) : ‖(hF x).toLp‖ ^ 2 ≤ 2 * ‖U x + T x‖ ^ 2 + 2 * ‖liftK K (T x) - R x‖ ^ 2 := by
    have e : (hF x).toLp = liftK K (U x + T x) - (liftK K (T x) - R x) := by
      rw [hEF, map_add]
      simp only [E]
      abel
    have h4 : ‖(hF x).toLp‖ ≤ ‖U x + T x‖ + ‖liftK K (T x) - R x‖ := by
      rw [e]
      exact (norm_sub_le _ _).trans_eq (by rw [LinearIsometry.norm_map])
    refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans ?_
    linarith [sq_nonneg (‖U x + T x‖ - ‖liftK K (T x) - R x‖), (by ring : (‖U x + T x‖ + ‖liftK K (T x) - R x‖) ^ 2 + (‖U x + T x‖ - ‖liftK K (T x) - R x‖) ^ 2 = 2 * ‖U x + T x‖ ^ 2 + 2 * ‖liftK K (T x) - R x‖ ^ 2)]
  have hq : 0 ≤ mainConst C c + 16 * quadConst C c ^ 2 := add_nonneg (mainConst_nonneg H.one_le_C) (by positivity)
  have h5 : (2 * (B.ρ / 2)⁻¹) ^ 2 * ((quadConst C c * (B.ε ^ 2 / B.ρ)) ^ 2 * B.normSq h v) ≤ 16 * quadConst C c ^ 2 * (B.ε ^ 3 / B.ρ ^ 4) * B.normSq h v := by
    have h6 : B.ε ^ 4 ≤ B.ε ^ 3 := pow_le_pow_of_le_one hε.le H.eps_le (by norm_num)
    calc _ = 16 * quadConst C c ^ 2 * (B.ε ^ 4 / B.ρ ^ 4) * B.normSq h v := by
          rw [inv_div]
          ring
      _ ≤ _ := by gcongr
  calc ∑ x, ‖(hF x).toLp‖ ^ 2 ≤ 2 * ∑ x, ‖U x + T x‖ ^ 2 + 2 * ∑ x, ‖liftK K (T x) - R x‖ ^ 2 := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_le_sum fun x _ => h3 x
    _ ≤ 2 * (mainConst C c * (B.ε ^ 3 / B.ρ ^ 4) * B.normSq h v) + 2 * (16 * quadConst C c ^ 2 * (B.ε ^ 3 / B.ρ ^ 4) * B.normSq h v) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 zero_le_two) (mul_le_mul_of_nonneg_left (h2.trans h5) zero_le_two)
    _ = 2 * (mainConst C c + 16 * quadConst C c ^ 2) * (B.ε ^ 3 / B.ρ ^ 4) * B.normSq h v := by ring
    _ ≤ finalConst C c ^ 2 * (B.ε ^ (21 / 20 : ℝ)) ^ 2 * B.normSq h v := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (eps_rho_le H) (by positivity) (sq_nonneg _)) hN
        rw [finalConst]
        nlinarith
    _ = _ := by rw [mul_pow]

end GaussReduction

open GaussReduction

/-- **Lemma 19.6, Reduction to a Gaussian field** (`Phi44Eps.GaussianReduction.Stmt`, `l.upper.gauss`). -/
theorem gaussianReduction : Phi44Eps.GaussianReduction.Stmt := by
  refine forUpperConstants_of_bds fun C₀ c₀ hC₀ _ => ⟨finalConst C₀ c₀, ?_, fun B H h J hJ v => ?_⟩
  · have h1 := mainConst_nonneg (c := c₀) hC₀
    rw [finalConst]
    positivity
  · obtain ⟨b, hb⟩ := exists_factor (Transport.D_posDef H.contractive).posSemidef
    obtain ⟨Ω, 𝓕, mΩ, P, k₀, Z, K⟩ := exists_coupling H h hb
    obtain ⟨ubar, h1, h2⟩ := reduction_bound H hJ hb K v
    exact ⟨Ω, mΩ, P, k₀ 0, fun t => Z t, ubar, K.prob, K.law 0, isComparisonField H K, h1, h2, integrableOn_Ymean H h v, fun t x => condExp_Y H K v t t.2 x⟩

end Phi44Eps.Proofs
