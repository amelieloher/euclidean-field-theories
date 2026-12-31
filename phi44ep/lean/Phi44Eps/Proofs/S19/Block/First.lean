module

public import Phi44Eps.Proofs.S19.Gauss.MainTerm
public import Phi44Eps.Proofs.S19.Gauss.Weights
import Phi44Eps.Proofs.S19.BlockBounds.Weights
import Phi44Eps.Proofs.S19.Gauss.Energy
import Phi44Eps.Proofs.S19.Gauss.Matrices
import Phi44Eps.Proofs.S19.Transport.Block
import Phi44Eps.Proofs.S19.Transport.Martingale
import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Moments.Variance

/-!
# The first order: `v̄` and `u`

Paper `paper/phi44eps.tex`, e.upper.first (line 8344) and the end of the proof of Proposition 19.4 (lines 8531–8536).
* `sum_weight_vplus`: `v₊ = ρ𝒮⁻¹|v|` in all the norms with weights.
* `first_order`: `|u - d_r G_r v̄|² ≤ C (ε/ρ)² ‖v‖_h²`.
* `vbar_le`: `|v̄|² ≤ |u|² + C ρ ‖v‖_h²`, since `ε ≤ ρ^{10}`.
-/

public section

open Finset MeasureTheory
open scoped Matrix ENNReal

namespace Phi44Eps.Proofs.BlockVar

open GaussReduction

variable {B : UpperBlock} {C c : ℝ} {h : B.Fld} {J : B.Fld → B.Mat}

theorem sqNorm_nonneg {N : ℕ} [NeZero N] (f : TorusField N) : 0 ≤ sqNorm f := sum_nonneg fun _ _ => sq_nonneg _

/-- `v₊` in the norms with the weights `w^m`, `m ≤ 40` (e.upper.conv and e.upper.mass). -/
theorem sum_weight_vplus (H : BlockBds C c B) (h v : B.Fld) {m : ℕ} (hm : m ≤ 40) : ∑ x, B.w h x ^ m * vplus B v x ^ 2 ≤ (wtConst c * C) ^ 2 * ∑ x, B.w h x ^ m * v x ^ 2 := by
  have h1 := BlockWeights.sum_conv_sq_le (ε := B.ε) H.R_pos h (fun x => B.ρ * B.S⁻¹ x 0) (fun z => |v z|) hm
  have h2 (x : TorusSite B.N) : ∑ y, B.ρ * B.S⁻¹ (x - y) 0 * |v y| = vplus B v x := by
    simp only [vplus, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, mul_sum]
    exact sum_congr rfl fun y _ => by rw [(isConv_S B).inv x y, mul_assoc]
  have h0 (x : TorusSite B.N) : 0 ≤ torusNorm x / B.R := by
    have := BlockWeights.one_le_dist H.R_pos x
    unfold BlockWeights.dist at this
    linarith
  have h3 : ∑ x, |B.ρ * B.S⁻¹ x 0| * BlockWeights.dist B.R x ^ 20 ≤ wtConst c * C := by
    calc _ ≤ ∑ x, wtConst c * B.ρ * (B.S⁻¹ x 0 * Real.exp (c * torusNorm x / B.R)) := sum_le_sum fun x _ => by
          have h4 := weight_le_exp H.c_pos (h0 x) (m := 20) (by norm_num)
          rw [← mul_div_assoc] at h4
          rw [abs_of_nonneg (mul_nonneg H.rho_nonneg (H.inv_nonneg x 0))]
          exact (mul_le_mul_of_nonneg_left h4 (mul_nonneg H.rho_nonneg (H.inv_nonneg x 0))).trans_eq (by ring)
      _ ≤ wtConst c * B.ρ * (C / B.ρ) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left H.S_moment (mul_nonneg (zero_le_one.trans (one_le_wtConst H.c_pos)) H.rho_nonneg)
      _ = _ := by
          have := H.rho_pos.ne'
          field_simp
  simp only [h2, sq_abs] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (pow_nonneg (zero_le_one.trans (BlockWeights.one_le_dist H.R_pos x)) _)) h3 2) ?_)
  exact sum_nonneg fun x _ => mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_w H h x)) m) (sq_nonneg _)

/-- `|v₊|² ≤ C|v|²`. -/
theorem sqNorm_vplus (H : BlockBds C c B) (v : B.Fld) : sqNorm (vplus B v) ≤ (wtConst c * C) ^ 2 * sqNorm v := by
  have h1 := sum_weight_vplus H 0 v (Nat.zero_le 40)
  simp only [pow_zero, one_mul] at h1
  exact h1

theorem sqNorm_le_normSq (H : BlockBds C c B) (h v : B.Fld) : sqNorm v ≤ B.normSq h v :=
  sum_le_sum fun x _ => le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (one_le_w H h x))

theorem sqNorm_vbar_le (H : BlockBds C c B) (h v : B.Fld) : sqNorm (B.vbar v) ≤ (wtConst c * C) ^ 2 * B.normSq h v := by
  refine le_trans (sum_le_sum fun x _ => ?_) ((sqNorm_vplus H v).trans (mul_le_mul_of_nonneg_left (sqNorm_le_normSq H h v) (sq_nonneg _)))
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_vbar_le H v x) 2

/-- `d_r G_r v̄`, which is close to `u'` and to `u`. -/
@[expose] noncomputable def lead (B : UpperBlock) (v : B.Fld) : B.Fld := (B.d • B.G 0) *ᵥ B.vbar v

/-- `E|𝒬₂(h_r) v̄|² ≤ C ε² ‖v‖_h²`. -/
private theorem integral_Q₂_le (H : BlockBds C c B) (h v : B.Fld) : ∫ k, sqNorm (B.Q₂ k *ᵥ B.vbar v) ∂B.obs h ≤ 4 * C ^ 2 * (wtConst c * C) ^ 2 * B.ε ^ 2 * B.normSq h v := by
  have hC := zero_le_one.trans H.one_le_C
  have hε := H.eps_pos
  have h1 (k : B.Fld) : sqNorm (B.Q₂ k *ᵥ B.vbar v) ≤ 4 * C * B.ε ^ 2 * ∑ y, B.wr k y ^ 40 * vplus B v y ^ 2 := by
    have hm {p : ℕ} (hp : p ≤ 40) : ∑ y, B.wr k y ^ p * B.vbar v y ^ 2 ≤ ∑ y, B.wr k y ^ 40 * vplus B v y ^ 2 := by
      refine sum_le_sum fun y _ => mul_le_mul (pow_le_pow_right₀ (one_le_wr H k y) hp) ?_ (sq_nonneg _) (pow_nonneg (zero_le_one.trans (one_le_wr H k y)) _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_vbar_le H v y) 2
    have hS : 0 ≤ ∑ y, B.wr k y ^ 40 * vplus B v y ^ 2 := sum_nonneg fun y _ => mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_wr H k y)) _) (sq_nonneg _)
    have e : B.Q₂ k *ᵥ B.vbar v = B.Q k *ᵥ B.vbar v - (B.Q k - B.Q₂ k) *ᵥ B.vbar v := by rw [← Matrix.sub_mulVec, sub_sub_cancel]
    have h2 : sqNorm (B.Q₂ k *ᵥ B.vbar v) ≤ 2 * sqNorm (B.Q k *ᵥ B.vbar v) + 2 * sqNorm ((B.Q k - B.Q₂ k) *ᵥ B.vbar v) := by
      rw [e]
      simp only [sqNorm, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      simp only [Pi.sub_apply]
      linarith [sq_nonneg ((B.Q k *ᵥ B.vbar v) x + ((B.Q k - B.Q₂ k) *ᵥ B.vbar v) x), (by ring : ((B.Q k *ᵥ B.vbar v) x - ((B.Q k - B.Q₂ k) *ᵥ B.vbar v) x) ^ 2 + ((B.Q k *ᵥ B.vbar v) x + ((B.Q k - B.Q₂ k) *ᵥ B.vbar v) x) ^ 2 =
        2 * (B.Q k *ᵥ B.vbar v) x ^ 2 + 2 * ((B.Q k - B.Q₂ k) *ᵥ B.vbar v) x ^ 2)]
    have h3 : B.ε ^ 4 ≤ B.ε ^ 2 := pow_le_pow_of_le_one hε.le H.eps_le (by norm_num)
    have h4 := (H.Q_row k (B.vbar v)).trans (mul_le_mul_of_nonneg_left (hm (p := 16) (by norm_num)) (by positivity))
    have h5 := (H.Q_sub k (B.vbar v)).trans (mul_le_mul (mul_le_mul_of_nonneg_left h3 hC) (hm (p := 32) (by norm_num)) (sum_nonneg fun y _ => mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_wr H k y)) _) (sq_nonneg _)) (by positivity))
    linarith
  have i1 (y : TorusSite B.N) : Integrable (fun k => B.wr k y ^ 40 * vplus B v y ^ 2) (B.obs h) := (H.size_integrable h y).mul_const _
  refine (integral_mono_of_nonneg (ae_of_all _ fun k => sqNorm_nonneg _) ((integrable_finsetSum _ fun y _ => i1 y).const_mul _) (ae_of_all _ h1)).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun y _ => i1 y]
  have h6 : ∑ y, ∫ k, B.wr k y ^ 40 * vplus B v y ^ 2 ∂B.obs h ≤ C * ((wtConst c * C) ^ 2 * B.normSq h v) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (normSq_vplus H h v) hC)
    rw [UpperBlock.normSq, mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [integral_mul_const, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (H.size_le h y) (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq (by ring)

/-- The constant of `first_order`. -/
@[expose] noncomputable def firstConst (C c : ℝ) : ℝ := 2 * mainConst C c + 32 * C ^ 2 * (wtConst c * C) ^ 2

theorem firstConst_nonneg (hC : 1 ≤ C) : 0 ≤ firstConst C c := by
  unfold firstConst mainConst
  positivity

open scoped MatrixOrder in
/-- A square root of the mobility. (The private lemma of `S19/Transport/Martingale`.) -/
private theorem exists_factor {X : Type} [Fintype X] [DecidableEq X] {D : Matrix X X ℝ} (hD : D.PosSemidef) : ∃ b : Matrix X X ℝ, bᵀ * b = D := by
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hD.nonneg
  exact ⟨b, by rw [hb, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]⟩

/-- `E|u' - d_r G_r v̄|² ≤ C (ε/ρ)² ‖v‖_h²`: the first half of e.upper.first. -/
private theorem integral_first_le (H : BlockBds C c B) (hJ : B.IsTransport h J) (v : B.Fld) :
    (∀ x, MemLp (fun k => B.u' J v k x - lead B v x) 2 (B.obs h)) ∧ ∫ k, sqNorm (fun x => B.u' J v k x - lead B v x) ∂B.obs h ≤ firstConst C c * (B.ε ^ 2 / B.ρ ^ 2) * B.normSq h v := by
  have hP := Transport.isProbabilityMeasure_obs H.contractive h
  have hρ := H.rho_pos
  have hε := H.eps_pos
  have hN := normSq_nonneg h v
  obtain ⟨b, hb⟩ := exists_factor (Transport.D_posDef H.contractive).posSemidef
  let f : TorusSite B.N → Lp ℝ 2 (B.obs h) := fun x => (memLp_quad_obs H h (qcoef B v x)).toLp
  obtain ⟨w, hw, h1⟩ := main_term H hJ hb v
  obtain ⟨w', -, hw', -, h2⟩ := exists_resolvent H hb h f
  obtain rfl : w = w' := funext fun x => (hw x).2.trans (hw' x).2.symm
  let T : TorusSite B.N → Lp ℝ 2 (B.obs h) := fun x => f x + w x - ∑ y, B.S x y • w y
  have hc (x : TorusSite B.N) : MemLp (fun _ : B.Fld => lead B v x) 2 (B.obs h) := memLp_const _
  have hF (x : TorusSite B.N) : MemLp (fun k => B.u' J v k x - lead B v x) 2 (B.obs h) := (memLp_u' H hJ v x).sub (hc x)
  refine ⟨hF, ?_⟩
  have e1 (x : TorusSite B.N) : (hF x).toLp = (memLp_u' H hJ v x).toLp - Lp.const 2 (B.obs h) (lead B v x) := MemLp.toLp_sub (memLp_u' H hJ v x) (hc x)
  rw [← sum_norm_toLp_sq (f := fun k x => B.u' J v k x - lead B v x) hF]
  have h3 (x : TorusSite B.N) : ‖(hF x).toLp‖ ^ 2 ≤ 2 * ‖(hF x).toLp + T x‖ ^ 2 + 2 * ‖T x‖ ^ 2 := by
    have h4 : ‖(hF x).toLp‖ ≤ ‖(hF x).toLp + T x‖ + ‖T x‖ := by simpa using norm_sub_le ((hF x).toLp + T x) (T x)
    refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans ?_
    linarith [sq_nonneg (‖(hF x).toLp + T x‖ - ‖T x‖), (by ring : (‖(hF x).toLp + T x‖ + ‖T x‖) ^ 2 + (‖(hF x).toLp + T x‖ - ‖T x‖) ^ 2 = 2 * ‖(hF x).toLp + T x‖ ^ 2 + 2 * ‖T x‖ ^ 2)]
  have h5 : ∑ x, ‖f x‖ ^ 2 ≤ 4 * C ^ 2 * (wtConst c * C) ^ 2 * B.ε ^ 2 * B.normSq h v := by
    refine (sum_norm_toLp_sq (f := fun k x => quad (qcoef B v x) k) fun x => memLp_quad_obs H h (qcoef B v x)).trans_le (le_trans (le_of_eq ?_) (integral_Q₂_le H h v))
    exact integral_congr_ae (ae_of_all _ fun k => congrArg sqNorm (funext fun x => (Q₂_mulVec B v k x).symm))
  have h6 : ∑ x, ‖(hF x).toLp + T x‖ ^ 2 ≤ mainConst C c * (B.ε ^ 2 / B.ρ ^ 2) * B.normSq h v := by
    simp only [e1]
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ?_) hN)
    · have h7 : B.ε ≤ B.ρ ^ 2 := H.eps_le_rho.trans (pow_le_pow_of_le_one hρ.le H.rho_le_one (by norm_num))
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc B.ε ^ 3 * B.ρ ^ 2 = B.ε ^ 2 * B.ρ ^ 2 * B.ε := by ring
        _ ≤ B.ε ^ 2 * B.ρ ^ 2 * B.ρ ^ 2 := by gcongr
        _ = _ := by ring
    · have := H.one_le_C
      unfold mainConst
      positivity
  calc _ ≤ 2 * ∑ x, ‖(hF x).toLp + T x‖ ^ 2 + 2 * ∑ x, ‖T x‖ ^ 2 := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_le_sum fun x _ => h3 x
    _ ≤ 2 * (mainConst C c * (B.ε ^ 2 / B.ρ ^ 2) * B.normSq h v) + 2 * ((B.ρ / 2)⁻¹ ^ 2 * (4 * C ^ 2 * (wtConst c * C) ^ 2 * B.ε ^ 2 * B.normSq h v)) := by
        have := h2.trans (mul_le_mul_of_nonneg_left h5 (sq_nonneg _))
        linarith
    _ = _ := by
        rw [firstConst, inv_div, div_pow]
        ring

/-- `|E X - a|² ≤ E|X - a|²`. -/
private theorem sq_integral_le {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {X : E → ℝ} (hX : MemLp X 2 μ) : (∫ k, X k ∂μ) ^ 2 ≤ ∫ k, X k ^ 2 ∂μ := by
  have h1 := ProbabilityTheory.variance_nonneg X μ
  rw [ProbabilityTheory.variance_eq_sub hX] at h1
  exact sub_nonneg.1 h1

/-- **e.upper.first**, second half: `|u - d_r G_r v̄|² ≤ C (ε/ρ)² ‖v‖_h²`. -/
theorem first_order (H : BlockBds C c B) (hJ : B.IsTransport h J) (v : B.Fld) : sqNorm (B.u h v - lead B v) ≤ firstConst C c * (B.ε ^ 2 / B.ρ ^ 2) * B.normSq h v := by
  have hP := Transport.isProbabilityMeasure_obs H.contractive h
  obtain ⟨h1, h2⟩ := integral_first_le H hJ v
  refine le_trans ?_ h2
  simp only [sqNorm]
  rw [integral_finsetSum _ fun x _ => (h1 x).integrable_sq]
  refine sum_le_sum fun x _ => ?_
  obtain ⟨i1, e1⟩ := (transportMartingale B H.contractive h J hJ v).1 x
  refine le_trans (le_of_eq ?_) (sq_integral_le (h1 x))
  rw [integral_sub i1 (integrable_const _), e1, integral_const, probReal_univ, one_smul, Pi.sub_apply]

/-- The convexity of the square, for the weights `ρ` and `w`. (The private lemma of `S19/Transport/Martingale`.) -/
private theorem sq_convex {X : Type*} [Fintype X] {ρ : ℝ} {w : X → ℝ} (hρ : 0 ≤ ρ) (hw : ∀ y, 0 ≤ w y) (hs : ∑ y, w y = 1 - ρ) (a : ℝ) (c : X → ℝ) :
    (ρ * a + ∑ y, w y * c y) ^ 2 ≤ ρ * a ^ 2 + ∑ y, w y * c y ^ 2 := by
  set m := ρ * a + ∑ y, w y * c y with hm
  have h1 : 0 ≤ ρ * (a - m) ^ 2 + ∑ y, w y * (c y - m) ^ 2 := add_nonneg (mul_nonneg hρ (sq_nonneg _)) (Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (sq_nonneg _))
  have h2 : ∑ y, w y * (c y - m) ^ 2 = ∑ y, w y * c y ^ 2 - 2 * m * ∑ y, w y * c y + m ^ 2 * ∑ y, w y := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h3 : ∑ y, w y * c y = m - ρ * a := by rw [hm]; ring
  rw [h2, hs, h3] at h1
  linarith only [h1]

/-- `|v̄|² ≤ ρ|v|² + |d_r G_r v̄|²` (line 8532). -/
private theorem vbar_convex (H : BlockBds C c B) (v : B.Fld) : sqNorm (B.vbar v) ≤ B.ρ * sqNorm v + sqNorm (lead B v) := by
  have hB := H.contractive
  have hd := H.d_pos
  let K : B.Mat := B.d⁻¹ • B.D
  have hK0 (x y : TorusSite B.N) : 0 ≤ K x y := mul_nonneg (inv_nonneg.2 hd.le) (Transport.D_nonneg hB x y)
  have e1 : B.vbar v = B.ρ • v + K *ᵥ lead B v := by
    have h1 : B.S *ᵥ B.vbar v = B.ρ • v := by rw [UpperBlock.vbar, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ H.isUnit_S, Matrix.one_mulVec]
    have h2 : K * (B.d • B.G 0) = 1 - B.S := by rw [one_sub_S, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
    rw [lead, Matrix.mulVec_mulVec, h2, Matrix.sub_mulVec, Matrix.one_mulVec, h1, add_sub_cancel]
  have hr (x : TorusSite B.N) : ∑ y, K x y = 1 - B.ρ := by
    change ∑ y, B.d⁻¹ * B.D x y = _
    rw [← mul_sum, Transport.D_row_sum hB]
    field_simp
  have hcol (y : TorusSite B.N) : ∑ x, K x y = 1 - B.ρ := by
    change ∑ x, B.d⁻¹ * B.D x y = _
    rw [← mul_sum, Transport.D_col_sum hB]
    field_simp
  have h3 (x : TorusSite B.N) : B.vbar v x ^ 2 ≤ B.ρ * v x ^ 2 + ∑ y, K x y * lead B v y ^ 2 := by
    rw [e1]
    exact sq_convex H.rho_nonneg (hK0 x) (hr x) (v x) (lead B v)
  refine (sum_le_sum fun x _ => h3 x).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_comm]
  refine add_le_add_right (sum_le_sum fun y _ => ?_) _
  rw [← sum_mul, hcol]
  exact mul_le_of_le_one_left (sq_nonneg _) (by linarith [H.rho_nonneg])

/-- `|d_r G_r v̄|² ≤ 4|v̄|²`, since `y_r ≤ 2`. -/
theorem lead_le (H : BlockBds C c B) (hρ : B.ρ ≤ 1 / 2) (v : B.Fld) : sqNorm (lead B v) ≤ 4 * sqNorm (B.vbar v) := by
  have hB := H.contractive
  have hd := H.d_pos
  have hy : B.y ≤ 2 := by
    have h1 := hB.mass_lt
    by_contra h2
    nlinarith
  have h1 := BlockWeights.sum_mulVec_sq_le (ε := B.ε) H.R_pos 0 (M := B.d • B.G 0) (fun x y => congrArg (B.d * ·) (Transport.G_symm B 0 x y)) (k := 0) (K := 2) (by norm_num) (fun x => ?_) (B.vbar v)
  · simp only [mul_zero, pow_zero, one_mul] at h1
    exact h1.trans_eq (by norm_num [sqNorm])
  · simp only [pow_zero, one_mul, mul_one]
    refine le_trans (le_of_eq ?_) hy
    have h2 (y : TorusSite B.N) : |(B.d • B.G 0) x y| = B.d * B.G 0 0 (x - y) := by
      rw [Matrix.smul_apply, smul_eq_mul, abs_of_nonneg (mul_nonneg hd.le (Transport.G_nonneg hB 0 x y)), isConv_G B x y, Transport.G_symm]
    simp only [h2]
    rw [← mul_sum, UpperBlock.y]
    exact congrArg (B.d * ·) ((Equiv.subLeft x).sum_comp fun z => B.G 0 0 z)

/-- The constant of `vbar_le`. -/
@[expose] noncomputable def vbarConst (C c : ℝ) : ℝ := 1 + firstConst C c + 4 * (wtConst c * C) ^ 2

/-- **Comparison of `v̄` with `u`** (line 8535): `|v̄|² ≤ |u|² + C ρ ‖v‖_h²`. -/
theorem vbar_le (H : BlockBds C c B) (hJ : B.IsTransport h J) (hρ : B.ρ ≤ 1 / 2) (v : B.Fld) : sqNorm (B.vbar v) ≤ sqNorm (B.u h v) + vbarConst C c * B.ρ * B.normSq h v := by
  have hρ0 := H.rho_pos
  have hε := H.eps_pos
  have hN := normSq_nonneg h v
  have hF := firstConst_nonneg (c := c) H.one_le_C
  set t := B.ε / B.ρ with ht
  have ht0 : 0 < t := div_pos hε hρ0
  have ht1 : t ≤ B.ρ := by
    rw [ht, div_le_iff₀ hρ0]
    exact H.eps_le_rho.trans ((pow_le_pow_of_le_one hρ0.le H.rho_le_one (by norm_num : 2 ≤ 10)).trans_eq (by ring))
  have h1 := first_order H hJ v
  have h2 := (lead_le H hρ v).trans (mul_le_mul_of_nonneg_left (sqNorm_vbar_le H h v) (by norm_num))
  have h3 : sqNorm (lead B v) ≤ sqNorm (B.u h v) + t⁻¹ * sqNorm (B.u h v - lead B v) + t * sqNorm (lead B v) := by
    simp only [sqNorm, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    simp only [Pi.sub_apply]
    set a := B.u h v x
    set b := lead B v x
    have h4 : 0 ≤ t⁻¹ * ((a - b) + t * b) ^ 2 := by positivity
    have h5 : t⁻¹ * ((a - b) + t * b) ^ 2 = t⁻¹ * (a - b) ^ 2 + 2 * (a - b) * b + t * b ^ 2 := by field_simp; ring
    nlinarith [sq_nonneg (a - b)]
  have h6 : t⁻¹ * sqNorm (B.u h v - lead B v) ≤ firstConst C c * B.ρ * B.normSq h v := by
    calc _ ≤ t⁻¹ * (firstConst C c * t ^ 2 * B.normSq h v) := by
          refine mul_le_mul_of_nonneg_left (h1.trans_eq ?_) (inv_nonneg.2 ht0.le)
          rw [ht, div_pow]
      _ = firstConst C c * t * B.normSq h v := by field_simp
      _ ≤ _ := by gcongr
  have h7 : t * sqNorm (lead B v) ≤ 4 * (wtConst c * C) ^ 2 * B.ρ * B.normSq h v := by
    calc _ ≤ B.ρ * (4 * ((wtConst c * C) ^ 2 * B.normSq h v)) := mul_le_mul ht1 h2 (sqNorm_nonneg _) hρ0.le
      _ = _ := by ring
  have h8 := vbar_convex H v
  have h9 := mul_le_mul_of_nonneg_left (sqNorm_le_normSq H h v) hρ0.le
  rw [vbarConst]
  linarith

/-- The covariance `D 𝒮⁻¹` of the comparison field is positive semidefinite. -/
theorem posSemidef_cov (H : BlockBds C c B) : (B.D * B.S⁻¹).PosSemidef := by
  rw [← inv_precision H]
  exact (precision_posDef H).inv.posSemidef

end Phi44Eps.Proofs.BlockVar
